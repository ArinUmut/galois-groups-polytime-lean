import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvRecBase

/-!
# Subcase 4b and Recursive Engine for `NormalSubgroupInv` (`SubgroupInvSub4b`)

Provides the Subcase 4b `W' = Stab_{G'}(T_U)` specification and symmetrization
(`subcase4b_mu_sep_exists`, `subcase4b_W'_spec`, `subcase4b_symm_zW'_spec`), together with
the computable recursive `NormalSubgroupInv` engine (`intransFoldAuxP`, `combineTopInvP`,
`subcase4bInvP`, `normalSubgroupInvAuxP`, `normalSubgroupInvSLPP`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Subcase 4b bridge (`W' = Stab_{G'}(T_U)`) -/

section Subcase4bBridge

private lemma blockPermOf_pts_mul {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {G : Subgroup (Perm (Fin n))} (hIs : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) {g₁ g₂ : Perm (Fin n)}
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G) (i : Fin B.length) :
    blockPermOf B (g₁ * g₂) i = blockPermOf B g₁ (blockPermOf B g₂ i) := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hIs.2.1 _ (List.getElem_mem i.isLt)).1
  have h1 := blockPermOf_pts_spec hIs hGpts (G.mul_mem hg₁ hg₂) i x hx
  have h2 := blockPermOf_pts_spec hIs hGpts hg₂ i x hx
  have h3 := blockPermOf_pts_spec hIs hGpts hg₁ (blockPermOf B g₂ i) (g₂ x) h2
  have hxpts : x ∈ pts := (hIs.2.1 _ (List.getElem_mem i.isLt)).2.2 x hx
  have hpts12 : (g₁ * g₂) x ∈ pts := hGpts _ (G.mul_mem hg₁ hg₂) x hxpts
  exact (hIs.2.2.1 ((g₁ * g₂) x) hpts12).unique h1 h3

private lemma blockPermOf_pts_inv {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {G : Subgroup (Perm (Fin n))} (hIs : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) {g : Perm (Fin n)}
    (hg : g ∈ G) : blockPermOf B g⁻¹ = (blockPermOf B g)⁻¹ := by
  apply Equiv.ext; intro i
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil B[i] (hIs.2.1 _ (List.getElem_mem i.isLt)).1
  have h1 := blockPermOf_pts_spec hIs hGpts (G.inv_mem hg) i x hx
  have h2 := blockPermOf_pts_spec hIs hGpts hg (blockPermOf B g⁻¹ i) (g⁻¹ x) h1
  have hfix : g (g⁻¹ x) = x := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
  rw [hfix] at h2
  have hxpts : x ∈ pts := (hIs.2.1 _ (List.getElem_mem i.isLt)).2.2 x hx
  have hidx : i = blockPermOf B g (blockPermOf B g⁻¹ i) := (hIs.2.2.1 x hxpts).unique hx h2
  exact (Equiv.Perm.inv_eq_iff_eq.2 hidx).symm

private lemma relIndex_subgroupOf_eq {G : Type*} [Group G] (A B C : Subgroup G)
    (_hAB : A ≤ B) (_hBC : B ≤ C) :
    (A.subgroupOf C).relIndex (B.subgroupOf C) = A.relIndex B := by
  let f : B ⧸ A.subgroupOf B →
      B.subgroupOf C ⧸ (A.subgroupOf C).subgroupOf (B.subgroupOf C) :=
    Quotient.lift (fun x : B => QuotientGroup.mk ⟨⟨x.1, _hBC x.2⟩, x.2⟩) fun a b hab => by
      have hmem : a⁻¹ * b ∈ A.subgroupOf B := QuotientGroup.leftRel_apply.1 hab
      exact QuotientGroup.eq.2 hmem
  have hf : Function.Bijective f :=
    ⟨Quotient.ind₂ fun a b h => by
       change (QuotientGroup.mk ⟨⟨a.1, _hBC a.2⟩, a.2⟩ : B.subgroupOf C ⧸ (A.subgroupOf C).subgroupOf (B.subgroupOf C)) =
         QuotientGroup.mk ⟨⟨b.1, _hBC b.2⟩, b.2⟩ at h
       rw [QuotientGroup.eq] at h
       change QuotientGroup.mk a = QuotientGroup.mk b
       rw [QuotientGroup.eq]
       exact h,
     fun q => Quotient.inductionOn q fun x => ⟨QuotientGroup.mk ⟨x.1.1, x.2⟩, rfl⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

theorem subcase4b_mu_sep_exists {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)}
    {B : List (List (Fin f.natDegree))} {b0 : List (Fin f.natDegree)} {rest : List (List (Fin f.natDegree))}
    (hB_eq : B = b0 :: rest)
    {G' U G'_B0 tildeUB0 : Subgroup (Perm (Fin f.natDegree))}
    (hIs : IsPtsBlockSystem pts B G') (hGpts : ∀ g ∈ G', ∀ x ∈ pts, g x ∈ pts)
    (hG'G : G' ≤ GalLab f ℓ) (hUG' : U ≤ G') (hUidx : U.relIndex (GalLab f ℓ) ≤ M)
    (hG'B0_def : ∀ g, g ∈ G'_B0 ↔ g ∈ G' ∧
      blockPermOf B g ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩ =
        ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩)
    (hUB0_le : U ⊓ G'_B0 ≤ tildeUB0) (htUB0_le : tildeUB0 ≤ G'_B0)
    {orbU : List (Fin B.length × Perm (Fin f.natDegree))}
    (horbU_nd : (orbU.map Prod.fst).Nodup)
    (horbU_val : ∀ p ∈ orbU, p.2 ∈ U ∧ blockPermOf B p.2 ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩ = p.1)
    (horbU_tr : IsLeftTransversal U (U ⊓ G'_B0) (orbU.map Prod.snd))
    {tsB0 : List (Perm (Fin f.natDegree))}
    (htsB0_tr : IsLeftTransversal G'_B0 tildeUB0 tsB0)
    {w₁ : SLP f.natDegree} (hw₁_wf : w₁.WellFormed)
    (hw₁_stab : ∀ g ∈ G'_B0, slpVal ℓ (w₁.relabel g) = slpVal ℓ w₁ ↔ g ∈ tildeUB0)
    {c₀ : ℤ}
    (hc₀_inj : Function.Injective fun j : Fin B.length => slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j])) :
    let idx0 : Fin B.length := ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩
    let sb0 := blockProdAtSLP f.natDegree c₀ b0
    let uMoved := (orbU.filter fun p => p.1 != idx0).map Prod.snd
    let pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
    tildeUB0.relIndex (GalLab f ℓ) ≤ B.length * M ∧
    (∃ k : ℕ, k ≤ pairList.length ∧
      (sepPairsRelabelP f a (B.length * M) (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)) pairList).run O = true) := by
  intro idx0 sb0 uMoved pairList
  have hG'B0_le : G'_B0 ≤ G' := fun g hg => ((hG'B0_def g).1 hg).1
  have htUB0_gal : tildeUB0 ≤ GalLab f ℓ := htUB0_le.trans (hG'B0_le.trans hG'G)
  have hU_B0_le : U ⊓ G'_B0 ≤ U := inf_le_left
  have hrel_UB0 : (U ⊓ G'_B0).relIndex U ≤ B.length := by
    have h1 := relIndex_le_length_of_isLeftTransversal hU_B0_le horbU_tr
    have h2 : (orbU.map Prod.snd).length ≤ B.length := by
      have h3 : (orbU.map Prod.fst).length ≤ B.length := by
        simpa [Fintype.card_fin] using horbU_nd.length_le_card
      simpa [List.length_map] using h3
    exact h1.trans h2
  have htUB0_idx : tildeUB0.relIndex (GalLab f ℓ) ≤ B.length * M := by
    have h1 : tildeUB0.relIndex (GalLab f ℓ) ≤ (U ⊓ G'_B0).relIndex (GalLab f ℓ) := by
      have hmul := Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) tildeUB0 (GalLab f ℓ) hUB0_le htUB0_gal
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ (relIndex_pos' (U ⊓ G'_B0) tildeUB0)
    have h2 : (U ⊓ G'_B0).relIndex (GalLab f ℓ) =
        (U ⊓ G'_B0).relIndex U * U.relIndex (GalLab f ℓ) :=
      (Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) U (GalLab f ℓ) hU_B0_le (hUG'.trans hG'G)).symm
    exact h1.trans (h2 ▸ Nat.mul_le_mul hrel_UB0 hUidx)
  have hsb0_eq : sb0 = blockProdAtSLP f.natDegree c₀ B[idx0] := by
    simp [sb0, Fin.getElem_fin, hB_eq, idx0]
  have hpairs_in : ∀ p ∈ pairList, p.1 ∈ G' ∧ p.2 ∈ G' := by
    intro p hp
    simp only [pairList, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨t, ht, u, hu, t', ht', rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
    exact ⟨hG'B0_le (htsB0_tr.1 t ht),
      G'.mul_mem (hUG' (horbU_val q (List.mem_filter.1 hq).1).1) (hG'B0_le (htsB0_tr.1 t' ht'))⟩
  have hsb0_diff : ∀ p ∈ pairList,
      slpVal ℓ (sb0.relabel p.1) ≠ slpVal ℓ (sb0.relabel p.2) := by
    intro p hp
    simp only [pairList, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨t, ht, u, hu, t', ht', rfl⟩ := hp
    obtain ⟨q, hq_f, rfl⟩ := List.mem_map.1 hu
    have hq_mem := (List.mem_filter.1 hq_f).1
    have hq_ne : q.1 ≠ idx0 := by simpa using (List.mem_filter.1 hq_f).2
    have ht_b0 : blockPermOf B t idx0 = idx0 := ((hG'B0_def t).1 (htsB0_tr.1 t ht)).2
    have ht'_b0 : blockPermOf B t' idx0 = idx0 := ((hG'B0_def t').1 (htsB0_tr.1 t' ht')).2
    have hut'_mem : q.2 * t' ∈ G' :=
      G'.mul_mem (hUG' (horbU_val q hq_mem).1) (hG'B0_le (htsB0_tr.1 t' ht'))
    have hut'_b0 : blockPermOf B (q.2 * t') idx0 = q.1 := by
      rw [blockPermOf_pts_mul hIs hGpts (hUG' (horbU_val q hq_mem).1) (hG'B0_le (htsB0_tr.1 t' ht')) idx0,
        ht'_b0, (horbU_val q hq_mem).2]
    have hL : slpVal ℓ (sb0.relabel t) = slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[idx0]) := by
      rw [hsb0_eq, slpVal_relabel_blockProdAtSLP_pts ℓ hIs hGpts c₀ (hG'B0_le (htsB0_tr.1 t ht)) idx0]
      exact congrArg (fun j : Fin B.length => slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j])) ht_b0
    have hR : slpVal ℓ (sb0.relabel ⇑(q.2 * t')) = slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[q.1]) := by
      rw [hsb0_eq]
      change slpVal ℓ ((blockProdAtSLP f.natDegree c₀ B[idx0]).relabel (⇑(q.2 * t'))) = _
      rw [slpVal_relabel_blockProdAtSLP_pts ℓ hIs hGpts c₀ hut'_mem idx0]
      exact congrArg (fun j : Fin B.length => slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j])) hut'_b0
    change slpVal ℓ (sb0.relabel t) ≠ slpVal ℓ (sb0.relabel ⇑(q.2 * t'))
    rw [hL, hR]
    exact fun h => hq_ne.symm (hc₀_inj h)
  let uV : Fin pairList.length → ℂ := fun i =>
    slpVal ℓ (w₁.relabel pairList[i].1) - slpVal ℓ (w₁.relabel pairList[i].2)
  let vV : Fin pairList.length → ℂ := fun i =>
    slpVal ℓ (sb0.relabel pairList[i].1) - slpVal ℓ (sb0.relabel pairList[i].2)
  obtain ⟨k, hk, hsep⟩ := exists_sep_linear_comb uV vV fun i =>
    Or.inr (sub_ne_zero.2 (hsb0_diff _ (List.getElem_mem i.isLt)))
  refine ⟨htUB0_idx, k, hk, ?_⟩
  let E := slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)
  have hsb0_wf : sb0.WellFormed := (blockProdAtSLP_spec.{0} f.natDegree c₀ b0).1
  have hE_eval : ∀ g : Perm (Fin f.natDegree),
      slpVal ℓ (E.relabel g) =
        slpVal ℓ (w₁.relabel g) + ((1 + k : ℕ) : ℂ) * slpVal ℓ (sb0.relabel g) := by
    intro g
    change (E.relabel g).eval (fun i => (ℓ i : ℂ)) = _
    rw [SLP.eval_relabel, (slpAddConstMul_spec.{0} hw₁_wf hsb0_wf ((1 + k : ℕ) : ℤ)).2.1 (R := ℂ)]
    simp [slpVal, SLP.eval_relabel]
  have hE_base : slpVal ℓ E = slpVal ℓ w₁ + ((1 + k : ℕ) : ℂ) * slpVal ℓ sb0 := by
    simpa only [slp_relabel_one] using hE_eval 1
  have hE_fix : ∀ u ∈ tildeUB0, slpVal ℓ (E.relabel u) = slpVal ℓ E := by
    intro u hu
    rw [hE_eval u, hE_base]
    have hw_fix := (hw₁_stab u (htUB0_le hu)).2 hu
    have hu_B0 := (hG'B0_def u).1 (htUB0_le hu)
    have hsb_fix : slpVal ℓ (sb0.relabel u) = slpVal ℓ sb0 := by
      rw [hsb0_eq, slpVal_relabel_blockProdAtSLP_pts ℓ hIs hGpts c₀ hu_B0.1 idx0]
      exact congrArg (fun j : Fin B.length => slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j])) hu_B0.2
    rw [hw_fix, hsb_fix]
  have hOrb := galOrbit_finset_of_stab htUB0_gal htUB0_idx hE_fix fun p hp =>
    ⟨hG'G (hpairs_in p hp).1, hG'G (hpairs_in p hp).2⟩
  rw [sepPairsRelabelP_spec hO hg hOrb]
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
  have hsi := hsep ⟨i, hi⟩
  intro heq
  apply hsi
  dsimp only [uV, vV]
  rw [hE_eval _, hE_eval _] at heq
  linear_combination heq

theorem subcase4b_W'_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)}
    {B : List (List (Fin f.natDegree))} {b0 : List (Fin f.natDegree)} {rest : List (List (Fin f.natDegree))}
    (hB_eq : B = b0 :: rest)
    {G' U G'_B0 tildeUB0 : Subgroup (Perm (Fin f.natDegree))}
    (hIs : IsPtsBlockSystem pts B G') (hGpts : ∀ g ∈ G', ∀ x ∈ pts, g x ∈ pts)
    (hG'G : G' ≤ GalLab f ℓ) (hUG' : U ≤ G') (hUidx : U.relIndex (GalLab f ℓ) ≤ M)
    (hG'B0_def : ∀ g, g ∈ G'_B0 ↔ g ∈ G' ∧
      blockPermOf B g ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩ =
        ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩)
    (hUB0_le : U ⊓ G'_B0 ≤ tildeUB0) (htUB0_le : tildeUB0 ≤ G'_B0) (hUB0_ne : tildeUB0 ≠ G'_B0)
    {orbU : List (Fin B.length × Perm (Fin f.natDegree))}
    (horbU_nd : (orbU.map Prod.fst).Nodup)
    (horbU_val : ∀ p ∈ orbU, p.2 ∈ U ∧ blockPermOf B p.2 ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩ = p.1)
    (horbU_cov : ∀ i : Fin B.length, ∃ p ∈ orbU, p.1 = i)
    (horbU_tr : IsLeftTransversal U (U ⊓ G'_B0) (orbU.map Prod.snd))
    {tsB0 : List (Perm (Fin f.natDegree))}
    (htsB0_tr : IsLeftTransversal G'_B0 tildeUB0 tsB0)
    {w₁ : SLP f.natDegree} (hw₁_wf : w₁.WellFormed)
    (hw₁_stab : ∀ g ∈ G'_B0, slpVal ℓ (w₁.relabel g) = slpVal ℓ w₁ ↔ g ∈ tildeUB0)
    {c₀ : ℤ}
    (_hc₀_inj : Function.Injective fun j : Fin B.length => slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j]))
    (μ : ℤ)
    (hsep_run :
      let idx0 : Fin B.length := ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩
      let sb0 := blockProdAtSLP f.natDegree c₀ b0
      let uMoved := (orbU.filter fun p => p.1 != idx0).map Prod.snd
      let pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
      (sepPairsRelabelP f a (B.length * M) (slpAddConstMul w₁ sb0 μ) pairList).run O = true) :
    let _idx0 : Fin B.length := ⟨0, by rw [hB_eq]; exact Nat.zero_lt_succ _⟩
    let w'₁ := slpAddConstMul w₁ (blockProdAtSLP f.natDegree c₀ b0) μ
    ∃ W' : Subgroup (Perm (Fin f.natDegree)),
      W' ≤ G' ∧
      U ≤ W' ∧
      W' ⊓ G'_B0 ≤ tildeUB0 ∧
      2 ≤ W'.relIndex G' ∧
      U.relIndex W' * tildeUB0.relIndex G'_B0 ≤ U.relIndex G' ∧
      (∀ g ∈ G', (subcase4bMemW'P f a M B orbU w'₁ g).run O = true ↔ g ∈ W') ∧
      IsLeftTransversal W' (W' ⊓ G'_B0) (orbU.map Prod.snd) ∧
      (∀ u ∈ W' ⊓ G'_B0, slpVal ℓ (w'₁.relabel u) = slpVal ℓ w'₁) ∧
      (∀ g ∈ G', g ∉ W' → ∃ p ∈ orbU, ∀ q ∈ orbU,
        slpVal ℓ (w'₁.relabel ⇑(g * p.2)) ≠ slpVal ℓ (w'₁.relabel q.2)) := by
  intro idx0 w'₁
  set sb0 := blockProdAtSLP f.natDegree c₀ b0
  set uMoved := (orbU.filter fun p => p.1 != idx0).map Prod.snd
  set pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
  have hG'B0_le : G'_B0 ≤ G' := fun g hg => ((hG'B0_def g).1 hg).1
  have htUB0_gal : tildeUB0 ≤ GalLab f ℓ := htUB0_le.trans (hG'B0_le.trans hG'G)
  have hU_B0_le : U ⊓ G'_B0 ≤ U := inf_le_left
  have hrel_UB0 : (U ⊓ G'_B0).relIndex U ≤ B.length := by
    have h1 := relIndex_le_length_of_isLeftTransversal hU_B0_le horbU_tr
    have h2 : (orbU.map Prod.snd).length ≤ B.length := by
      have h3 : (orbU.map Prod.fst).length ≤ B.length := by
        simpa [Fintype.card_fin] using horbU_nd.length_le_card
      simpa [List.length_map] using h3
    exact h1.trans h2
  have htUB0_idx : tildeUB0.relIndex (GalLab f ℓ) ≤ B.length * M := by
    have h1 : tildeUB0.relIndex (GalLab f ℓ) ≤ (U ⊓ G'_B0).relIndex (GalLab f ℓ) := by
      have hmul := Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) tildeUB0 (GalLab f ℓ) hUB0_le htUB0_gal
      rw [← hmul]
      exact Nat.le_mul_of_pos_left _ (relIndex_pos' (U ⊓ G'_B0) tildeUB0)
    have h2 : (U ⊓ G'_B0).relIndex (GalLab f ℓ) =
        (U ⊓ G'_B0).relIndex U * U.relIndex (GalLab f ℓ) :=
      (Subgroup.relIndex_mul_relIndex (U ⊓ G'_B0) U (GalLab f ℓ) hU_B0_le (hUG'.trans hG'G)).symm
    exact h1.trans (h2 ▸ Nat.mul_le_mul hrel_UB0 hUidx)
  have hsb0_eq : sb0 = blockProdAtSLP f.natDegree c₀ B[idx0] := by
    simp [sb0, Fin.getElem_fin, hB_eq, idx0]
  have hsb0_wf : sb0.WellFormed := (blockProdAtSLP_spec.{0} f.natDegree c₀ b0).1
  have hw'₁_eval : ∀ g : Perm (Fin f.natDegree),
      slpVal ℓ (w'₁.relabel g) = slpVal ℓ (w₁.relabel g) + (μ : ℂ) * slpVal ℓ (sb0.relabel g) := by
    intro g
    change (w'₁.relabel g).eval (fun i => (ℓ i : ℂ)) = _
    rw [SLP.eval_relabel, (slpAddConstMul_spec.{0} hw₁_wf hsb0_wf μ).2.1 (R := ℂ)]
    simp [slpVal, SLP.eval_relabel]
  have hw'₁_base : slpVal ℓ w'₁ = slpVal ℓ w₁ + (μ : ℂ) * slpVal ℓ sb0 := by
    simpa only [slp_relabel_one] using hw'₁_eval 1
  have hw'₁_stab : ∀ g ∈ G'_B0, slpVal ℓ (w'₁.relabel g) = slpVal ℓ w'₁ ↔ g ∈ tildeUB0 := by
    intro g hg
    have hgB := (hG'B0_def g).1 hg
    have hsb_fix : slpVal ℓ (sb0.relabel g) = slpVal ℓ sb0 := by
      rw [hsb0_eq, slpVal_relabel_blockProdAtSLP_pts ℓ hIs hGpts c₀ hgB.1 idx0]
      exact congrArg (fun j : Fin B.length => slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j])) hgB.2
    rw [hw'₁_eval g, hw'₁_base, hsb_fix]
    constructor
    · intro heq; exact (hw₁_stab g hg).1 (add_right_cancel heq)
    · intro hu; rw [(hw₁_stab g hg).2 hu]
  have hpair_gal : ∀ p ∈ pairList, p.1 ∈ GalLab f ℓ ∧ p.2 ∈ GalLab f ℓ := by
    intro p hp
    simp only [pairList, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨t, ht, u, hu, t', ht', rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
    exact ⟨hG'G (hG'B0_le (htsB0_tr.1 t ht)),
      hG'G (G'.mul_mem (hUG' (horbU_val q (List.mem_filter.1 hq).1).1) (hG'B0_le (htsB0_tr.1 t' ht')))⟩
  have hOrb_pair := galOrbit_finset_of_stab htUB0_gal htUB0_idx
    (fun u hu => (hw'₁_stab u (htUB0_le hu)).2 hu) hpair_gal
  have hpair_sep : ∀ p ∈ pairList, slpVal ℓ (w'₁.relabel p.1) ≠ slpVal ℓ (w'₁.relabel p.2) := by
    rwa [← sepPairsRelabelP_spec hO hg hOrb_pair]
  have hcoset_val : ∀ (x y : Perm (Fin f.natDegree)), x ∈ G' → y ∈ G' →
      x⁻¹ * y ∈ tildeUB0 → slpVal ℓ (w'₁.relabel x) = slpVal ℓ (w'₁.relabel y) := by
    intro x y hx hy hxy
    have hfix := (hw'₁_stab _ (htUB0_le hxy)).2 hxy
    have h2 := slpVal_relabel_eq_of_mem_galLab (hG'G hx) hfix
    rw [slp_relabel_comp, show x * (x⁻¹ * y) = y by group] at h2
    exact h2.symm
  have hdiff_blk : ∀ (g : Perm (Fin f.natDegree)) (p₁ p₂ : Fin B.length × Perm (Fin f.natDegree)),
      g ∈ G' → p₁ ∈ orbU → p₂ ∈ orbU →
      blockPermOf B (g * p₁.2) idx0 ≠ p₂.1 →
      slpVal ℓ (w'₁.relabel ⇑(g * p₁.2)) ≠ slpVal ℓ (w'₁.relabel p₂.2) := by
    intro g p₁ p₂ hgG' hp₁ hp₂ hne heq
    have hp1U := (horbU_val p₁ hp₁).1
    have hp2U := (horbU_val p₂ hp₂).1
    have hgp1G' : g * p₁.2 ∈ G' := G'.mul_mem hgG' (hUG' hp1U)
    have hback := slpVal_relabel_eq_of_mem_galLab (hG'G (hUG' (U.inv_mem hp2U))) heq
    rw [slp_relabel_comp, slp_relabel_comp, inv_mul_cancel] at hback
    obtain ⟨q, hq, hq_idx⟩ := horbU_cov (blockPermOf B (g * p₁.2) idx0)
    have hq_mem : q.2⁻¹ * (g * p₁.2) ∈ G'_B0 := by
      rw [hG'B0_def]
      refine ⟨G'.mul_mem (G'.inv_mem (hUG' (horbU_val q hq).1)) hgp1G', ?_⟩
      rw [blockPermOf_pts_mul hIs hGpts (G'.inv_mem (hUG' (horbU_val q hq).1)) hgp1G' idx0]
      have hinv_eq : blockPermOf B q.2⁻¹ = (blockPermOf B q.2)⁻¹ :=
        blockPermOf_pts_inv hIs hGpts (hUG' (horbU_val q hq).1)
      rw [hinv_eq]
      change (blockPermOf B q.2)⁻¹ (blockPermOf B (g * p₁.2) idx0) = idx0
      rw [← hq_idx, ← (horbU_val q hq).2, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    have hrU : p₂.2⁻¹ * q.2 ∈ U := U.mul_mem (U.inv_mem hp2U) (horbU_val q hq).1
    obtain ⟨q', hq'_map, hq'_B0⟩ := horbU_tr.2.2.2 (p₂.2⁻¹ * q.2) hrU
    obtain ⟨r', hr', hr'_eq⟩ := List.mem_map.1 hq'_map
    subst hr'_eq
    have hr'_ne : r'.1 ≠ idx0 := by
      intro hr'_eq0
      have hb0_bp : blockPermOf B (r'.2⁻¹ * (p₂.2⁻¹ * q.2)) idx0 = idx0 :=
        ((hG'B0_def _).1 hq'_B0.2).2
      have hbp_r : blockPermOf B (p₂.2⁻¹ * q.2) idx0 = idx0 := by
        have hid : p₂.2⁻¹ * q.2 = r'.2 * (r'.2⁻¹ * (p₂.2⁻¹ * q.2)) := by group
        rw [hid, blockPermOf_pts_mul hIs hGpts (hUG' (horbU_val r' hr').1) (hG'B0_le hq'_B0.2) idx0,
          hb0_bp, (horbU_val r' hr').2, hr'_eq0]
      have hmul2 : blockPermOf B q.2 idx0 =
          blockPermOf B p₂.2 (blockPermOf B (p₂.2⁻¹ * q.2) idx0) := by
        have hid : q.2 = p₂.2 * (p₂.2⁻¹ * q.2) := by group
        conv_lhs => rw [hid]
        exact blockPermOf_pts_mul hIs hGpts (hUG' hp2U) (hUG' hrU) idx0
      rw [hbp_r, (horbU_val p₂ hp₂).2, (horbU_val q hq).2] at hmul2
      exact hne (hq_idx.symm.trans hmul2)
    have hrem_B0 : (r'.2⁻¹ * (p₂.2⁻¹ * q.2)) * (q.2⁻¹ * (g * p₁.2)) ∈ G'_B0 :=
      G'_B0.mul_mem hq'_B0.2 hq_mem
    obtain ⟨t', ht', ht'_mem⟩ := htsB0_tr.2.2.2 _ hrem_B0
    obtain ⟨t, ht, ht_mem⟩ := htsB0_tr.2.2.2 1 G'_B0.one_mem
    have hp_pair : (t, r'.2 * t') ∈ pairList := by
      simp only [pairList, List.mem_flatMap, List.mem_map]
      refine ⟨t, ht, r'.2, List.mem_map.2 ⟨r', List.mem_filter.2 ⟨hr', by simpa using hr'_ne⟩, rfl⟩,
        t', ht', rfl⟩
    have hval1 : slpVal ℓ (w'₁.relabel (1 : Perm (Fin f.natDegree))) = slpVal ℓ (w'₁.relabel t) :=
      hcoset_val 1 t G'.one_mem (hG'B0_le (htsB0_tr.1 t ht)) (by simpa using ht_mem)
    have hval2 : slpVal ℓ (w'₁.relabel ⇑(p₂.2⁻¹ * (g * p₁.2))) = slpVal ℓ (w'₁.relabel ⇑(r'.2 * t')) := by
      refine (hcoset_val (r'.2 * t') (p₂.2⁻¹ * (g * p₁.2))
        (G'.mul_mem (hUG' (horbU_val r' hr').1) (hG'B0_le (htsB0_tr.1 t' ht')))
        (G'.mul_mem (G'.inv_mem (hUG' hp2U)) hgp1G') ?_).symm
      rw [show (r'.2 * t')⁻¹ * (p₂.2⁻¹ * (g * p₁.2)) =
          t'⁻¹ * ((r'.2⁻¹ * (p₂.2⁻¹ * q.2)) * (q.2⁻¹ * (g * p₁.2))) by group]
      exact ht'_mem
    have hsep_t := hpair_sep (t, r'.2 * t') hp_pair
    dsimp only at hsep_t
    exact hsep_t (hval1.symm.trans (hback.symm.trans hval2))
  have horb_len_eq := orbU_length_eq_and_pairs horbU_nd horbU_cov
  have hmem_iff_TU : ∀ (g : Perm (Fin f.natDegree)), g ∈ G' →
      ((∀ p ∈ orbU, ∃ q ∈ orbU, q.1 = blockPermOf B (g * p.2) idx0 ∧
          slpVal ℓ (w'₁.relabel ⇑(g * p.2)) = slpVal ℓ (w'₁.relabel q.2)) ↔
        (∀ p ∈ orbU, ∃ q ∈ orbU, slpVal ℓ (w'₁.relabel ⇑(g * p.2)) = slpVal ℓ (w'₁.relabel q.2))) := by
    intro g hgG'
    refine ⟨fun h p hp => let ⟨q, hq, _, heq⟩ := h p hp; ⟨q, hq, heq⟩, fun h p hp => ?_⟩
    obtain ⟨q, hq, heq⟩ := h p hp
    refine ⟨q, hq, ?_, heq⟩
    by_contra hne
    exact hdiff_blk g p q hgG' hp hq (Ne.symm hne) heq
  let W' : Subgroup (Perm (Fin f.natDegree)) :=
    { carrier := { g | g ∈ G' ∧ ∀ p ∈ orbU, ∃ q ∈ orbU,
        q.1 = blockPermOf B (g * p.2) idx0 ∧ slpVal ℓ (w'₁.relabel ⇑(g * p.2)) = slpVal ℓ (w'₁.relabel q.2) }
      one_mem' := ⟨G'.one_mem, fun p hp => ⟨p, hp, by rw [one_mul, (horbU_val p hp).2], by rw [one_mul]⟩⟩
      mul_mem' := fun {g₁ g₂} h1 h2 => by
        refine ⟨G'.mul_mem h1.1 h2.1, (hmem_iff_TU _ (G'.mul_mem h1.1 h2.1)).2 fun p hp => ?_⟩
        obtain ⟨q₂, hq₂, _, heq₂⟩ := h2.2 p hp
        obtain ⟨q₁, hq₁, _, heq₁⟩ := h1.2 q₂ hq₂
        have hcomp := slpVal_relabel_eq_of_mem_galLab (hG'G h1.1) heq₂
        rw [slp_relabel_comp, slp_relabel_comp] at hcomp
        exact ⟨q₁, hq₁, by simpa [mul_assoc] using hcomp.trans heq₁⟩
      inv_mem' := fun {g} hg => by
        refine ⟨G'.inv_mem hg.1, (hmem_iff_TU _ (G'.inv_mem hg.1)).2 fun q hq => ?_⟩
        let fMap : Fin B.length → Fin B.length := fun i => blockPermOf B g i
        have hfSurj : Function.Surjective fMap :=
          Finite.injective_iff_surjective.1 (blockPermOf B g).injective
        obtain ⟨j, hj⟩ := hfSurj q.1
        obtain ⟨p, hp, rfl⟩ := horbU_cov j
        obtain ⟨q', hq', hq'_idx, heq'⟩ := hg.2 p hp
        have hbp_mul : blockPermOf B (g * p.2) idx0 = blockPermOf B g p.1 := by
          rw [blockPermOf_pts_mul hIs hGpts hg.1 (hUG' (horbU_val p hp).1) idx0, (horbU_val p hp).2]
        have hqq' : q' = q := by
          have hf1 : q'.1 = q.1 := hq'_idx.trans (hbp_mul.trans hj)
          have hf2 := horb_len_eq.2 q' hq'
          have hf3 := horb_len_eq.2 q hq
          rw [hf1] at hf2
          exact Option.some.inj (hf2.symm.trans hf3)
        subst hqq'
        have hback := slpVal_relabel_eq_of_mem_galLab (hG'G (G'.inv_mem hg.1)) heq'
        rw [slp_relabel_comp, slp_relabel_comp, inv_mul_cancel_left] at hback
        exact ⟨p, hp, hback.symm⟩ }
  have hWG' : W' ≤ G' := fun _ hg => hg.1
  have hUW' : U ≤ W' := by
    intro u hu
    refine ⟨hUG' hu, fun p hp => ?_⟩
    have hu_p : u * p.2 ∈ U := U.mul_mem hu (horbU_val p hp).1
    obtain ⟨q, hq, hq_idx⟩ := horbU_cov (blockPermOf B (u * p.2) idx0)
    have hq_mem : q.2⁻¹ * (u * p.2) ∈ U ⊓ G'_B0 := by
      refine ⟨U.mul_mem (U.inv_mem (horbU_val q hq).1) hu_p, (hG'B0_def _).2 ?_⟩
      refine ⟨hUG' (U.mul_mem (U.inv_mem (horbU_val q hq).1) hu_p), ?_⟩
      rw [blockPermOf_pts_mul hIs hGpts (G'.inv_mem (hUG' (horbU_val q hq).1)) (hUG' hu_p) idx0]
      have hinv_eq : blockPermOf B q.2⁻¹ = (blockPermOf B q.2)⁻¹ :=
        blockPermOf_pts_inv hIs hGpts (hUG' (horbU_val q hq).1)
      rw [hinv_eq]
      change (blockPermOf B q.2)⁻¹ (blockPermOf B (u * p.2) idx0) = idx0
      rw [← hq_idx, ← (horbU_val q hq).2, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    exact ⟨q, hq, hq_idx, (hcoset_val q.2 (u * p.2) (hUG' (horbU_val q hq).1) (hUG' hu_p) (hUB0_le hq_mem)).symm⟩
  have hWcap : W' ⊓ G'_B0 ≤ tildeUB0 := by
    rintro g ⟨hgW, hgB0⟩
    obtain ⟨p₀, hp₀, hp₀_idx⟩ := horbU_cov idx0
    have hp₀_mem : p₀.2 ∈ U ⊓ G'_B0 := ⟨(horbU_val p₀ hp₀).1,
      (hG'B0_def _).2 ⟨hUG' (horbU_val p₀ hp₀).1, (horbU_val p₀ hp₀).2.trans hp₀_idx⟩⟩
    have hbp_gp : blockPermOf B (g * p₀.2) idx0 = p₀.1 := by
      have hg0 : blockPermOf B g idx0 = idx0 := ((hG'B0_def g).1 hgB0).2
      have hp0 : blockPermOf B p₀.2 idx0 = idx0 := (horbU_val p₀ hp₀).2.trans hp₀_idx
      rw [blockPermOf_pts_mul hIs hGpts hgW.1 (hUG' hp₀_mem.1) idx0, hp0, hg0, hp₀_idx]
    obtain ⟨q, hq, hq_idx, heq_gq⟩ := hgW.2 p₀ hp₀
    obtain rfl : q = p₀ := by
      have hf1 : q.1 = p₀.1 := hq_idx.trans hbp_gp
      have hf2 := horb_len_eq.2 q hq
      have hf3 := horb_len_eq.2 p₀ hp₀
      rw [hf1] at hf2
      exact Option.some.inj (hf2.symm.trans hf3)
    have hgp_val : slpVal ℓ (w'₁.relabel ⇑(g * q.2)) = slpVal ℓ (w'₁.relabel g) := by
      have hfix := (hw'₁_stab _ (htUB0_le (hUB0_le hp₀_mem))).2 (hUB0_le hp₀_mem)
      have h2 := slpVal_relabel_eq_of_mem_galLab (hG'G hgW.1) hfix
      rwa [slp_relabel_comp] at h2
    have hp0_val : slpVal ℓ (w'₁.relabel q.2) = slpVal ℓ w'₁ :=
      (hw'₁_stab _ (htUB0_le (hUB0_le hp₀_mem))).2 (hUB0_le hp₀_mem)
    exact (hw'₁_stab g hgB0).1 (hgp_val.symm.trans (heq_gq.trans hp0_val))
  have hrel_W' : (W' ⊓ G'_B0).relIndex W' = G'_B0.relIndex G' := by
    have hidx_fn : ∀ (H : Subgroup (Perm (Fin f.natDegree))), H ≤ G' → U ≤ H →
        (H ⊓ G'_B0).relIndex H = B.length := by
      intro H hHG' hUH
      let φ : H ⧸ (H ⊓ G'_B0).subgroupOf H → Fin B.length :=
        Quotient.lift (fun x : H => blockPermOf B x.1 idx0) fun a b hab => by
          have hmem : (a⁻¹ * b : H).1 ∈ G'_B0 := (QuotientGroup.leftRel_apply.1 hab).2
          have hm2 := ((hG'B0_def _).1 hmem).2
          have hba : a.1 * (a⁻¹ * b : H).1 = b.1 := by change a.1 * (a.1⁻¹ * b.1) = b.1; group
          have hmul := blockPermOf_pts_mul hIs hGpts (hHG' a.2) (hG'B0_le hmem) idx0
          rw [hm2, hba] at hmul
          exact hmul.symm
      have hinj : Function.Injective φ := by
        refine Quotient.ind₂ fun a b hab => Quotient.sound ((QuotientGroup.leftRel_apply).2 ?_)
        refine ⟨H.mul_mem (H.inv_mem a.2) b.2, (hG'B0_def _).2 ?_⟩
        refine ⟨G'.mul_mem (G'.inv_mem (hHG' a.2)) (hHG' b.2), ?_⟩
        change (blockPermOf B (a.1⁻¹ * b.1)) idx0 = idx0
        rw [blockPermOf_pts_mul hIs hGpts (G'.inv_mem (hHG' a.2)) (hHG' b.2) idx0]
        have hinv_eq : blockPermOf B a.1⁻¹ = (blockPermOf B a.1)⁻¹ :=
          blockPermOf_pts_inv hIs hGpts (hHG' a.2)
        rw [hinv_eq]
        have heq_ab : blockPermOf B a.1 idx0 = blockPermOf B b.1 idx0 := hab
        change (blockPermOf B a.1)⁻¹ (blockPermOf B b.1 idx0) = idx0
        rw [← heq_ab, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
      have hsurj : Function.Surjective φ := fun i => by
        obtain ⟨p, hp, rfl⟩ := horbU_cov i
        exact ⟨QuotientGroup.mk ⟨p.2, hUH (horbU_val p hp).1⟩, (horbU_val p hp).2⟩
      exact (Nat.card_congr (Equiv.ofBijective φ ⟨hinj, hsurj⟩)).trans (Nat.card_fin B.length)
    have hinf_eq : G' ⊓ G'_B0 = G'_B0 := inf_eq_right.2 hG'B0_le
    have h1 := hidx_fn W' hWG' hUW'
    have h2 := hidx_fn G' le_rfl hUG'
    rw [hinf_eq] at h2
    exact h1.trans h2.symm
  have hdrop : 2 ≤ W'.relIndex G' ∧ U.relIndex W' * tildeUB0.relIndex G'_B0 ≤ U.relIndex G' := by
    have htrans_sub : ((W'.subgroupOf G') ⊓ (G'_B0.subgroupOf G')).relIndex (W'.subgroupOf G') =
        (G'_B0.subgroupOf G').index := by
      have e1 : (W'.subgroupOf G') ⊓ (G'_B0.subgroupOf G') = (W' ⊓ G'_B0).subgroupOf G' := rfl
      have hA := relIndex_subgroupOf_eq (W' ⊓ G'_B0) W' G' inf_le_left hWG'
      have hB : G'_B0.relIndex G' = (G'_B0.subgroupOf G').index := rfl
      rw [e1, hA, ← hB]; exact hrel_W'
    have hdrop0 := normalSubgroupInv_subcase4b_index_drop (U.subgroupOf G') (W'.subgroupOf G')
      (G'_B0.subgroupOf G') (tildeUB0.subgroupOf G')
      (fun _ hx => hUW' hx) (fun _ hx => htUB0_le hx) (fun _ hx => hWcap hx) htrans_sub
    have hidx_U_W' := relIndex_subgroupOf_eq U W' G' hUW' hWG'
    have hidx_t_B0 := relIndex_subgroupOf_eq tildeUB0 G'_B0 G' htUB0_le hG'B0_le
    have h2_t : 2 ≤ tildeUB0.relIndex G'_B0 := by
      by_contra hlt
      have hpos : 0 < tildeUB0.relIndex G'_B0 := relIndex_pos' tildeUB0 G'_B0
      have h1 : tildeUB0.relIndex G'_B0 = 1 := by omega
      have htop : tildeUB0.subgroupOf G'_B0 = ⊤ := (Subgroup.index_eq_one (H := tildeUB0.subgroupOf G'_B0)).1 h1
      exact hUB0_ne (le_antisymm htUB0_le fun g hg =>
        (htop.symm ▸ Subgroup.mem_top _ : (⟨g, hg⟩ : G'_B0) ∈ tildeUB0.subgroupOf G'_B0))
    have hW'_idx : W'.relIndex G' = (W'.subgroupOf G').index := rfl
    have hU'_idx : U.relIndex G' = (U.subgroupOf G').index := rfl
    rw [hidx_U_W', hidx_t_B0, ← hW'_idx, ← hU'_idx] at hdrop0
    exact ⟨h2_t.trans hdrop0.1, hdrop0.2⟩
  refine ⟨W', hWG', hUW', hWcap, hdrop.1, hdrop.2, ?_, ?_, ?_, ?_⟩
  · intro g hgG'
    rw [subcase4bMemW'P]
    have hBpos : 0 < B.length := by rw [hB_eq]; exact Nat.zero_lt_succ _
    simp only [hBpos, ↓reduceDIte]
    rw [invAllMP_spec]
    constructor
    · intro h
      refine ⟨hgG', fun p hp => ?_⟩
      have h1 := h p hp
      set idxB : Fin B.length := ⟨0, hBpos⟩
      set j := blockPermOf B (g * p.2) idxB
      obtain ⟨q₀, hq₀, hq₀_j⟩ := horbU_cov j
      cases hfind : orbU.find? (fun q => q.1 == j) with
      | none =>
        have hnone := List.find?_eq_none.1 hfind q₀ hq₀
        simp [beq_iff_eq] at hnone
        exact False.elim (hnone hq₀_j)
      | some q =>
        rw [hfind] at h1
        dsimp only at h1
        rw [Prog.run_bind, Prog.run_pure'] at h1
        have hq_mem := List.mem_of_find?_eq_some hfind
        have hq_j : q.1 = j := by simpa [beq_iff_eq] using List.find?_some hfind
        have hOrb1 := galOrbit_finset_of_stab htUB0_gal htUB0_idx
          (fun u hu => (hw'₁_stab u (htUB0_le hu)).2 hu)
          (pairs := [(g * p.2, q.2)]) fun r hr => by
            simp only [List.mem_singleton] at hr; subst hr
            exact ⟨hG'G (G'.mul_mem hgG' (hUG' (horbU_val p hp).1)), hG'G (hUG' (horbU_val q hq_mem).1)⟩
        have hsep_ff : (sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]).run O = false := by
          cases hrv : (sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]).run O <;> simp_all
        have heq_w : slpVal ℓ (w'₁.relabel ⇑(g * p.2)) = slpVal ℓ (w'₁.relabel q.2) := by
          by_contra hne
          have htrue : (sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]).run O = true :=
            (sepPairsRelabelP_spec hO hg hOrb1).2 fun r hr => by
              simp only [List.mem_singleton] at hr; subst hr; exact hne
          rw [htrue] at hsep_ff; cases hsep_ff
        exact ⟨q, hq_mem, hq_j, heq_w⟩
    · intro hgW p hp
      obtain ⟨q, hq, hq_j, heq_w⟩ := hgW.2 p hp
      have hfind_q : orbU.find? (fun q' => q'.1 == blockPermOf B (g * p.2) ⟨0, hBpos⟩) = some q := by
        have hf := horb_len_eq.2 q hq
        refine (congrArg (fun f' => orbU.find? f') ?_).trans hf
        funext q'; simp [hq_j, idx0]
      rw [hfind_q]
      dsimp only
      rw [Prog.run_bind, Prog.run_pure']
      have hOrb1 := galOrbit_finset_of_stab htUB0_gal htUB0_idx
        (fun u hu => (hw'₁_stab u (htUB0_le hu)).2 hu)
        (pairs := [(g * p.2, q.2)]) fun r hr => by
          simp only [List.mem_singleton] at hr; subst hr
          exact ⟨hG'G (G'.mul_mem hgG' (hUG' (horbU_val p hp).1)), hG'G (hUG' (horbU_val q hq).1)⟩
      have hfalse : (sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]).run O = false := by
        cases hrv : (sepPairsRelabelP f a (B.length * M) w'₁ [(g * p.2, q.2)]).run O
        · rfl
        · exfalso
          exact (sepPairsRelabelP_spec hO hg hOrb1).1 hrv (g * p.2, q.2) List.mem_cons_self heq_w
      simp [hfalse]
  · refine ⟨fun t ht => ?_, horbU_tr.2.1, fun t₁ h1 t₂ h2 ht => ?_, fun w hw => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      exact hUW' (horbU_val p hp).1
    · exact horbU_tr.2.2.1 t₁ h1 t₂ h2
        ⟨U.mul_mem (U.inv_mem (by obtain ⟨p₁, hp₁, rfl⟩ := List.mem_map.1 h1; exact (horbU_val p₁ hp₁).1))
          (by obtain ⟨p₂, hp₂, rfl⟩ := List.mem_map.1 h2; exact (horbU_val p₂ hp₂).1), ht.2⟩
    · obtain ⟨p, hp, hp_idx⟩ := horbU_cov (blockPermOf B w idx0)
      refine ⟨p.2, List.mem_map.2 ⟨p, hp, rfl⟩, ⟨W'.mul_mem (W'.inv_mem (hUW' (horbU_val p hp).1)) hw, (hG'B0_def _).2 ?_⟩⟩
      refine ⟨G'.mul_mem (G'.inv_mem (hUG' (horbU_val p hp).1)) (hWG' hw), ?_⟩
      rw [blockPermOf_pts_mul hIs hGpts (G'.inv_mem (hUG' (horbU_val p hp).1)) (hWG' hw) idx0]
      have hinv_eq : blockPermOf B p.2⁻¹ = (blockPermOf B p.2)⁻¹ :=
        blockPermOf_pts_inv hIs hGpts (hUG' (horbU_val p hp).1)
      rw [hinv_eq]
      change (blockPermOf B p.2)⁻¹ (blockPermOf B w idx0) = idx0
      rw [← hp_idx, ← (horbU_val p hp).2, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
  · intro u hu; exact (hw'₁_stab u hu.2).2 (hWcap hu)
  · intro g hgG' hgNotW'
    by_contra hall
    push Not at hall
    apply hgNotW'
    refine ⟨hgG', (hmem_iff_TU g hgG').2 fun p hp => ?_⟩
    exact hall p hp

theorem subcase4b_symm_zW'_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M B_len : ℕ} {pts : List (Fin f.natDegree)}
    {G' W' G'_B0 : Subgroup (Perm (Fin f.natDegree))}
    (hG'G : G' ≤ GalLab f ℓ) (hWG' : W' ≤ G') (hW'_idx : W'.relIndex (GalLab f ℓ) ≤ M)
    {orbU : List (Fin B_len × Perm (Fin f.natDegree))}
    {w'₁ : SLP f.natDegree} (hw'₁_wf : w'₁.WellFormed) (hw'₁_vars : w'₁.VarsIn pts)
    (hOrb_vars : ∀ p ∈ orbU, ∀ x ∈ pts, p.2 x ∈ pts)
    (hOrb_tr : IsLeftTransversal W' (W' ⊓ G'_B0) (orbU.map Prod.snd))
    (hFix : ∀ u ∈ W' ⊓ G'_B0, slpVal ℓ (w'₁.relabel ⇑u) = slpVal ℓ w'₁)
    (hDiff : ∀ g ∈ G', g ∉ W' → ∃ p ∈ orbU, ∀ q ∈ orbU,
      slpVal ℓ (w'₁.relabel ⇑(g * p.2)) ≠ slpVal ℓ (w'₁.relabel ⇑q.2))
    {ts_G'W' : List (Perm (Fin f.natDegree))}
    (hts_tr : IsLeftTransversal G' W' ts_G'W') (hts_hd : ts_G'W'.head? = some 1) :
    let z := (symmetrizeSLPP f a M w'₁ (orbU.map Prod.snd) ts_G'W').run O
    z.WellFormed ∧
    z.VarsIn pts ∧
    z.gates.length = orbU.length * (w'₁.gates.length + 2) + 2 ∧
    z.deg ≤ max 1 (max w'₁.deg 1 + 1) + orbU.length * (max w'₁.deg 1 + 1) ∧
    (∀ B₀ : ℕ, 2 ≤ B₀ → bitLen ((orbU.length * ts_G'W'.tail.length : ℕ) : ℤ) ≤ B₀ →
      w'₁.ConstBitsLe B₀ → z.ConstBitsLe B₀) ∧
    (∀ g ∈ G', slpVal ℓ (z.relabel ⇑g) = slpVal ℓ z ↔ g ∈ W') := by
  intro z
  set ts_KW := orbU.map Prod.snd
  set zs := ts_KW.map fun (c : Perm (Fin f.natDegree)) => w'₁.relabel (⇑c)
  have hzsW : ∀ w ∈ zs, w.WellFormed := fun w hw => by
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hw; exact slp_wellFormed_relabel hw'₁_wf c
  have hzs_vars : ∀ w ∈ zs, w.VarsIn pts := fun w hw => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hc
    exact SLP.varsIn_mono (fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact hOrb_vars p hp x hx)
      (SLP.varsIn_relabel p.2 hw'₁_vars)
  set test : ℤ → GProg Bool := fun t => sepFromOneP f a M (prodShiftSLP f.natDegree t zs) ts_G'W'.tail
  set t0 := (findSepIntP 0 (ts_KW.length * ts_G'W'.tail.length) test).run O
  have hz_eq : z = prodShiftSLP f.natDegree t0 zs := by
    simp [z, symmetrizeSLPP, Prog.run_bind, t0, test, zs, ts_KW]
  have hz_eval : ∀ (t : ℤ) (g : Perm (Fin f.natDegree)),
      slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel ⇑g) =
        ∏ j : Fin ts_KW.length, ((t : ℂ) - slpVal ℓ (w'₁.relabel ⇑(g * ts_KW[j]))) := by
    intro t g
    change ((prodShiftSLP f.natDegree t zs).relabel g).eval (fun i => (ℓ i : ℂ)) = _
    rw [SLP.eval_relabel, (prodShiftSLP_spec.{0} f.natDegree t zs hzsW).2.1, list_map_prod_eq_fin_prod]
    refine Fintype.prod_equiv (finCongr (List.length_map fun c : Perm (Fin f.natDegree) => w'₁.relabel c)) _ _ fun j => ?_
    rw [Fin.getElem_fin]
    simp only [zs, List.getElem_map]
    congr 1
    rw [← SLP.eval_relabel]
    change slpVal ℓ ((w'₁.relabel ts_KW[j.1]).relabel g) = slpVal ℓ (w'₁.relabel ⇑(g * ts_KW[j.1]))
    rw [slp_relabel_comp]
  have hzK_fix : ∀ (t : ℤ) (k : Perm (Fin f.natDegree)), k ∈ W' →
      slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel ⇑k) =
        slpVal ℓ (prodShiftSLP f.natDegree t zs) := by
    intro t k hk
    obtain ⟨σ, hσ⟩ := leftTransversal_perm hOrb_tr hk
    rw [hz_eval t k, show slpVal ℓ (prodShiftSLP f.natDegree t zs) =
        slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel (1 : Perm (Fin f.natDegree))) by rw [slp_relabel_one],
      hz_eval t 1]
    refine Fintype.prod_equiv σ _ _ fun j => ?_
    simp only [one_mul]; congr 1
    have h1 := hFix _ (hσ j)
    have hσW : ts_KW[σ j] ∈ W' := hOrb_tr.1 _ (List.getElem_mem _)
    have h2 := slpVal_relabel_eq_of_mem_galLab (hG'G (hWG' hσW)) h1
    rw [slp_relabel_comp, show ts_KW[σ j] * ((ts_KW[σ j])⁻¹ * (k * ts_KW[j])) = k * ts_KW[j] by group] at h2
    exact h2
  have hG'W'_tail := isLeftTransversal_tail_spec hts_tr hts_hd
  have hsep_iff : ∀ t : ℤ,
      (test t).run O = true ↔
      ∀ g ∈ ts_G'W'.tail, slpVal ℓ ((prodShiftSLP f.natDegree t zs).relabel ⇑g) ≠
        slpVal ℓ (prodShiftSLP f.natDegree t zs) := by
    intro t
    unfold test sepFromOneP
    have horb := galOrbit_finset_of_stab (hWG'.trans hG'G) hW'_idx (hzK_fix t)
      (pairs := ts_G'W'.tail.map fun g => (1, g)) fun p hp => by
        obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
        exact ⟨(GalLab f ℓ).one_mem, hG'G (hG'W'_tail.1 g hg).1⟩
    rw [sepPairsRelabelP_spec hO hg horb]
    constructor
    · intro h g hg heq
      have h1 := h (1, g) (List.mem_map.2 ⟨g, hg, rfl⟩)
      rw [slp_relabel_one] at h1; exact h1 heq.symm
    · intro h p hp
      obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
      rw [slp_relabel_one]; exact (h g hg).symm
  let zBase : Fin ts_KW.length → ℂ := fun j => slpVal ℓ (w'₁.relabel ⇑ts_KW[j])
  let wVecs : List (Fin ts_KW.length → ℂ) :=
    ts_G'W'.tail.map fun g j => slpVal ℓ (w'₁.relabel ⇑(g * ts_KW[j]))
  have hKW_ne : ts_KW ≠ [] := by
    obtain ⟨c, hc, -⟩ := hOrb_tr.2.2.2 1 W'.one_mem
    exact List.ne_nil_of_mem hc
  have hKW_pos : 0 < ts_KW.length := List.length_pos_iff.2 hKW_ne
  have hw_miss : ∀ w ∈ wVecs, ∃ j : Fin ts_KW.length, ∀ k : Fin ts_KW.length, w j ≠ zBase k := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hw
    obtain ⟨p, hp, hne⟩ := hDiff g (hG'W'_tail.1 g hg).1 (hG'W'_tail.1 g hg).2
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    refine ⟨⟨i, by simpa [ts_KW] using hi⟩, fun k => ?_⟩
    obtain ⟨q, hq, hq_eq⟩ := List.mem_map.1 (List.getElem_mem k.isLt : ts_KW[k] ∈ ts_KW)
    dsimp only [zBase]
    have h1 : ts_KW[(⟨i, by simpa [ts_KW] using hi⟩ : Fin ts_KW.length)] = orbU[i].2 := by simp [ts_KW]
    have h2 : ts_KW[k] = q.2 := hq_eq.symm
    rw [h1, h2]
    exact hne q hq
  obtain ⟨tW, htW_le, htW_ne⟩ := exists_prodShift_sep zBase wVecs hw_miss
  have htW_bnd : tW ≤ ts_KW.length * ts_G'W'.tail.length := by simpa [wVecs] using htW_le
  have hex_t : ∃ k : ℕ, k ≤ ts_KW.length * ts_G'W'.tail.length ∧
      (test ((0 + k : ℕ) : ℤ)).run O = true := by
    refine ⟨tW, htW_bnd, ?_⟩
    simpa only [Nat.zero_add] using (hsep_iff (tW : ℤ)).2 fun g hg => by
      rw [hz_eval _ g, show slpVal ℓ (prodShiftSLP f.natDegree _ zs) =
          slpVal ℓ ((prodShiftSLP f.natDegree _ zs).relabel (1 : Perm (Fin f.natDegree))) by
          rw [slp_relabel_one], hz_eval _ 1]
      exact htW_ne (fun j => slpVal ℓ (w'₁.relabel ⇑(g * ts_KW[j]))) (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hfind := findSepIntP_spec O 0 (ts_KW.length * ts_G'W'.tail.length) test hex_t
  have hsp := prodShiftSLP_spec.{0} f.natDegree t0 zs hzsW
  have hsumG : (zs.map fun w => w.gates.length + 2).sum = orbU.length * (w'₁.gates.length + 2) := by
    have : zs.map (fun w => w.gates.length + 2) =
        List.replicate orbU.length (w'₁.gates.length + 2) := by
      apply List.ext_getElem (by simp [zs, ts_KW]); intro j _ _; simp [zs, ts_KW, SLP.relabel]
    rw [this, List.sum_replicate, smul_eq_mul]
  have hsumD : (zs.map fun w => max w.deg 1 + 1).sum = orbU.length * (max w'₁.deg 1 + 1) := by
    have : zs.map (fun w => max w.deg 1 + 1) =
        List.replicate orbU.length (max w'₁.deg 1 + 1) := by
      apply List.ext_getElem (by simp [zs, ts_KW]); intro j _ _; simp [zs, ts_KW, slp_deg_relabel]
    rw [this, List.sum_replicate, smul_eq_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hz_eq]; exact hsp.1
  · rw [hz_eq]; exact prodShiftSLP_varsIn t0 zs pts hzs_vars
  · rw [hz_eq, hsp.2.2.1, hsumG, add_comm]
  · rw [hz_eq]
    refine hsp.2.2.2.1.trans ?_
    rw [hsumD]
    exact Nat.add_le_add_right (le_max_left _ _) _
  · intro B₀ hB2 hB_bit hwcb
    rw [hz_eq]
    have hbits_t0 : bitLen t0 ≤ B₀ := by
      have hmono : bitLen t0 ≤ bitLen ((orbU.length * ts_G'W'.tail.length : ℕ) : ℤ) := by
        have h0 : (0 : ℤ) ≤ t0 := hfind.1
        have hle : t0 ≤ ((orbU.length * ts_G'W'.tail.length : ℕ) : ℤ) := by
          dsimp only [t0]
          simpa only [Nat.zero_add, ts_KW, List.length_map] using hfind.2.1
        unfold bitLen
        exact Nat.add_le_add_right (Nat.size_le_size (by omega)) 1
      exact hmono.trans hB_bit
    refine prodShiftSLP_constBitsLe hbits_t0 hB2 zs fun w hw => ?_
    obtain ⟨c, _, rfl⟩ := List.mem_map.1 hw
    exact (SLP.constBitsLe_relabel c B₀).2 hwcb
  · intro g hgG'
    rw [hz_eq]
    refine ⟨fun h => ?_, fun h => hzK_fix t0 g h⟩
    obtain ⟨t, ht, htg⟩ := hts_tr.2.2.2 g hgG'
    by_cases ht1 : t = 1
    · subst ht1; simpa using htg
    · exfalso
      have ht_tl : t ∈ ts_G'W'.tail := by
        cases hts_eq : ts_G'W' with
        | nil => simp [hts_eq] at hts_hd
        | cons x xs =>
          rw [hts_eq] at hts_hd ht
          simp only [List.head?_cons, Option.some.injEq] at hts_hd
          subst hts_hd
          exact (List.mem_cons.1 ht).resolve_left ht1
      have hfix_t := (hsep_iff t0).1 hfind.2.2 t ht_tl
      have hmul : t * (t⁻¹ * g) = g := by group
      have htg_fix := hzK_fix t0 (t⁻¹ * g) htg
      have hrot := slpVal_relabel_eq_of_mem_galLab (hG'G (hts_tr.1 t ht)) htg_fix
      rw [slp_relabel_comp, hmul, h] at hrot
      exact hfix_t hrot.symm

end Subcase4bBridge

/-! ## 2. Recursive `NormalSubgroupInv` programs (`normalSubgroupInvAuxP`, `normalSubgroupInvSLPP`) -/

section RecursivePrograms

/-- Sequential orbit-by-orbit projection loop for Case 3 (intransitive action on `pts`).
Maintains `(mReds, ts_GM, zOpt)` invariant `U ≤ M ≤ G` with `IsLeftTransversal G M ts_GM` and
`zOpt = some z₁` certifying `Stab_G(z₁) = M` whenever `M < G`. -/
def intransFoldAuxP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree))
    (gReds uReds : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
    (mReds ts_GM : List (Perm (Fin f.natDegree))) (zOpt : Option (SLP f.natDegree)) :
    List (List (Fin pts.length)) → GProg (SLP f.natDegree)
  | [] => do
    let n := f.natDegree
    let bEq ← isSubgroupGenP n mReds uReds
    if bEq then
      pure (zOpt.getD ⟨[.const 0]⟩)
    else do
      let z₂ ← solvableQuotInvP f a M mReds uReds pts
      match zOpt with
      | none => pure z₂
      | some z₁ => do
        let uChain ← stabChainP n uReds
        let (_, ts_GU) ← cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M
        combineSLPsAddP f a M z₁ z₂ ts_GU.tail
  | o :: osRest =>
    if o.length ≤ 1 then
      intransFoldAuxP f a M rec gReds uReds pts mReds ts_GM zOpt osRest
    else do
      let n := f.natDegree
      let oPts := o.map fun i : Fin pts.length => pts[i]
      let kGens ← pointStabChainP n mReds oPts
      let tildeU0 := uReds ++ kGens
      let bDone ← isSubgroupGenP n mReds tildeU0
      if bDone then
        intransFoldAuxP f a M rec gReds uReds pts mReds ts_GM zOpt osRest
      else do
        let tildeUGens ← simsReduceP tildeU0
        let z_o ← rec mReds tildeUGens oPts
        let pr ← homPreimageP n oPts.length mReds (restrictPerm oPts)
          (tildeUGens.map (restrictPerm oPts)) M
        let mNext := pr.1
        let ts_MM := pr.2
        let ts_GM' := composeTransversals ts_GM ts_MM
        let zOpt' ← match zOpt with
          | none => pure (some z_o)
          | some z₁ => do
            let zNew ← combineSLPsAddP f a M z₁ z_o ts_GM'.tail
            pure (some zNew)
        intransFoldAuxP f a M rec gReds uReds pts mNext ts_GM' zOpt' osRest

#assert_computable GaloisGroups.E2E.Primitive.intransFoldAuxP

/-- Combine a top block-action invariant `zTop` (`Stab_G(zTop) = G'`) with a subgroup invariant
`zSub` (`Stab_{G'}(zSub) = U`) along `ts_GU` (`G / U`). -/
def combineTopInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (gReds uReds : List (Perm (Fin f.natDegree)))
    (zTop zSub : SLP f.natDegree) : GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let uChain ← stabChainP n uReds
  let (_, ts_GU) ← cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M
  combineSLPsAddP f a M zTop zSub ts_GU.tail

#assert_computable GaloisGroups.E2E.Primitive.combineTopInvP

/-- Subcase 4b of `NormalSubgroupInv`: `U` is transitive on maximal blocks `B = b0 :: rest` and
`(U ∩ G'_{B0})|_{b0} < G'_{B0}|_{b0}`. Constructs `z'_U` with `Stab_{G'}(z'_U) = U`. -/
def subcase4bInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree))
    (pts : List (Fin f.natDegree)) (b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
    (g'Reds uReds g'B0Gens uB0Gens : List (Perm (Fin f.natDegree)))
    (orbU : List (Fin (b0 :: rest).length × Perm (Fin f.natDegree))) :
    GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let B := b0 :: rest
  let jGens ← pointStabChainP n g'B0Gens b0
  let tildeUB0Gens ← simsReduceP (uB0Gens ++ jGens)
  let w₁ ← rec g'B0Gens tildeUB0Gens b0
  let c₀ ← sepBlockProdsP f a (B.length * B.length * M + B.length) B
  let sb0 := blockProdAtSLP n c₀ b0
  let tildeUChain ← stabChainP n tildeUB0Gens
  let (_, tsB0) ← cosetSubgroupBFSP n g'B0Gens (fun g => memChainP tildeUChain g) M
  let idx0 : Fin B.length := ⟨0, Nat.zero_lt_succ _⟩
  let uMoved := (orbU.filter fun p => p.1 != idx0).map Prod.snd
  let pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
  let μ ← findSepIntP 1 pairList.length fun m =>
    sepPairsRelabelP f a (B.length * M) (slpAddConstMul w₁ sb0 m) pairList
  let w'₁ := slpAddConstMul w₁ sb0 μ
  let (w'Gens, tsG'W') ← cosetSubgroupBFSP n g'Reds (fun g => subcase4bMemW'P f a M B orbU w'₁ g) M
  let zW' ← symmetrizeSLPP f a M w'₁ (orbU.map Prod.snd) tsG'W'
  let bW'eq ← isSubgroupGenP n w'Gens uReds
  if bW'eq then
    pure zW'
  else do
    let zSub ← rec w'Gens uReds pts
    let uChain ← stabChainP n uReds
    let (_, tsG'U) ← cosetSubgroupBFSP n g'Reds (fun g => memChainP uChain g) M
    combineSLPsAddP f a M zW' zSub tsG'U.tail

#assert_computable GaloisGroups.E2E.Primitive.subcase4bInvP

/-- Fueled recursive engine for Theorem 3.1 (`NormalSubgroupInv`). -/
def normalSubgroupInvAuxP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) :
    ℕ → List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree)
  | 0, _, _, _ => pure ⟨[.const 0]⟩
  | fuel + 1, gGens, uGens, pts => do
    let n := f.natDegree
    let gReds ← simsReduceP gGens
    let uReds ← simsReduceP uGens
    if pts.length ≤ 1 then
      pure ⟨[.const 0]⟩
    else do
      let uEq ← isSubgroupGenP n gReds uReds
      if uEq then
        pure ⟨[.const 0]⟩
      else do
        let gOnPts := gReds.map (restrictPerm pts)
        let os ← computeOrbitsP pts.length gOnPts
        if 2 ≤ os.length then
          intransFoldAuxP f a M (normalSubgroupInvAuxP f a M fuel) gReds uReds pts gReds [1] none os
        else do
          let mb ← findMaximalBlocksP pts.length gOnPts
          match mb with
          | none =>
            let B := pts.map fun x => [x]
            primInvOnPtsP f a M B gReds (gReds.map (blockPermOf B)) (uReds.map (blockPermOf B))
          | some B0 =>
            let B := B0.map fun b => b.map fun i : Fin pts.length => pts[i]
            match B with
            | [] => pure ⟨[.const 0]⟩
            | b0 :: rest => do
              let idx0 : Fin (b0 :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
              let gBGens := gReds.map (blockPermOf (b0 :: rest))
              let uBGens := uReds.map (blockPermOf (b0 :: rest))
              let bG'eq ← isSubgroupGenP (b0 :: rest).length gBGens uBGens
              if bG'eq then do
                let stU ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length
                let stG' ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) gReds idx0 (b0 :: rest).length
                let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
                if b4a then
                  solvableQuotInvP f a M gReds uReds pts
                else
                  subcase4bInvP f a M (normalSubgroupInvAuxP f a M fuel) pts b0 rest
                    gReds uReds stG'.1 stU.1 stU.2
              else do
                let zTop ← primInvOnPtsP f a M (b0 :: rest) gReds gBGens uBGens
                let prG' ← homPreimageP n (b0 :: rest).length gReds (blockPermOf (b0 :: rest)) uBGens M
                let g'Reds := prG'.1
                let bG'U ← isSubgroupGenP n g'Reds uReds
                if bG'U then
                  pure zTop
                else do
                  let stU ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length
                  let z'_U ←
                    if !(stU.2.length == (b0 :: rest).length) then
                      normalSubgroupInvAuxP f a M fuel g'Reds uReds pts
                    else do
                      let stG' ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) g'Reds idx0 (b0 :: rest).length
                      let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
                      if b4a then
                        solvableQuotInvP f a M g'Reds uReds pts
                      else
                        subcase4bInvP f a M (normalSubgroupInvAuxP f a M fuel) pts b0 rest
                          g'Reds uReds stG'.1 stU.1 stU.2
                  combineTopInvP f a M gReds uReds zTop z'_U

#assert_computable GaloisGroups.E2E.Primitive.normalSubgroupInvAuxP

/-- Top-level `NormalSubgroupInv(G, U, pts)` (`Full_B_Algorithm.md` Theorem 3.1).
Passes `M_amb := pts.length * M` so ambient stabilizer indices `≤ M_amb` stay invariant
across every recursive block projection (`|B| · |b0| = |pts|`). -/
def normalSubgroupInvSLPP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)) :
    GProg (SLP f.natDegree) :=
  let M_amb := pts.length * M
  normalSubgroupInvAuxP f a M_amb (pts.length + Nat.size M_amb + 2) gGens uGens pts

#assert_computable GaloisGroups.E2E.Primitive.normalSubgroupInvSLPP

end RecursivePrograms

end GaloisGroups.E2E.Primitive

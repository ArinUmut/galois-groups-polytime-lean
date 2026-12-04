import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreStepAAndII

/-!
# Case III Helpers & Vandermonde Assembly for `GiantCoreTree` (`O2_GiantCoreTree.md` Theorem 2.4)

This module provides the algebraic and combinatorial ingredients for Case III (`d ≥ 5`,
`A_d ≤ G_top ≤ S_d`):
1. `inPStar_quot_group_congr`: congruence of `InPStar (U ⧸ K.subgroupOf U)` under subgroup equality.
2. `treePotential_eq_of_treeMapsTo`: invariance of `treePotential` under tree isomorphism.
3. `alternatingGroup_transitive`: transitivity of `A_d` for `d ≥ 3`.
4. Vandermonde determinant identities (`orderedIndexPairs_vdm_eq_det`, `vdm_det_comp_perm`,
   `vdm_det_ne_zero_of_injective`).
5. `inPStar_subcaseIII1`: Subcase III.1 `InPStar` theorem via depth-2 subnormality.
6. `caseIII_vdm_assemble_spec`: Step 5 of Case III (`G_top = A_d` vs. `G_top = S_d` Vandermonde
   assembly).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Auxiliary lemmas for Case III -/

section CaseIIIHelpers

theorem inPStar_quot_group_congr {n : ℕ} {U₁ U₂ K₁ K₂ : Subgroup (Perm (Fin n))}
    (hU : U₁ = U₂) (hK : K₁ = K₂)
    [h1 : (K₁.subgroupOf U₁).Normal] [h2 : (K₂.subgroupOf U₂).Normal]
    (hp : InPStar (U₁ ⧸ K₁.subgroupOf U₁)) : InPStar (U₂ ⧸ K₂.subgroupOf U₂) := by
  subst hU
  subst hK
  convert hp

/-- Any tree isomorphism `TreeMapsTo g T₁ T₂` between valid trees preserves `treePotential` under
conjugation by `g`. -/
theorem treePotential_eq_of_treeMapsTo {n : ℕ} {g : Perm (Fin n)} {T₁ T₂ : RootTree n}
    (hV₁ : T₁.Valid) (hV₂ : T₂.Valid) (hmt : TreeMapsTo g T₁ T₂)
    {A : Subgroup (Perm (Fin n))} (hA : A ≤ autTree T₁) :
    treePotential (A.map (MulAut.conj g).toMonoidHom) T₂ = treePotential A T₁ := by
  induction hmt generalizing A with
  | leaf _ => rfl
  | @node cs₁ cs₂ hlen τ hτ ih =>
    cases hV₁ with | node hd₁ hch₁ hnd₁ =>
    cases hV₂ with | node hd₂ hch₂ hnd₂ =>
    have hV₁' : (RootTree.node cs₁).Valid := RootTree.Valid.node hd₁ hch₁ hnd₁
    have hV₂' : (RootTree.node cs₂).Valid := RootTree.Valid.node hd₂ hch₂ hnd₂
    let e : Fin cs₁.length ≃ Fin cs₂.length := τ.trans (finCongr hlen)
    have htop_conj : ∀ a ∈ A, topPermOfTree cs₂ (g * a * g⁻¹) = e.permCongr (topPermOfTree cs₁ a) := by
      intro a ha
      refine topPermOfTree_unique hV₂' fun j => ?_
      let i : Fin cs₁.length := e.symm j
      have hji : finCongr hlen (τ i) = j := by simp [i, e]
      have hcsj : cs₂[finCongr hlen (τ i)] = cs₂[j] :=
        congrArg (fun idx : Fin cs₂.length => cs₂[idx]) hji
      have h1 : TreeMapsTo g⁻¹ cs₂[j] cs₁[i] := treeMapsTo_symm (hcsj ▸ hτ i)
      have h2 : TreeMapsTo a cs₁[i] cs₁[topPermOfTree cs₁ a i] := topPermOfTree_spec hV₁' (hA ha) i
      have h3 : TreeMapsTo g cs₁[topPermOfTree cs₁ a i] cs₂[e (topPermOfTree cs₁ a i)] :=
        hτ (topPermOfTree cs₁ a i)
      have hcomp := treeMapsTo_comp (treeMapsTo_comp h1 h2) h3
      have hp : g * (a * g⁻¹) = g * a * g⁻¹ := by group
      rw [hp] at hcomp
      simpa [i, Equiv.permCongr_apply] using hcomp
    have hact_eq : nodeActionOf (A.map (MulAut.conj g).toMonoidHom) cs₂ = nodeActionOf A cs₁ := by
      have hiff1 : (∀ x ∈ A.map (MulAut.conj g).toMonoidHom, topPermOfTree cs₂ x = 1) ↔
          (∀ a ∈ A, topPermOfTree cs₁ a = 1) := by
        constructor
        · intro h a ha
          have h1 := h (g * a * g⁻¹) ⟨a, ha, rfl⟩
          change topPermOfTree cs₂ (g * a * g⁻¹) = 1 at h1
          rw [htop_conj a ha] at h1
          exact e.permCongr.injective (by rw [h1]; ext j; simp [Equiv.permCongr_apply])
        · rintro h _ ⟨a, ha, rfl⟩
          change topPermOfTree cs₂ (g * a * g⁻¹) = 1
          rw [htop_conj a ha, h a ha]; ext j; simp [Equiv.permCongr_apply]
      have hiff2 : (∀ σ : Perm (Fin cs₂.length), ∃ x ∈ A.map (MulAut.conj g).toMonoidHom,
            topPermOfTree cs₂ x = σ) ↔
          (∀ σ : Perm (Fin cs₁.length), ∃ a ∈ A, topPermOfTree cs₁ a = σ) := by
        constructor
        · intro h σ
          obtain ⟨_, ⟨a, ha, rfl⟩, htop⟩ := h (e.permCongr σ)
          change topPermOfTree cs₂ (g * a * g⁻¹) = e.permCongr σ at htop
          rw [htop_conj a ha] at htop
          exact ⟨a, ha, e.permCongr.injective htop⟩
        · intro h σ
          obtain ⟨a, ha, htop⟩ := h (e.symm.permCongr σ)
          refine ⟨g * a * g⁻¹, ⟨a, ha, rfl⟩, ?_⟩
          change topPermOfTree cs₂ (g * a * g⁻¹) = σ
          rw [htop_conj a ha, htop]; ext j; simp [Equiv.permCongr_apply]
      unfold nodeActionOf
      by_cases h1 : ∀ a ∈ A, topPermOfTree cs₁ a = 1
      · rw [if_pos (hiff1.2 h1), if_pos h1]
      · have h1' : ¬ ∀ x ∈ A.map (MulAut.conj g).toMonoidHom, topPermOfTree cs₂ x = 1 :=
          fun h => h1 (hiff1.1 h)
        rw [if_neg h1', if_neg h1]
        by_cases h2 : ∀ σ : Perm (Fin cs₁.length), ∃ a ∈ A, topPermOfTree cs₁ a = σ
        · rw [if_pos (hiff2.2 h2), if_pos h2]
        · have h2' : ¬ ∀ σ : Perm (Fin cs₂.length), ∃ x ∈ A.map (MulAut.conj g).toMonoidHom,
              topPermOfTree cs₂ x = σ := fun h => h2 (hiff2.1 h)
          rw [if_neg h2', if_neg h2]
    have hlist_prod : ∀ (B : Subgroup (Perm (Fin n))) (l : List (RootTree n)),
        treePotentialList B l = ∏ i : Fin l.length, treePotential (B ⊓ autTree l[i]) l[i] := by
      intro B l; induction l with
      | nil => simp [treePotentialList]
      | cons c tl ihL =>
        change treePotentialList B (c :: tl) =
          ∏ i : Fin (tl.length + 1), treePotential (B ⊓ autTree (c :: tl)[i]) (c :: tl)[i]
        rw [Fin.prod_univ_succ]; simp [treePotentialList, ihL]
    have hprod_eq : treePotentialList (A.map (MulAut.conj g).toMonoidHom) cs₂ = treePotentialList A cs₁ := by
      rw [hlist_prod, hlist_prod]
      refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
      have hsub_eq : (A.map (MulAut.conj g).toMonoidHom) ⊓ autTree cs₂[e i] =
          (A ⊓ autTree cs₁[i]).map (MulAut.conj g).toMonoidHom := by
        ext x; constructor
        · rintro ⟨⟨a, ha, rfl⟩, hx⟩
          refine ⟨a, ⟨ha, ?_⟩, rfl⟩
          have hcomp := treeMapsTo_comp (treeMapsTo_comp (hτ i) hx) (treeMapsTo_symm (hτ i))
          have hp : g⁻¹ * ((MulAut.conj g).toMonoidHom a * g) = a := by
            change g⁻¹ * (g * a * g⁻¹ * g) = a; group
          rw [hp] at hcomp; exact hcomp
        · rintro ⟨a, ⟨ha, hca⟩, rfl⟩
          refine ⟨⟨a, ha, rfl⟩, ?_⟩
          have hcomp := treeMapsTo_comp (treeMapsTo_comp (treeMapsTo_symm (hτ i)) hca) (hτ i)
          have hp : g * (a * g⁻¹) = g * a * g⁻¹ := by group
          rw [hp] at hcomp; exact hcomp
      rw [hsub_eq]
      exact (ih i (hch₁ cs₁[i] (List.getElem_mem _)) (hch₂ cs₂[e i] (List.getElem_mem _)) inf_le_right).symm
    simp only [treePotential, hact_eq, hlen, hprod_eq]

/-- `alternatingGroup (Fin d)` acts transitively on `Fin d` for `3 ≤ d`. -/
theorem alternatingGroup_transitive {d : ℕ} (hd : 3 ≤ d) (i j : Fin d) :
    ∃ σ ∈ alternatingGroup (Fin d), σ i = j := by
  by_cases hij : i = j
  · subst hij; exact ⟨1, (alternatingGroup (Fin d)).one_mem, rfl⟩
  · have hex : ∃ k : Fin d, k ≠ i ∧ k ≠ j := by
      by_contra hall; push Not at hall
      have hsub : (Finset.univ : Finset (Fin d)) ⊆ {i, j} := fun k _ => by
        by_cases hki : k = i
        · simp [hki]
        · simp [hall k hki]
      have hcard := Finset.card_le_card hsub
      have h2 : ({i, j} : Finset (Fin d)).card ≤ 2 := Finset.card_le_two
      simp only [Finset.card_univ, Fintype.card_fin] at hcard
      omega
    obtain ⟨k, hki, hkj⟩ := hex
    refine ⟨Equiv.swap i j * Equiv.swap j k, ?_, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap hij, Equiv.Perm.sign_swap hkj.symm]
      rfl
    · rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hij hki.symm, Equiv.swap_apply_left]

/-- Exact equality between the `orderedIndexPairs` product and `Matrix.det_vandermonde`. -/
theorem orderedIndexPairs_vdm_eq_det {R : Type*} [CommRing R] (idxs : List ℕ) (w : ℕ → R) :
    ((orderedIndexPairs idxs).map fun p => w p.2 - w p.1).prod =
      (Matrix.vandermonde fun i : Fin idxs.length => w idxs[i]).det := by
  rw [Matrix.det_vandermonde]
  induction idxs with
  | nil => simp [orderedIndexPairs]
  | cons a tl ih =>
    simp only [orderedIndexPairs, List.map_append, List.prod_append, List.map_map, List.length_cons]
    rw [ih, Fin.prod_univ_succ]
    congr 1
    · have hIoi : (Finset.Ioi (0 : Fin (tl.length + 1))) = Finset.univ.image Fin.succ := by
        ext j; simp only [Finset.mem_Ioi, Finset.mem_image, Finset.mem_univ, true_and]
        cases j using Fin.cases with
        | zero => simp
        | succ k => exact ⟨fun _ => ⟨k, rfl⟩, fun _ => Fin.succ_pos k⟩
      rw [hIoi, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
      have hlist_fin : ∀ (l : List ℕ) (f : ℕ → R),
          (l.map f).prod = ∏ k : Fin l.length, f l[k] := by
        intro l f; induction l with
        | nil => simp
        | cons x rest ihL =>
          change (List.map f (x :: rest)).prod = ∏ k : Fin (rest.length + 1), f (x :: rest)[k]
          rw [Fin.prod_univ_succ]
          simp only [List.map_cons, List.prod_cons, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
            List.getElem_cons_zero, List.getElem_cons_succ, ihL]
      exact hlist_fin tl (fun b => w b - w a)
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hIoi : (Finset.Ioi i.succ) = (Finset.Ioi i).image Fin.succ := by
        ext j; simp only [Finset.mem_Ioi, Finset.mem_image]
        cases j using Fin.cases with
        | zero => simp [Fin.not_lt_zero]
        | succ k =>
          constructor
          · intro h; exact ⟨k, Fin.succ_lt_succ_iff.1 h, rfl⟩
          · rintro ⟨m, hm, hm'⟩; rw [← Fin.succ_injective _ hm']; exact Fin.succ_lt_succ_iff.2 hm
      rw [hIoi, Finset.prod_image (fun _ _ _ _ h => Fin.succ_injective _ h)]
      rfl

/-- Permuting the vector of a Vandermonde determinant multiplies it by `Equiv.Perm.sign τ`. -/
theorem vdm_det_comp_perm {R : Type*} [CommRing R] {d : ℕ} (v : Fin d → R) (τ : Perm (Fin d)) :
    (Matrix.vandermonde (v ∘ τ)).det = (Equiv.Perm.sign τ : R) * (Matrix.vandermonde v).det := by
  have hsub : Matrix.vandermonde (v ∘ τ) = (Matrix.vandermonde v).submatrix τ id := by
    ext i j; simp [Matrix.vandermonde]
  rw [hsub, Matrix.det_permute]

/-- The Vandermonde determinant of an injective vector over `ℂ` is nonzero. -/
theorem vdm_det_ne_zero_of_injective {d : ℕ} {v : Fin d → ℂ} (hv : Function.Injective v) :
    (Matrix.vandermonde v).det ≠ 0 := by
  rw [Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j hj => ?_
  exact sub_ne_zero.2 fun h => ne_of_gt (Finset.mem_Ioi.1 hj) (hv h)

/-- Helper for Subcase III.1: if `U₀ = H₁ = E ⊓ autTree cs[0]` satisfies
`InPStar (H₁ ⧸ (H₁ ⊓ fixKer cs[0]).subgroupOf H₁)`, `E ≤ autTree (.node cs)`, and the image of
`E` under `topPermOfTree cs` is `alternatingGroup (Fin d)` (`d ≥ 5`), then
`InPStar (E ⧸ (E ⊓ fixKer (.node cs)).subgroupOf E)`. -/
theorem inPStar_subcaseIII1 {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    (hd5 : 5 ≤ cs.length) (h0 : 0 < cs.length)
    {E : Subgroup (Perm (Fin n))} (hEaut : InAutTree E (.node cs))
    (hEtop : ∀ σ : Perm (Fin cs.length), (∃ e ∈ E, topPermOfTree cs e = σ) ↔ σ ∈ alternatingGroup (Fin cs.length))
    (blockReps : Fin cs.length → Perm (Fin n))
    (hRepsE : ∀ j, blockReps j ∈ E)
    (hRepsMap : ∀ j, topPermOfTree cs (blockReps j) ⟨0, h0⟩ = j)
    (hH1_pstar :
      let H₁ := E ⊓ autTree cs[0]
      letI : ((H₁ ⊓ fixKer cs[0]).subgroupOf H₁).Normal := fixKer_subgroupOf_normal inf_le_right
      InPStar (H₁ ⧸ (H₁ ⊓ fixKer cs[0]).subgroupOf H₁)) :
    letI : ((E ⊓ fixKer (.node cs)).subgroupOf E).Normal := fixKer_subgroupOf_normal hEaut
    InPStar (E ⧸ (E ⊓ fixKer (.node cs)).subgroupOf E) := by
  let H₁ := E ⊓ autTree cs[0]
  let K_E : Subgroup (Perm (Fin n)) :=
    { carrier := {e | e ∈ E ∧ topPermOfTree cs e = 1}
      one_mem' := ⟨E.one_mem, (topHom hV).map_one⟩
      mul_mem' := fun {a b} ha hb => ⟨E.mul_mem ha.1 hb.1, by
        have hm := (topHom hV).map_mul ⟨a, hEaut ha.1⟩ ⟨b, hEaut hb.1⟩
        change topPermOfTree cs (a * b) = topPermOfTree cs a * topPermOfTree cs b at hm
        rw [hm, ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha => ⟨E.inv_mem ha.1, by
        have hi := (topHom hV).map_inv ⟨a, hEaut ha.1⟩
        change topPermOfTree cs a⁻¹ = (topPermOfTree cs a)⁻¹ at hi
        rw [hi, ha.2, inv_one]⟩ }
  have hKE_le_E : K_E ≤ E := fun _ h => h.1
  have hKE_norm_E : ∀ e ∈ E, ∀ k ∈ K_E, e * k * e⁻¹ ∈ K_E := by
    intro e he k hk
    refine ⟨E.mul_mem (E.mul_mem he hk.1) (E.inv_mem he), ?_⟩
    have h1 := (topHom hV).map_mul ⟨e * k, hEaut (E.mul_mem he hk.1)⟩ ⟨e⁻¹, hEaut (E.inv_mem he)⟩
    have h2 := (topHom hV).map_mul ⟨e, hEaut he⟩ ⟨k, hEaut hk.1⟩
    have h3 := (topHom hV).map_inv ⟨e, hEaut he⟩
    change topPermOfTree cs (e * k * e⁻¹) = topPermOfTree cs (e * k) * topPermOfTree cs e⁻¹ at h1
    change topPermOfTree cs (e * k) = topPermOfTree cs e * topPermOfTree cs k at h2
    change topPermOfTree cs e⁻¹ = (topPermOfTree cs e)⁻¹ at h3
    rw [h1, h2, h3, hk.2, mul_one, mul_inv_cancel]
  have hKE_fixChild : ∀ (j : Fin cs.length), K_E ≤ autTree cs[j] := by
    intro j k hk
    have hsp := topPermOfTree_spec hV (hEaut hk.1) j
    have h1 : topPermOfTree cs k j = j := by rw [hk.2, Perm.one_apply]
    exact (congrArg (fun idx : Fin cs.length => cs[idx]) h1) ▸ hsp
  have hKE_le_H1 : K_E ≤ H₁ := fun k hk => ⟨hk.1, hKE_fixChild ⟨0, h0⟩ hk⟩
  have hKE_pstar :
      letI : ((K_E ⊓ fixKer (.node cs)).subgroupOf K_E).Normal :=
        fixKer_subgroupOf_normal (hKE_le_E.trans hEaut)
      InPStar (K_E ⧸ (K_E ⊓ fixKer (.node cs)).subgroupOf K_E) := by
    let J : ℕ → Subgroup (Perm (Fin n)) := fun i => K_E ⊓ fixKerList (cs.drop i)
    have hJ0 : J 0 = K_E ⊓ fixKer (.node cs) := by simp [J, fixKerList_eq_fixKer_node]
    have hJd : J cs.length = K_E := by ext g; simp [J, fixKerList]
    have hJle : ∀ i < cs.length, J i ≤ J (i + 1) := by
      intro i hi g ⟨hgK, hgf⟩
      refine ⟨hgK, fun c hc => hgf c ?_⟩
      rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_of_mem _ hc
    have hnorm_fkl : ∀ (ls : List (RootTree n)), (∀ c ∈ ls, c ∈ cs) →
        ∀ k ∈ K_E, ∀ x ∈ fixKerList ls, k * x * k⁻¹ ∈ fixKerList ls := by
      intro ls hls k hk x hx c hc
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (hls c hc)
      exact fixKer_normal_in_autTree cs[j] k (hKE_fixChild ⟨j, hj⟩ hk) x (hx cs[j] hc)
    have hJnorm : ∀ i < cs.length, ∀ m ∈ J (i + 1), ∀ j ∈ J i, m * j * m⁻¹ ∈ J i := by
      intro i _ m hm j hj
      exact ⟨K_E.mul_mem (K_E.mul_mem hm.1 hj.1) (K_E.inv_mem hm.1),
        hnorm_fkl (cs.drop i) (fun c hc => List.mem_of_mem_drop hc) m hm.1 j hj.2⟩
    have hKnorm : ∀ h ∈ K_E, ∀ k ∈ K_E ⊓ fixKer (.node cs), h * k * h⁻¹ ∈ K_E ⊓ fixKer (.node cs) := by
      intro h hh k hk
      refine ⟨K_E.mul_mem (K_E.mul_mem hh hk.1) (K_E.inv_mem hh), ?_⟩
      rw [← fixKerList_eq_fixKer_node] at hk ⊢
      exact hnorm_fkl cs (fun _ hc => hc) h hh k hk.2
    have hmain := inPStar_quot_of_filtration (H := K_E) (K := K_E ⊓ fixKer (.node cs))
      inf_le_left hKnorm cs.length J hJ0 hJd hJle hJnorm (fun i hi => by
        let g := blockReps ⟨i, hi⟩
        have hgE : g ∈ E := hRepsE ⟨i, hi⟩
        have hmt : TreeMapsTo g cs[0] cs[i] := by
          have hsp := topPermOfTree_spec hV (hEaut hgE) ⟨0, h0⟩
          have hcs : cs[topPermOfTree cs g ⟨0, h0⟩] = cs[i] :=
            congrArg (fun idx : Fin cs.length => cs[idx]) (hRepsMap ⟨i, hi⟩)
          exact hcs ▸ hsp
        letI : ((H₁ ⊓ fixKer cs[0]).subgroupOf H₁).Normal := fixKer_subgroupOf_normal inf_le_right
        let conjToH1 : J (i + 1) →* H₁ :=
          { toFun := fun x => ⟨g⁻¹ * x.1 * g, hKE_le_H1 (by
              have := hKE_norm_E g⁻¹ (E.inv_mem hgE) x.1 x.2.1; simpa using this)⟩
            map_one' := Subtype.ext (by change g⁻¹ * 1 * g = 1; group)
            map_mul' := fun x y => Subtype.ext (by
              change g⁻¹ * (x.1 * y.1) * g = (g⁻¹ * x.1 * g) * (g⁻¹ * y.1 * g); group) }
        let φ : J (i + 1) →* (H₁ ⧸ (H₁ ⊓ fixKer cs[0]).subgroupOf H₁) :=
          (QuotientGroup.mk' ((H₁ ⊓ fixKer cs[0]).subgroupOf H₁)).comp conjToH1
        refine ⟨_, inferInstance, φ, ?_, ?_⟩
        · ext x
          simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
            QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, conjToH1, MonoidHom.coe_mk,
            OneHom.coe_mk, Subgroup.mem_inf, J]
          have hconj_fix : g⁻¹ * x.1 * g ∈ fixKer cs[0] ↔ x.1 ∈ fixKer cs[i] := by
            constructor
            · intro hfix y hy
              have hgy : g⁻¹ y ∈ cs[0].leaves := (treeMapsTo_leaves_iff hmt (g⁻¹ y)).2 (by simpa using hy)
              have h1 := hfix (g⁻¹ y) hgy
              simp only [Perm.mul_apply] at h1
              exact g.symm.injective (by simpa using h1)
            · intro hfix y hy
              have hgy : g y ∈ cs[i].leaves := (treeMapsTo_leaves_iff hmt y).1 hy
              simp only [Perm.mul_apply, hfix (g y) hgy]
              rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
          rw [hconj_fix]
          constructor
          · rintro ⟨-, hxi⟩
            refine ⟨x.2.1, fun c hc => ?_⟩
            rw [List.drop_eq_getElem_cons hi] at hc
            rcases List.mem_cons.1 hc with rfl | hc
            · exact hxi
            · exact x.2.2 c hc
          · rintro ⟨-, hxdrop⟩
            refine ⟨hKE_le_H1 (by have := hKE_norm_E g⁻¹ (E.inv_mem hgE) x.1 x.2.1; simpa using this),
              hxdrop cs[i] ?_⟩
            rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
        · have hKE_norm_H1 : (K_E.subgroupOf H₁).Normal := ⟨fun x hx h =>
            hKE_norm_E h.1 h.2.1 x.1 hx⟩
          have hSub1 : IsSubnormal (K_E.subgroupOf H₁) := isSubnormal_of_normal _
          have hrng_le_KE : conjToH1.range ≤ K_E.subgroupOf H₁ := by
            rintro y ⟨x, rfl⟩
            change g⁻¹ * x.1 * g ∈ K_E
            have := hKE_norm_E g⁻¹ (E.inv_mem hgE) x.1 x.2.1; simpa using this
          have hrng_norm_KE : ∀ m ∈ K_E.subgroupOf H₁, ∀ n ∈ conjToH1.range,
              m * n * m⁻¹ ∈ conjToH1.range := by
            rintro m hm _ ⟨x, rfl⟩
            have hm' : g * m.1 * g⁻¹ ∈ K_E := hKE_norm_E g hgE m.1 hm
            have hx' : (g * m.1 * g⁻¹) * x.1 * (g * m.1 * g⁻¹)⁻¹ ∈ J (i + 1) :=
              ⟨K_E.mul_mem (K_E.mul_mem hm' x.2.1) (K_E.inv_mem hm'),
                hnorm_fkl (cs.drop (i + 1)) (fun c hc => List.mem_of_mem_drop hc) _ hm' x.1 x.2.2⟩
            refine ⟨⟨_, hx'⟩, ?_⟩
            apply Subtype.ext; change g⁻¹ * ((g * m.1 * g⁻¹) * x.1 * (g * m.1 * g⁻¹)⁻¹) * g =
              m.1 * (g⁻¹ * x.1 * g) * m.1⁻¹
            group
          have hSub2 : IsSubnormal conjToH1.range :=
            IsSubnormal.normal_of hSub1 hrng_le_KE hrng_norm_KE
          have hφ_rng : φ.range = conjToH1.range.map
              (QuotientGroup.mk' ((H₁ ⊓ fixKer cs[0]).subgroupOf H₁)) := by
            ext q; constructor
            · rintro ⟨x, rfl⟩; exact ⟨conjToH1 x, ⟨x, rfl⟩, rfl⟩
            · rintro ⟨y, ⟨x, rfl⟩, rfl⟩; exact ⟨x, rfl⟩
          rw [hφ_rng]
          exact inPStar_of_isSubnormal hH1_pstar
            (isSubnormal_map_of_surjective (QuotientGroup.mk'_surjective _) hSub2))
    have : ((K_E ⊓ fixKer (.node cs)).subgroupOf K_E).Normal :=
      fixKer_subgroupOf_normal (hKE_le_E.trans hEaut)
    exact inPStar_quot_congr rfl hmain
  letI : ((E ⊓ fixKer (.node cs)).subgroupOf E).Normal := fixKer_subgroupOf_normal hEaut
  letI : ((K_E ⊓ fixKer (.node cs)).subgroupOf K_E).Normal :=
    fixKer_subgroupOf_normal (hKE_le_E.trans hEaut)
  let topE : E →* alternatingGroup (Fin cs.length) :=
    { toFun := fun e => ⟨topPermOfTree cs e.1, (hEtop _).1 ⟨e.1, e.2, rfl⟩⟩
      map_one' := Subtype.ext (topHom hV).map_one
      map_mul' := fun a b => Subtype.ext ((topHom hV).map_mul ⟨a.1, hEaut a.2⟩ ⟨b.1, hEaut b.2⟩) }
  have hfk_le_ker : (E ⊓ fixKer (.node cs)).subgroupOf E ≤ topE.ker := by
    intro e ⟨_, hfix⟩
    apply Subtype.ext
    change topPermOfTree cs e.1 = 1
    exact topPermOfTree_unique hV fun i => fixKer_le_autTree cs[i] fun x hx =>
      hfix x (by rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
                 exact List.mem_flatMap.2 ⟨cs[i], List.getElem_mem _, hx⟩)
  let ψ : (E ⧸ (E ⊓ fixKer (.node cs)).subgroupOf E) →* alternatingGroup (Fin cs.length) :=
    QuotientGroup.lift ((E ⊓ fixKer (.node cs)).subgroupOf E) topE hfk_le_ker
  have hψ_surj : Function.Surjective ψ := by
    intro σ
    obtain ⟨e, he, htop⟩ := (hEtop σ.1).2 σ.2
    exact ⟨QuotientGroup.mk ⟨e, he⟩, Subtype.ext htop⟩
  have hψ_rng_pstar : InPStar ψ.range := by
    have hrng : ψ.range = ⊤ := MonoidHom.range_eq_top.2 hψ_surj
    exact inPStar_of_mulEquiv (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hrng.symm))
      (inPStar_alternatingGroup hd5)
  let incl : K_E →* (E ⧸ (E ⊓ fixKer (.node cs)).subgroupOf E) :=
    (QuotientGroup.mk' ((E ⊓ fixKer (.node cs)).subgroupOf E)).comp (Subgroup.inclusion hKE_le_E)
  have hincl_ker : incl.ker = (K_E ⊓ fixKer (.node cs)).subgroupOf K_E := by
    ext k
    simp only [MonoidHom.mem_ker, incl, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_inclusion, Subgroup.mem_inf]
    exact ⟨fun ⟨_, hf⟩ => ⟨k.2, hf⟩, fun ⟨_, hf⟩ => ⟨hKE_le_E k.2, hf⟩⟩
  have hincl_rng : incl.range = ψ.ker := by
    ext q
    induction q using QuotientGroup.induction_on with | H e =>
    constructor
    · rintro ⟨k, hk⟩
      have hek : (k.1⁻¹ * e.1 : Perm (Fin n)) ∈ fixKer (.node cs) := (QuotientGroup.eq.1 hk).2
      have htop_k1e : topPermOfTree cs (k.1⁻¹ * e.1) = 1 :=
        topPermOfTree_unique hV fun i => fixKer_le_autTree cs[i] fun x hx =>
          hek x (by rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
                    exact List.mem_flatMap.2 ⟨cs[i], List.getElem_mem _, hx⟩)
      have hm := (topHom hV).map_mul ⟨k.1⁻¹, hEaut (E.inv_mem k.2.1)⟩ ⟨e.1, hEaut e.2⟩
      have hi := (topHom hV).map_inv ⟨k.1, hEaut k.2.1⟩
      change topPermOfTree cs (k.1⁻¹ * e.1) = topPermOfTree cs k.1⁻¹ * topPermOfTree cs e.1 at hm
      change topPermOfTree cs k.1⁻¹ = (topPermOfTree cs k.1)⁻¹ at hi
      rw [hm, hi, k.2.2, inv_one, one_mul] at htop_k1e
      exact Subtype.ext htop_k1e
    · intro hker
      have htop1 : topPermOfTree cs e.1 = 1 := congrArg Subtype.val hker
      exact ⟨⟨e.1, ⟨e.2, htop1⟩⟩, rfl⟩
  have hψ_ker_pstar : InPStar ψ.ker := by
    have heq := (QuotientGroup.quotientKerEquivRange incl).trans (MulEquiv.subgroupCongr hincl_rng)
    have hq_eq : (K_E ⧸ (K_E ⊓ fixKer (.node cs)).subgroupOf K_E) ≃* (K_E ⧸ incl.ker) :=
      QuotientGroup.quotientMulEquivOfEq hincl_ker.symm
    exact inPStar_of_mulEquiv (hq_eq.trans heq) hKE_pstar
  exact inPStar_of_hom_ker_range ψ hψ_ker_pstar hψ_rng_pstar

end CaseIIIHelpers

/-! ## 2. Step 5 of Case III: Vandermonde assembly (`G_top = A_d` vs. `S_d`) -/

section CaseIIIVdmAssemble

variable {O : GOracle}

/-- Step 5 of Case III: given a valid `GiantCoreRecSpec` on the even-top subgroup `E ≤ A`
(`[A : E] ≤ 2`), assemble the final `GiantCoreOut` for `A` via `vdmFromIdxs` when `[A : E] = 2`. -/
theorem caseIII_vdm_assemble_spec (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree)
    {M : ℕ} {cs : List (RootTree f.natDegree)} (hV : (RootTree.node cs).Valid)
    (hd5 : 5 ≤ cs.length) {b : ℕ} (hb_pos : 1 ≤ b)
    (hcs_len_b : ∀ j : Fin cs.length, cs[j].leaves.length = b)
    (hbd_eq_r : b * cs.length = (RootTree.node cs).leaves.length)
    {A E : Subgroup (Perm (Fin f.natDegree))}
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hA_trans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hE_iff : ∀ g, g ∈ E ↔ g ∈ A ∧ Equiv.Perm.sign (topPermOfTree cs g) = 1)
    (hE_le_A : E ≤ A) (hE_idx_le2 : E.relIndex A ≤ 2)
    {eCosets : List (Perm (Fin f.natDegree))}
    (hE_tr : IsLeftTransversal A E eCosets) (hE_head : eCosets.head? = some 1)
    (hpot_E_le_A : E.relIndex A * treePotential E (.node cs) ≤ treePotential A (.node cs))
    (hAd_M : A.relIndex (GalLab f ℓ) * cs.length ≤ M)
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    {mid : GiantCoreOut f.natDegree}
    (hmid_spec : GiantCoreRecSpec f ℓ E (.node cs) mid) :
    let n := f.natDegree
    let r := (RootTree.node cs).leaves.length
    let out : GiantCoreOut n :=
      if eCosets.length ≤ 1 then
        mid
      else
        let allCosets := composeTransversals eCosets mid.cosets
        let bp := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
        let vdm := vdmFromIdxs n bp.1 bp.2.1
        let zFinal := (mid.zSLP.elim (pure vdm) (fun zE => combineSLPsP f a M zE vdm allCosets.tail)).run O
        ⟨mid.uGens, allCosets, some zFinal, mid.tree⟩
    GiantCoreRecSpec f ℓ A (.node cs) out := by
  intro n r out
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have hr_le_n : r ≤ n := by have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  have hE_idx_pos : 1 ≤ E.relIndex A := relIndex_pos' E A
  dsimp only [out]
  split_ifs with hlen1
  · have hEA : E = A := by
      have h1 : E.relIndex A = 1 := by
        have := isLeftTransversal_length_eq_relIndex hE_le_A hE_tr; omega
      exact eq_of_le_of_relIndex_eq_one hE_le_A h1
    exact hEA ▸ hmid_spec
  · have hEneA : E ≠ A := fun h => hlen1 (by
      rw [isLeftTransversal_length_eq_relIndex hE_le_A hE_tr, h, Subgroup.relIndex_self])
    have hE_idx2 : E.relIndex A = 2 := by
      have := isLeftTransversal_length_eq_relIndex hE_le_A hE_tr; omega
    have hpot_diff : 1 + potLog E (.node cs) ≤ potLog A (.node cs) :=
      potLog_add_le_of_mul_le (by simpa [hE_idx2] using hpot_E_le_A)
    set U := genGroup mid.uGens
    have hU_le_E : U ≤ E := hmid_spec.u_le
    have hU_le_A : U ≤ A := hU_le_E.trans hE_le_A
    set allCosets := composeTransversals eCosets mid.cosets
    have hall_tr : IsLeftTransversal A U allCosets :=
      isLeftTransversal_compose hU_le_E hE_le_A hE_tr hmid_spec.cosets_trans
    have hall_head : allCosets.head? = some 1 :=
      composeTransversals_head? hE_head hmid_spec.cosets_head
    have hU_pot_A : U.relIndex A * treePotential U mid.tree ≤ treePotential A (.node cs) := by
      have hmul := Subgroup.relIndex_mul_relIndex U E A hU_le_E hE_le_A
      calc U.relIndex A * treePotential U mid.tree
          = E.relIndex A * (U.relIndex E * treePotential U mid.tree) := by rw [← hmul]; ring
        _ ≤ E.relIndex A * treePotential E (.node cs) := Nat.mul_le_mul_left _ hmid_spec.pot_conserve
        _ ≤ treePotential A (.node cs) := hpot_E_le_A
    have hbp := findBlockProdsP_spec hO hg hn hVnode hAG hAaut hA_trans hAd_M
    set bp := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
    set gs := bp.1; set idxs := bp.2.1; set t := bp.2.2
    set vdm := vdmFromIdxs n gs idxs
    have hvdm_bnds := vdmFromIdxs_bounds n gs idxs hbp.2.2.2.2.1 hbp.2.2.2.2.2.2.2.2.1
    have hvdm_vars : vdm.VarsIn (RootTree.node cs).leaves :=
      vdmFromIdxs_varsIn gs idxs _ hbp.2.2.2.2.2.1
    have hvdm_cb : vdm.ConstBitsLe (8 * n + 6) :=
      vdmFromIdxs_constBitsLe (by omega) gs idxs hbp.2.2.2.2.2.2.1
    let sVal : Fin cs.length → ℂ := fun j => (cs[j].leaves.map fun k => (t : ℂ) - (ℓ k : ℂ)).prod
    have hsVal_inj : Function.Injective sVal := fun i j hij => by
      by_contra hne; exact hbp.2.2.2.2.2.2.2.2.2.2.1 i j hne hij
    have hvdm_eval : ∀ g ∈ A,
        slpVal ℓ (vdm.relabel g) =
          ((Equiv.Perm.sign (topPermOfTree cs g) : ℤ) : ℂ) * (Matrix.vandermonde sVal).det := by
      intro g hgA
      change (vdm.relabel g).eval (fun k => (ℓ k : ℂ)) = _
      rw [SLP.eval_relabel, vdmFromIdxs_eval _ gs idxs hbp.2.2.2.2.2.2.2.2.1,
        orderedIndexPairs_vdm_eq_det idxs (fun idx =>
          (slpScan (fun ws g' => g'.eval ((fun k => (ℓ k : ℂ)) ∘ g) ws) gs []).getD idx 0)]
      have hidxlen : idxs.length = cs.length := hbp.2.2.2.2.2.2.2.1
      have hvec : (fun i : Fin idxs.length =>
          (slpScan (fun ws g' => g'.eval ((fun k => (ℓ k : ℂ)) ∘ g) ws) gs []).getD idxs[i] 0) =
          (sVal ∘ topPermOfTree cs g) ∘ finCongr hidxlen := by
        funext i
        let j : Fin cs.length := finCongr hidxlen i
        have hi_eq : idxs[i] = idxs.getD j.1 0 := (List.getD_eq_getElem idxs 0 (by omega)).symm
        rw [hi_eq, hbp.2.2.2.2.2.2.2.2.2.1 ((fun k => (ℓ k : ℂ)) ∘ g) j]
        have hsp := topPermOfTree_spec hVnode (hAaut hgA) j
        have hperm : (cs[j].leaves.map g).Perm cs[topPermOfTree cs g j].leaves :=
          (List.perm_ext_iff_of_nodup
            ((RootTree.leaves_nodup_of_valid (hch cs[j] (List.getElem_mem _))).map g.injective)
            (RootTree.leaves_nodup_of_valid (hch cs[topPermOfTree cs g j] (List.getElem_mem _)))).2 fun y => by
              simp only [List.mem_map]
              exact ⟨by rintro ⟨x, hx, rfl⟩; exact (treeMapsTo_leaves_iff hsp x).1 hx,
                     fun hy => ⟨g⁻¹ y, (treeMapsTo_leaves_iff hsp (g⁻¹ y)).2 (by simpa using hy), by simp⟩⟩
        have hmap : (cs[j].leaves.map fun k => (t : ℂ) - ((fun k => (ℓ k : ℂ)) ∘ g) k) =
            (cs[j].leaves.map g).map (fun k => (t : ℂ) - (ℓ k : ℂ)) := by rw [List.map_map]; rfl
        rw [hmap]; exact (hperm.map _).prod_eq
      rw [hvec]
      have hmat : Matrix.vandermonde ((sVal ∘ topPermOfTree cs g) ∘ finCongr hidxlen) =
          (Matrix.vandermonde (sVal ∘ topPermOfTree cs g)).reindex (finCongr hidxlen).symm (finCongr hidxlen).symm := by
        ext i j; simp [Matrix.vandermonde, Matrix.reindex_apply]
      rw [hmat, Matrix.det_reindex_self, vdm_det_comp_perm]
    have hvdm_one : slpVal ℓ vdm = (Matrix.vandermonde sVal).det := by
      have h := hvdm_eval 1 A.one_mem
      have h1 : topPermOfTree cs 1 = 1 := (topHom hVnode).map_one
      rw [slp_relabel_one, h1] at h
      simpa using h
    have hvdm_stab : ∀ g ∈ A, slpVal ℓ (vdm.relabel g) = slpVal ℓ vdm ↔ g ∈ E := fun g hgA => by
      rw [hvdm_eval g hgA, hvdm_one, hE_iff, and_iff_right hgA]
      have hne0 := vdm_det_ne_zero_of_injective hsVal_inj
      rcases Int.units_eq_one_or (Equiv.Perm.sign (topPermOfTree cs g)) with hs | hs
      · simp [hs]
      · simp only [hs, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
        constructor
        · intro heq
          have h2 : (2 : ℂ) * (Matrix.vandermonde sVal).det = 0 := by linear_combination -heq
          exact absurd ((mul_eq_zero.1 h2).resolve_left (by norm_num)) hne0
        · intro h; exact absurd h (by decide)
    have hdr : cs.length ≤ r := by
      have h1 : 1 * cs.length ≤ b * cs.length := Nat.mul_le_mul_right cs.length hb_pos
      omega
    have hvdm_gates : vdm.gates.length + 3 ≤ 10 * r ^ 2 * 1 := by
      rw [hvdm_bnds.2.1, hbp.2.2.2.1, hbp.2.2.2.2.2.2.2.1]
      have hd1 : cs.length * (cs.length - 1) ≤ cs.length * cs.length :=
        Nat.mul_le_mul_left cs.length (Nat.sub_le cs.length 1)
      nlinarith only [hd5, hdr, hd1]
    have hvdm_deg : vdm.deg ≤ 2 * r ^ 2 + 4 * r * 1 := by
      have hdeg_gs : List.foldr max 0 (slpScan (fun es g => g.deg es) gs []) ≤ 1 + 2 * b :=
        hbp.2.2.2.2.2.2.2.2.2.2.2 (1 + 2 * b) fun c hc => by
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc
          rw [show cs[j] = cs[(⟨j, hj⟩ : Fin cs.length)] from rfl, hcs_len_b ⟨j, hj⟩]
      have h1 : vdm.deg ≤ max (List.foldr max 0 (slpScan (fun es g => g.deg es) gs [])) 1 +
          (orderedIndexPairs idxs).length *
            (max (List.foldr max 0 (slpScan (fun es g => g.deg es) gs [])) 1 + 1) :=
        hvdm_bnds.2.2.1
      have hmax : max (List.foldr max 0 (slpScan (fun es g => g.deg es) gs [])) 1 ≤ 1 + 2 * b := by omega
      have h2 : vdm.deg ≤ (1 + 2 * b) + (orderedIndexPairs idxs).length * ((1 + 2 * b) + 1) :=
        h1.trans (Nat.add_le_add hmax (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmax 1)))
      have hp2 : 2 * (orderedIndexPairs idxs).length = cs.length * (cs.length - 1) := by
        rw [length_orderedIndexPairs, hbp.2.2.2.2.2.2.2.1]
      have h3 : (1 + 2 * b) + (orderedIndexPairs idxs).length * ((1 + 2 * b) + 1) ≤ 2 * r ^ 2 := by
        have h3' := vdm_deg_bound_of_uniform hb_pos hd2 hp2
        rwa [hbd_eq_r] at h3'
      exact h2.trans (h3.trans (Nat.le_add_right _ _))
    have hUneA : U ≠ A := fun h => hEneA (le_antisymm hE_le_A (h ▸ hU_le_E))
    have hfixKer_A : A ⊓ fixKer (.node cs) ≤ U := fun g ⟨hgA, hgfix⟩ => by
      have hgE : g ∈ E := (hE_iff g).2 ⟨hgA, by
        have htop1 : topPermOfTree cs g = 1 := topPermOfTree_unique hVnode fun i =>
          fixKer_le_autTree cs[i] fun x hx => hgfix x (by
            rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
            exact List.mem_flatMap.2 ⟨cs[i], List.getElem_mem _, hx⟩)
        rw [htop1, map_one]⟩
      exact hmid_spec.fixKer_le_u ⟨hgE, hgfix⟩
    refine ⟨hU_le_A, hfixKer_A, hmid_spec.uGens_len, hmid_spec.tree_valid, hmid_spec.tree_leaves_iff,
      hmid_spec.inAutTree, hmid_spec.inPStar_quot, hall_tr, hall_head, hU_pot_A,
      Iff.intro (fun h => False.elim (Option.some_ne_none _ h)) (fun h => False.elim (hUneA h)), ?_⟩
    intro z hz; injection hz with hz; subst hz
    have hD_split : (potLog E (.node cs) - potLog U mid.tree) + 1 ≤
        potLog A (.node cs) - potLog U mid.tree := by
      have h1 : potLog U mid.tree ≤ potLog E (.node cs) :=
        potLog_le_iff.2 ((Nat.le_mul_of_pos_left _ (relIndex_pos' U E)).trans hmid_spec.pot_conserve)
      omega
    cases hzE : mid.zSLP with
    | none =>
      have hUE : U = E := hmid_spec.zSLP_none_iff.1 hzE
      simp only [Option.elim, Prog.run_pure']
      have hD1 : 1 ≤ potLog A (.node cs) - potLog U mid.tree := by omega
      refine ⟨hvdm_bnds.1, hvdm_vars, hvdm_cb,
        hvdm_gates.trans (Nat.mul_le_mul_left _ hD1),
        hvdm_deg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hD1) _),
        fun g hg => by change slpVal ℓ (vdm.relabel g) = slpVal ℓ vdm ↔ g ∈ U; rw [hUE]; exact hvdm_stab g hg⟩
    | some zE =>
      simp only [Option.elim]
      obtain ⟨hWE, hVE, hCBE, hGE, hDegE, hStabE⟩ := hmid_spec.zSLP_some zE hzE
      have hGE' : zE.gates.length + 3 ≤ 10 * r ^ 2 * (potLog E (.node cs) - potLog U mid.tree) := hGE
      have hDegE' : zE.deg ≤ 2 * r ^ 2 + 4 * r * (potLog E (.node cs) - potLog U mid.tree) := hDegE
      have hUneE : U ≠ E := fun h => by have := hmid_spec.zSLP_none_iff.2 h; rw [hzE] at this; cases this
      have hDE_pos : 1 ≤ potLog E (.node cs) - potLog U mid.tree := by
        have := potLog_sub_pos_of_ne hU_le_E hUneE hmid_spec.pot_conserve; omega
      have hU_idx_M : U.relIndex (GalLab f ℓ) ≤ M := by
        have h1 : U.relIndex A ≤ treePotential A (.node cs) :=
          (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U hmid_spec.tree_valid).1).trans hU_pot_A
        have hmul := Subgroup.relIndex_mul_relIndex U A (GalLab f ℓ) hU_le_A hAG
        calc U.relIndex (GalLab f ℓ) = A.relIndex (GalLab f ℓ) * U.relIndex A := by rw [← hmul, mul_comm]
          _ ≤ A.relIndex (GalLab f ℓ) * treePotential A (.node cs) := Nat.mul_le_mul_left _ h1
          _ ≤ M := hM
      have hall_len : allCosets.length ≤ 8 ^ n := by
        rw [isLeftTransversal_length_eq_relIndex hU_le_A hall_tr]
        have h1 : U.relIndex A ≤ treePotential A (.node cs) :=
          (Nat.le_mul_of_pos_right _ (treePotential_pos_and_le U hmid_spec.tree_valid).1).trans hU_pot_A
        exact h1.trans ((treePotential_pos_and_le A hVnode).2.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have hComb := combineSLPsP_spec hO hg hn hAG hU_le_A hU_idx_M hall_tr hall_head hall_len
        hWE hvdm_bnds.1 hVE hvdm_vars hCBE hvdm_cb
        (fun u hu => ⟨(hStabE u (hU_le_E hu)).2 hu, (hvdm_stab u (hU_le_A hu)).2 (hU_le_E hu)⟩)
        (fun g hg hgU => by
          by_cases hgE : g ∈ E
          · exact Or.inl fun heq => hgU ((hStabE g hgE).1 heq)
          · exact Or.inr fun heq => hgE ((hvdm_stab g hg).1 heq))
      refine ⟨hComb.1, hComb.2.1, hComb.2.2.1, ?_, ?_, hComb.2.2.2.2.2⟩
      · change (combineSLPsP f a M zE vdm allCosets.tail |>.run O).gates.length + 3 ≤
          10 * r ^ 2 * (potLog A (.node cs) - potLog U mid.tree)
        rw [hComb.2.2.2.1]; exact gates_combine_bound hGE' hvdm_gates hD_split
      · change (combineSLPsP f a M zE vdm allCosets.tail |>.run O).deg ≤
          2 * r ^ 2 + 4 * r * (potLog A (.node cs) - potLog U mid.tree)
        exact hComb.2.2.2.2.1.trans (deg_combine_bound (by omega) hDE_pos le_rfl hD_split hDegE' hvdm_deg)

end CaseIIIVdmAssemble

end GaloisGroups.E2E.Primitive

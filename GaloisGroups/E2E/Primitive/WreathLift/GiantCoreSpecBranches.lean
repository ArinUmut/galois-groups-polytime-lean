import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreHelpers

/-!
# Branch Correctness Proofs for `GiantCoreTree` (`O2_GiantCoreTree.md` Theorem 2.4): Core & Case I

This module defines the inductive specification `GiantCoreRecSpec` for `giantCoreRecP` and proves
correctness of the reusable sub-procedures and Case I:
1. `GiantCoreRecSpec` and lifting across leaf-preserving potential-decreasing refinements.
2. `findBlockProdsP_spec` and symmetric `combineSLPsP_spec`.
3. `inPStar_of_caseI_chain` and `runCaseIChildrenP_spec` (Case I sequential fold + reverse
   filtration `InPStar` proof).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Inductive specification `GiantCoreRecSpec` and basic helpers -/

section RecSpecCore

theorem relIndex_pos' {n : ℕ} (U A : Subgroup (Perm (Fin n))) : 0 < U.relIndex A := by
  rw [Subgroup.relIndex, Subgroup.index]
  exact Nat.card_pos

theorem eq_of_le_of_relIndex_eq_one {n : ℕ} {U A : Subgroup (Perm (Fin n))}
    (hUA : U ≤ A) (h1 : U.relIndex A = 1) : U = A := by
  have hsub : U.subgroupOf A = ⊤ := (Subgroup.index_eq_one (H := U.subgroupOf A)).1 h1
  apply le_antisymm hUA
  intro g hg
  have : (⟨g, hg⟩ : A) ∈ U.subgroupOf A := hsub.symm ▸ Subgroup.mem_top _
  exact this

theorem length_filter_add_length_filter_not {α : Type*} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => simp
  | cons x tl ih => cases hx : p x <;> simp [hx] <;> omega

theorem isBlockSystemOf_genGroup' {n : ℕ} {B : List (List (Fin n))} {gens : List (Perm (Fin n))}
    (hB : IsBlockSystemOf B gens) :
    ∀ g ∈ genGroup gens, ∀ i : Fin B.length, ∃ j : Fin B.length, ∀ x ∈ B[i], g x ∈ B[j] := by
  intro g hg
  unfold genGroup at hg
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact hB.2.2 x hx
  | one => intro i; exact ⟨i, fun x hx => hx⟩
  | mul a b _ _ iha ihb =>
    intro i
    obtain ⟨j, hj⟩ := ihb i
    obtain ⟨k, hk⟩ := iha j
    exact ⟨k, fun x hx => hk (b x) (hj x hx)⟩
  | inv a _ iha =>
    have hpow : ∀ (m : ℕ) (i : Fin B.length), ∃ j : Fin B.length, ∀ x ∈ B[i], (a ^ m) x ∈ B[j] := by
      intro m; induction m with
      | zero => intro i; exact ⟨i, fun x hx => hx⟩
      | succ m ihm =>
        intro i
        obtain ⟨j, hj⟩ := iha i
        obtain ⟨k, hk⟩ := ihm j
        exact ⟨k, fun x hx => by rw [pow_succ, Perm.mul_apply]; exact hk (a x) (hj x hx)⟩
    have hord : 0 < orderOf a := orderOf_pos a
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
      rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel hord, pow_orderOf_eq_one]
    rw [hinv]
    exact hpow (orderOf a - 1)

theorem inPStar_quot_congr {n : ℕ} {U K₁ K₂ : Subgroup (Perm (Fin n))}
    (h : K₁ = K₂) [h1 : (K₁.subgroupOf U).Normal] [h2 : (K₂.subgroupOf U).Normal]
    (hp : InPStar (U ⧸ K₁.subgroupOf U)) : InPStar (U ⧸ K₂.subgroupOf U) := by
  subst h
  convert hp

theorem fixKer_eq_of_leaves_iff {n : ℕ} {T₁ T₂ : RootTree n}
    (h : ∀ x, x ∈ T₁.leaves ↔ x ∈ T₂.leaves) : fixKer T₁ = fixKer T₂ := by
  ext g; exact forall_congr' fun x => imp_congr_left (h x)

theorem leaves_length_eq_of_valid_iff {n : ℕ} {T₁ T₂ : RootTree n}
    (h1 : T₁.Valid) (h2 : T₂.Valid) (h : ∀ x, x ∈ T₁.leaves ↔ x ∈ T₂.leaves) :
    T₁.leaves.length = T₂.leaves.length := by
  have hperm : T₁.leaves.Perm T₂.leaves :=
    (List.perm_ext_iff_of_nodup (RootTree.leaves_nodup_of_valid h1)
      (RootTree.leaves_nodup_of_valid h2)).2 h
  exact hperm.length_eq

theorem fixKer_subgroupOf_normal {n : ℕ} {U : Subgroup (Perm (Fin n))} {T : RootTree n}
    (hU : InAutTree U T) : ((U ⊓ fixKer T).subgroupOf U).Normal :=
  ⟨fun x hx g => ⟨U.mul_mem (U.mul_mem g.2 hx.1) (U.inv_mem g.2),
    fixKer_normal_in_autTree T g.1 (hU g.2) x.1 hx.2⟩⟩

/-- Full inductive specification for `out = (giantCoreRecP fuel f a M aGens T).run O` at ambient
subgroup `A = genGroup aGens ≤ GalLab f ℓ` and valid tree `T` with `InAutTree A T`. -/
structure GiantCoreRecSpec (f : ℤ[X]) (ℓ : Labelling f)
    (A : Subgroup (Perm (Fin f.natDegree))) (T : RootTree f.natDegree)
    (out : GiantCoreOut f.natDegree) : Prop where
  u_le : genGroup out.uGens ≤ A
  fixKer_le_u : A ⊓ fixKer T ≤ genGroup out.uGens
  uGens_len : out.uGens.length ≤ f.natDegree * f.natDegree
  tree_valid : out.tree.Valid
  tree_leaves_iff : ∀ x, x ∈ out.tree.leaves ↔ x ∈ T.leaves
  inAutTree : InAutTree (genGroup out.uGens) out.tree
  inPStar_quot :
    let U := genGroup out.uGens
    haveI : ((U ⊓ fixKer T).subgroupOf U).Normal := by
      rw [← fixKer_eq_of_leaves_iff tree_leaves_iff]
      exact fixKer_subgroupOf_normal inAutTree
    InPStar (U ⧸ (U ⊓ fixKer T).subgroupOf U)
  cosets_trans : IsLeftTransversal A (genGroup out.uGens) out.cosets
  cosets_head : out.cosets.head? = some 1
  pot_conserve : (genGroup out.uGens).relIndex A * treePotential (genGroup out.uGens) out.tree ≤
    treePotential A T
  zSLP_none_iff : out.zSLP = none ↔ genGroup out.uGens = A
  zSLP_some : ∀ z, out.zSLP = some z →
    let D := potLog A T - potLog (genGroup out.uGens) out.tree
    let r := T.leaves.length
    z.WellFormed ∧
    z.VarsIn T.leaves ∧
    z.ConstBitsLe (8 * f.natDegree + 6) ∧
    z.gates.length + 3 ≤ 10 * r ^ 2 * D ∧
    z.deg ≤ 2 * r ^ 2 + 4 * r * D ∧
    ∀ g ∈ A, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ genGroup out.uGens

/-- Lifting `GiantCoreRecSpec` across a leaf-preserving tree refinement `T_ref` whose potential is
at most that of `T`. -/
theorem GiantCoreRecSpec.of_refinement {f : ℤ[X]} {ℓ : Labelling f}
    {A : Subgroup (Perm (Fin f.natDegree))} {T T_ref : RootTree f.natDegree}
    {out : GiantCoreOut f.natDegree}
    (hV : T.Valid) (hVref : T_ref.Valid)
    (hleaves : ∀ x, x ∈ T_ref.leaves ↔ x ∈ T.leaves)
    (hpot : treePotential A T_ref ≤ treePotential A T)
    (hspec : GiantCoreRecSpec f ℓ A T_ref out) :
    GiantCoreRecSpec f ℓ A T out := by
  have hfk : fixKer T_ref = fixKer T := fixKer_eq_of_leaves_iff hleaves
  have hr : T_ref.leaves.length = T.leaves.length := leaves_length_eq_of_valid_iff hVref hV hleaves
  have hlog : potLog A T_ref ≤ potLog A T := potLog_le_iff.2 hpot
  refine ⟨hspec.u_le, hfk ▸ hspec.fixKer_le_u, hspec.uGens_len, hspec.tree_valid,
    fun x => (hspec.tree_leaves_iff x).trans (hleaves x), hspec.inAutTree, ?_,
    hspec.cosets_trans, hspec.cosets_head, hspec.pot_conserve.trans hpot,
    hspec.zSLP_none_iff, ?_⟩
  · dsimp only
    have : ((genGroup out.uGens ⊓ fixKer T_ref).subgroupOf (genGroup out.uGens)).Normal := by
      rw [← fixKer_eq_of_leaves_iff hspec.tree_leaves_iff]
      exact fixKer_subgroupOf_normal hspec.inAutTree
    have : ((genGroup out.uGens ⊓ fixKer T).subgroupOf (genGroup out.uGens)).Normal := by
      rw [← hfk]; exact inferInstance
    exact inPStar_quot_congr (congrArg (genGroup out.uGens ⊓ ·) hfk) hspec.inPStar_quot
  · intro z hz
    obtain ⟨hW, hVars, hCB, hG, hDeg, hStab⟩ := hspec.zSLP_some z hz
    have hDle : potLog A T_ref - potLog (genGroup out.uGens) out.tree ≤
        potLog A T - potLog (genGroup out.uGens) out.tree := by omega
    refine ⟨hW, SLP.varsIn_mono (fun x hx => (hleaves x).1 hx) hVars, hCB, ?_, ?_, hStab⟩
    · rw [← hr]; exact hG.trans (Nat.mul_le_mul_left _ hDle)
    · rw [← hr]; exact hDeg.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDle) _)

/-- If `U < A` and `U.relIndex A * treePotential U T' ≤ treePotential A T`, then
`1 ≤ potLog A T - potLog U T'`. -/
theorem potLog_sub_pos_of_ne {n : ℕ} {A U : Subgroup (Perm (Fin n))} {T T' : RootTree n}
    (hUA : U ≤ A) (hne : U ≠ A)
    (hpot : U.relIndex A * treePotential U T' ≤ treePotential A T) :
    1 + potLog U T' ≤ potLog A T := by
  have h2 : 2 ≤ U.relIndex A := by
    by_contra hlt; push Not at hlt
    have hpos : 0 < U.relIndex A := relIndex_pos' U A
    exact hne (eq_of_le_of_relIndex_eq_one hUA (by omega))
  have hmul : 2 ^ 1 * treePotential U T' ≤ treePotential A T :=
    (Nat.mul_le_mul_right _ (by simpa using h2)).trans hpot
  exact potLog_add_le_of_mul_le hmul

/-- Base case specification when `A ≤ fixKer T` (covers `.leaf x` and `fixesLeaves = true`). -/
theorem giantCoreRecSpec_base {f : ℤ[X]} {ℓ : Labelling f}
    {A : Subgroup (Perm (Fin f.natDegree))} {T : RootTree f.natDegree}
    {reds : List (Perm (Fin f.natDegree))}
    (hreds : genGroup reds = A) (hlen : reds.length ≤ f.natDegree * f.natDegree)
    (hV : T.Valid) (hAaut : InAutTree A T) (hfix : A ≤ fixKer T) :
    GiantCoreRecSpec f ℓ A T ⟨reds, [1], none, T⟩ := by
  refine ⟨hreds.le, by rw [hreds]; exact inf_le_left, hlen, hV, fun _ => Iff.rfl,
    hreds.symm ▸ hAaut, ?_, ?_, rfl, ?_, by simp [hreds], fun _ h => by cases h⟩
  · dsimp only
    have : ((genGroup reds ⊓ fixKer T).subgroupOf (genGroup reds)).Normal :=
      fixKer_subgroupOf_normal (hreds.symm ▸ hAaut)
    have : Subsingleton (genGroup reds ⧸ (genGroup reds ⊓ fixKer T).subgroupOf (genGroup reds)) := by
      refine ⟨fun a b => ?_⟩
      induction a using QuotientGroup.induction_on with | H x =>
      induction b using QuotientGroup.induction_on with | H y =>
      apply QuotientGroup.eq.2
      refine ⟨(genGroup reds).mul_mem ((genGroup reds).inv_mem x.2) y.2, ?_⟩
      exact hfix (hreds ▸ (genGroup reds).mul_mem ((genGroup reds).inv_mem x.2) y.2)
    exact inPStar_subsingleton
  · rw [hreds]; exact isLeftTransversal_self A
  · rw [hreds, Subgroup.relIndex_self, one_mul]

/-- Any valid `RootTree` with `leaves.length ≤ 1` is a leaf, hence `A ≤ autTree T` fixes its leaf. -/
theorem le_fixKer_of_leaves_length_le_one {n : ℕ} {A : Subgroup (Perm (Fin n))} {T : RootTree n}
    (hV : T.Valid) (hA : InAutTree A T) (hl : T.leaves.length ≤ 1) : A ≤ fixKer T := by
  cases hV with
  | leaf x =>
    intro g hg y hy
    simp only [RootTree.leaves, List.mem_singleton] at hy
    subst hy
    cases hA hg with
    | leaf h => exact h
  | @node cs h2 hch _ =>
    have hge2 : 2 ≤ (RootTree.node cs).leaves.length := by
      have aux : ∀ l : List (RootTree n), (∀ c ∈ l, 1 ≤ c.leaves.length) →
          l.length ≤ (RootTree.leavesList l).length := by
        intro l; induction l with
        | nil => intro _; simp [RootTree.leavesList]
        | cons c tl ih =>
          intro h; have h1 := h c (by simp); have h2' := ih fun x hx => h x (by simp [hx])
          simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
      have h1 := aux cs fun c hc => RootTree.leaves_length_pos_of_valid (hch c hc)
      simpa [RootTree.leaves] using h2.trans h1
    omega

/-- Helper: `topGens = reds.map (topPermOfTree cs)` generates the image of `A = genGroup reds`
under `topPermOfTree cs`. -/
theorem genGroup_topGens_eq {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin n))} {reds : List (Perm (Fin n))}
    (hreds : genGroup reds = A) (hAaut : InAutTree A (.node cs)) :
    ∀ σ : Perm (Fin cs.length),
      σ ∈ genGroup (reds.map (topPermOfTree cs)) ↔ ∃ g ∈ A, topPermOfTree cs g = σ := by
  intro σ
  constructor
  · intro hσ
    unfold genGroup at hσ
    induction hσ using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact ⟨r, hreds ▸ mem_genGroup_of_mem hr, rfl⟩
    | one => exact ⟨1, A.one_mem, (topHom hV).map_one⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨gx, hgx, rfl⟩ := ihx
      obtain ⟨gy, hgy, rfl⟩ := ihy
      exact ⟨gx * gy, A.mul_mem hgx hgy,
        (topHom hV).map_mul ⟨gx, hAaut hgx⟩ ⟨gy, hAaut hgy⟩⟩
    | inv x _ ihx =>
      obtain ⟨gx, hgx, rfl⟩ := ihx
      exact ⟨gx⁻¹, A.inv_mem hgx, (topHom hV).map_inv ⟨gx, hAaut hgx⟩⟩
  · rintro ⟨g, hg, rfl⟩
    rw [← hreds] at hg
    unfold genGroup at hg
    induction hg using Subgroup.closure_induction with
    | mem r hr => exact mem_genGroup_of_mem (List.mem_map.2 ⟨r, hr, rfl⟩)
    | one =>
      have h1 : topPermOfTree cs 1 = 1 := (topHom hV).map_one
      rw [h1]; exact (genGroup _).one_mem
    | mul g₁ g₂ h1 h2 ih1 ih2 =>
      have h1A : g₁ ∈ A := hreds ▸ h1
      have h2A : g₂ ∈ A := hreds ▸ h2
      have hm : topPermOfTree cs (g₁ * g₂) = topPermOfTree cs g₁ * topPermOfTree cs g₂ :=
        (topHom hV).map_mul ⟨g₁, hAaut h1A⟩ ⟨g₂, hAaut h2A⟩
      rw [hm]; exact (genGroup _).mul_mem ih1 ih2
    | inv g₁ h1 ih1 =>
      have h1A : g₁ ∈ A := hreds ▸ h1
      have hi : topPermOfTree cs g₁⁻¹ = (topPermOfTree cs g₁)⁻¹ :=
        (topHom hV).map_inv ⟨g₁, hAaut h1A⟩
      rw [hi]; exact (genGroup _).inv_mem ih1

end RecSpecCore

/-! ## 2. Specifications of `findBlockProdsP` and `combineSLPsP` -/

section SubprocedureSpecs

variable {O : GOracle}

/-- **Exact specification of `findBlockProdsP`** on a valid node `.node cs` with `A ≤ GalLab f ℓ`
acting transitively on `cs` and `A.relIndex (GalLab f ℓ) * cs.length ≤ M`. -/
theorem findBlockProdsP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree) {M : ℕ}
    {cs : List (RootTree f.natDegree)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin f.natDegree))} (hAG : A ≤ GalLab f ℓ)
    (hAaut : InAutTree A (.node cs))
    (htrans : ∀ i j : Fin cs.length, ∃ g ∈ A, topPermOfTree cs g i = j)
    (hM : A.relIndex (GalLab f ℓ) * cs.length ≤ M) :
    let r := (RootTree.node cs).leaves.length
    let res := (findBlockProdsP f a M (cs.map RootTree.leaves) r).run O
    let gs := res.1
    let idxs := res.2.1
    let t := res.2.2
    0 ≤ t ∧ t ≤ ((r ^ 3 : ℕ) : ℤ) ∧
    bitLen t ≤ 8 * f.natDegree + 6 ∧
    gs.length = 2 * cs.length + 3 * r ∧
    (∀ (m : ℕ) (hm : m < gs.length), gs[m].refsLt m) ∧
    (∀ g ∈ gs, g.varsIn (RootTree.node cs).leaves) ∧
    (∀ g ∈ gs, g.constBitsLe (8 * f.natDegree + 6)) ∧
    idxs.length = cs.length ∧
    (∀ idx ∈ idxs, idx < gs.length) ∧
    (∀ {R : Type*} [CommRing R] (x : Fin f.natDegree → R) (j : Fin cs.length),
      (slpScan (fun ws g => g.eval x ws) gs []).getD (idxs.getD j.1 0) 0 =
        (cs[j].leaves.map fun k => (t : R) - x k).prod) ∧
    (∀ (i j : Fin cs.length), i ≠ j →
      (cs[i].leaves.map fun k => (t : ℂ) - (ℓ k : ℂ)).prod ≠
        (cs[j].leaves.map fun k => (t : ℂ) - (ℓ k : ℂ)).prod) ∧
    (∀ B : ℕ, (∀ c ∈ cs, 1 + 2 * c.leaves.length ≤ B) →
      (slpScan (fun es g => g.deg es) gs []).foldr max 0 ≤ B) := by
  intro r res gs idxs t
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have hr_sum : ((cs.map RootTree.leaves).map List.length).sum = r := by
    have aux : ∀ l : List (RootTree f.natDegree),
        ((l.map RootTree.leaves).map List.length).sum = (RootTree.leavesList l).length := by
      intro l; induction l with
      | nil => simp [RootTree.leavesList]
      | cons c tl ih =>
        simp only [List.map_cons, List.sum_cons, RootTree.leavesList, List.length_append, ih]
    exact aux cs
  have hr_le_n : r ≤ f.natDegree := by
    have := hnd.length_le_card
    simpa [Fintype.card_fin] using this
  have hne_L : ∀ L ∈ cs.map RootTree.leaves, L ≠ [] := by
    intro L hL; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hL
    exact RootTree.leaves_ne_nil_of_valid (hch c hc)
  have hdisj_L : ∀ (i j : Fin (cs.map RootTree.leaves).length), i ≠ j →
      ∀ x, x ∈ (cs.map RootTree.leaves)[i] → x ∉ (cs.map RootTree.leaves)[j] := by
    intro i j hij x hi hj
    let i' : Fin cs.length := ⟨i.1, by simpa using i.isLt⟩
    let j' : Fin cs.length := ⟨j.1, by simpa using j.isLt⟩
    have hi' : x ∈ cs[i'].leaves := by simpa [i'] using hi
    have hj' : x ∈ cs[j'].leaves := by simpa [j'] using hj
    exact RootTree.leaves_disjoint_of_valid hnd
      (fun h => hij (Fin.ext (congrArg (Fin.val : Fin cs.length → ℕ) h))) hi' hj'
  have hinj_ℓ : Function.Injective (fun k : Fin f.natDegree => (ℓ k : ℂ)) := fun i j hij =>
    ℓ.injective (Subtype.ext hij)
  obtain ⟨t₀, ht₀_le, ht₀_dist⟩ := exists_blockProd_distinct (cs.map RootTree.leaves)
    (fun k => (ℓ k : ℂ)) hinj_ℓ hne_L hdisj_L
  rw [hr_sum] at ht₀_le
  have hsep_iff : ∀ z : ℤ,
      (sepDistinctSLPsP f a M ((cs.map RootTree.leaves).map (blockProdAtSLP f.natDegree z))).run O = true ↔
      ∀ (i j : Fin cs.length), i ≠ j →
        (cs[i].leaves.map fun k => (z : ℂ) - (ℓ k : ℂ)).prod ≠
          (cs[j].leaves.map fun k => (z : ℂ) - (ℓ k : ℂ)).prod := by
    intro z
    have hmap_eq : (cs.map RootTree.leaves).map (blockProdAtSLP f.natDegree z) =
        cs.map fun c => blockProdAtSLP f.natDegree z c.leaves := by rw [List.map_map]; rfl
    rw [hmap_eq]
    have horb := galOrbit_finset_of_blockProds hVnode hAG hAaut htrans hM z
    rw [sepDistinctSLPsP_spec hO hg horb]
    constructor
    · intro h i j hij
      have h1 := h ⟨i.1, by simp⟩ ⟨j.1, by simp⟩
        (fun hEq => hij (Fin.ext (Fin.mk.inj hEq)))
      simpa [slpVal, (blockProdAtSLP_spec f.natDegree z _).2.1] using h1
    · intro h i j hij
      have h1 := h ⟨i.1, by simpa using i.isLt⟩ ⟨j.1, by simpa using j.isLt⟩
        (fun hEq => hij (Fin.ext (Fin.mk.inj hEq)))
      simpa [slpVal, (blockProdAtSLP_spec f.natDegree z _).2.1] using h1
  have hex : ∃ k : ℕ, k ≤ r ^ 3 ∧
      (sepDistinctSLPsP f a M ((cs.map RootTree.leaves).map (blockProdAtSLP f.natDegree ((0 + k : ℕ) : ℤ)))).run O = true := by
    refine ⟨t₀, ht₀_le, ?_⟩
    simpa only [Nat.zero_add] using (hsep_iff (t₀ : ℤ)).2 fun i j hij => by
      have h1 := ht₀_dist ⟨i.1, by simp⟩ ⟨j.1, by simp⟩
        (fun hEq => hij (Fin.ext (Fin.mk.inj hEq)))
      simpa using h1
  have hfind := findSepIntP_spec O 0 (r ^ 3)
    (fun z => sepDistinctSLPsP f a M ((cs.map RootTree.leaves).map (blockProdAtSLP f.natDegree z))) hex
  have ht_eq : t = (findSepIntP 0 (r ^ 3)
      (fun z => sepDistinctSLPsP f a M ((cs.map RootTree.leaves).map (blockProdAtSLP f.natDegree z)))).run O := by
    simp [t, res, findBlockProdsP]
  have hgs_eq : gs = (emitBlockProds f.natDegree t (cs.map RootTree.leaves)).1 := by
    simp [gs, t, res, findBlockProdsP]
  have hidxs_eq : idxs = (emitBlockProds f.natDegree t (cs.map RootTree.leaves)).2 := by
    simp [idxs, t, res, findBlockProdsP]
  have ht0 : 0 ≤ t := by rw [ht_eq]; exact hfind.1
  have htr3 : t ≤ ((r ^ 3 : ℕ) : ℤ) := by rw [ht_eq]; simpa using hfind.2.1
  have ht_n3 : t ≤ ((f.natDegree ^ 3 : ℕ) : ℤ) :=
    htr3.trans (Int.ofNat_le.2 (Nat.pow_le_pow_left hr_le_n 3))
  have ht_bits : bitLen t ≤ 8 * f.natDegree + 6 :=
    (giantCore_const_bitLen_le hn).1 t ht0 ht_n3
  have ht_ok : ∀ (i j : Fin cs.length), i ≠ j →
      (cs[i].leaves.map fun k => (t : ℂ) - (ℓ k : ℂ)).prod ≠
        (cs[j].leaves.map fun k => (t : ℂ) - (ℓ k : ℂ)).prod :=
    (hsep_iff t).1 (ht_eq ▸ hfind.2.2)
  have hemit := emitBlockProdsAux_spec f.natDegree t (cs.map RootTree.leaves) [] []
    (fun _ hm => by simp at hm) (fun _ h => by simp at h)
  rw [hr_sum] at hemit
  refine ⟨ht0, htr3, ht_bits, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ht_ok, ?_⟩
  · rw [hgs_eq]; simpa [emitBlockProds] using hemit.1
  · rw [hgs_eq]; exact hemit.2.2.1
  · rw [hgs_eq]
    refine emitBlockProdsAux_varsIn t (RootTree.node cs).leaves (cs.map RootTree.leaves) [] []
      (fun _ h => by simp at h) ?_
    intro L hL x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hL
    rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
    exact List.mem_flatMap.2 ⟨c, hc, hx⟩
  · rw [hgs_eq]
    exact emitBlockProdsAux_constBitsLe ht_bits (by omega) (cs.map RootTree.leaves) [] []
      (fun _ h => by simp at h)
  · rw [hidxs_eq]; simpa [emitBlockProds] using hemit.2.2.2.1
  · rw [hidxs_eq, hgs_eq]; exact hemit.2.2.2.2.1
  · intro R _ x j
    rw [hgs_eq, hidxs_eq]
    have hj : j.1 < (cs.map RootTree.leaves).length := by simp
    have hev := hemit.2.2.2.2.2.2 x j.1 hj
    simpa [emitBlockProds] using hev
  · intro B hB
    rw [hgs_eq]
    refine emitBlockProdsAux_degs_le f.natDegree t (cs.map RootTree.leaves) [] [] B (by simp) ?_
    intro L hL; obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hL; exact hB c hc

/-- **Symmetric exact specification of `combineSLPsP`**: works regardless of which of `z₁, z₂`
stabilizes the outer vs. inner subgroup, as long as `U` fixes both and every `g ∈ A \ U` moves at
least one of `z₁, z₂`. -/
theorem combineSLPsP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree) {M : ℕ}
    {A U : Subgroup (Perm (Fin f.natDegree))}
    (hAG : A ≤ GalLab f ℓ) (hUA : U ≤ A)
    (hUidx : U.relIndex (GalLab f ℓ) ≤ M)
    {ts : List (Perm (Fin f.natDegree))}
    (htr : IsLeftTransversal A U ts) (hh : ts.head? = some 1)
    (htslen : ts.length ≤ 8 ^ f.natDegree)
    {S : List (Fin f.natDegree)} {z₁ z₂ : SLP f.natDegree}
    (hW₁ : z₁.WellFormed) (hW₂ : z₂.WellFormed)
    (hV₁ : z₁.VarsIn S) (hV₂ : z₂.VarsIn S)
    (hC₁ : z₁.ConstBitsLe (8 * f.natDegree + 6)) (hC₂ : z₂.ConstBitsLe (8 * f.natDegree + 6))
    (hFixU : ∀ u ∈ U, slpVal ℓ (z₁.relabel u) = slpVal ℓ z₁ ∧ slpVal ℓ (z₂.relabel u) = slpVal ℓ z₂)
    (hMove : ∀ g ∈ A, g ∉ U →
      slpVal ℓ (z₁.relabel g) ≠ slpVal ℓ z₁ ∨ slpVal ℓ (z₂.relabel g) ≠ slpVal ℓ z₂) :
    let zC := (combineSLPsP f a M z₁ z₂ ts.tail).run O
    zC.WellFormed ∧
    zC.VarsIn S ∧
    zC.ConstBitsLe (8 * f.natDegree + 6) ∧
    zC.gates.length = z₁.gates.length + z₂.gates.length + 3 ∧
    zC.deg ≤ max z₁.deg z₂.deg + 2 ∧
    (∀ g ∈ A, slpVal ℓ (zC.relabel g) = slpVal ℓ zC ↔ g ∈ U) := by
  intro zC
  have hUG : U ≤ GalLab f ℓ := hUA.trans hAG
  have htail := isLeftTransversal_tail_spec htr hh
  have hUfix : ∀ (μ : ℤ) (u : Perm (Fin f.natDegree)), u ∈ U →
      slpVal ℓ ((slpAddConstMul z₁ z₂ μ).relabel u) = slpVal ℓ (slpAddConstMul z₁ z₂ μ) := by
    intro μ u hu
    change ((slpAddConstMul z₁ z₂ μ).relabel u).eval (fun k => (ℓ k : ℂ)) =
      (slpAddConstMul z₁ z₂ μ).eval (fun k => (ℓ k : ℂ))
    rw [SLP.eval_relabel, (slpAddConstMul_spec hW₁ hW₂ μ).2.1, (slpAddConstMul_spec hW₁ hW₂ μ).2.1]
    have ⟨h1, h2⟩ := hFixU u hu
    simp only [slpVal, SLP.eval_relabel] at h1 h2
    rw [h1, h2]
  have hpairs_G : ∀ p ∈ ts.tail.map fun g => (1, g), p.1 ∈ GalLab f ℓ ∧ p.2 ∈ GalLab f ℓ := by
    intro p hp
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    exact ⟨(GalLab f ℓ).one_mem, hAG (htail.1 t ht).1⟩
  have hsep_iff : ∀ μ : ℤ,
      (sepFromOneP f a M (slpAddConstMul z₁ z₂ μ) ts.tail).run O = true ↔
      ∀ t ∈ ts.tail, slpVal ℓ ((slpAddConstMul z₁ z₂ μ).relabel t) ≠
        slpVal ℓ (slpAddConstMul z₁ z₂ μ) := by
    intro μ
    unfold sepFromOneP
    have horb := galOrbit_finset_of_stab hUG hUidx (hUfix μ) hpairs_G
    rw [sepPairsRelabelP_spec hO hg horb]
    constructor
    · intro h t ht heq
      have h1 := h (1, t) (List.mem_map.2 ⟨t, ht, rfl⟩)
      rw [slp_relabel_one] at h1
      exact h1 heq.symm
    · intro h p hp
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
      rw [slp_relabel_one]
      exact (h t ht).symm
  let u : Fin ts.tail.length → ℂ := fun i =>
    slpVal ℓ (z₁.relabel ts.tail[i]) - slpVal ℓ z₁
  let v : Fin ts.tail.length → ℂ := fun i =>
    slpVal ℓ (z₂.relabel ts.tail[i]) - slpVal ℓ z₂
  have huv_ne : ∀ i : Fin ts.tail.length, u i ≠ 0 ∨ v i ≠ 0 := by
    intro i
    have ht := htail.1 ts.tail[i] (List.getElem_mem _)
    rcases hMove ts.tail[i] ht.1 ht.2 with h1 | h2
    · exact Or.inl (sub_ne_zero.2 h1)
    · exact Or.inr (sub_ne_zero.2 h2)
  obtain ⟨μ₀, hμ₀_le, hμ₀_ne⟩ := exists_sep_linear_comb u v huv_ne
  have hex : ∃ k : ℕ, k ≤ ts.tail.length ∧
      (sepFromOneP f a M (slpAddConstMul z₁ z₂ ((1 + k : ℕ) : ℤ)) ts.tail).run O = true := by
    refine ⟨μ₀, hμ₀_le, (hsep_iff _).2 fun t ht heq => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
    have hval : slpVal ℓ ((slpAddConstMul z₁ z₂ ((1 + μ₀ : ℕ) : ℤ)).relabel ts.tail[i]) -
        slpVal ℓ (slpAddConstMul z₁ z₂ ((1 + μ₀ : ℕ) : ℤ)) =
        u ⟨i, hi⟩ + ((1 + μ₀ : ℕ) : ℂ) * v ⟨i, hi⟩ := by
      simp only [slpVal, SLP.eval_relabel, (slpAddConstMul_spec hW₁ hW₂ _).2.1, u, v, Fin.getElem_fin]
      push_cast; ring
    have h0 : u ⟨i, hi⟩ + ((1 + μ₀ : ℕ) : ℂ) * v ⟨i, hi⟩ = 0 := by
      rw [← hval, sub_eq_zero]; exact heq
    exact hμ₀_ne ⟨i, hi⟩ h0
  have hfind := findSepIntP_spec O 1 ts.tail.length
    (fun μ => sepFromOneP f a M (slpAddConstMul z₁ z₂ μ) ts.tail) hex
  set μ := (findSepIntP 1 ts.tail.length
    (fun μ => sepFromOneP f a M (slpAddConstMul z₁ z₂ μ) ts.tail)).run O
  have hzC_eq : zC = slpAddConstMul z₁ z₂ μ := by simp [zC, μ, combineSLPsP]
  have hμ_le : μ ≤ ((1 + 8 ^ f.natDegree : ℕ) : ℤ) := by
    have htl : ts.tail.length ≤ ts.length := by cases ts <;> simp
    exact hfind.2.1.trans (Int.ofNat_le.2 (by omega))
  have hμ_bits : bitLen μ ≤ 8 * f.natDegree + 6 :=
    (giantCore_const_bitLen_le hn).2.1 μ (by omega) hμ_le
  have hspec := slpAddConstMul_spec.{0} hW₁ hW₂ μ
  rw [hzC_eq]
  refine ⟨hspec.1, slpAddConstMul_varsIn μ hV₁ hV₂, slpAddConstMul_constBitsLe hC₁ hC₂ hμ_bits,
    hspec.2.2.1, hspec.2.2.2.1, ?_⟩
  exact stab_eq_of_tail_ne hAG hUA htr hh (hUfix μ) ((hsep_iff μ).1 hfind.2.2)

end SubprocedureSpecs

/-! ## 3. Case I reverse filtration and `runCaseIChildrenP_spec` -/

section CaseISpec

variable {O : GOracle}

/-- Pointwise fixer of all leaves in a list of subtrees. -/
def fixKerList {n : ℕ} (ls : List (RootTree n)) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ c ∈ ls, g ∈ fixKer c}
  one_mem' := fun c _ => (fixKer c).one_mem
  mul_mem' := fun h1 h2 c hc => (fixKer c).mul_mem (h1 c hc) (h2 c hc)
  inv_mem' := fun h c hc => (fixKer c).inv_mem (h c hc)

theorem fixKerList_eq_fixKer_node {n : ℕ} (cs : List (RootTree n)) :
    fixKerList cs = fixKer (.node cs) := by
  ext g
  simp only [fixKerList, fixKer, Subgroup.mem_mk, RootTree.leaves,
    RootTree.leavesList_eq_flatMap, List.mem_flatMap]
  exact ⟨fun h x ⟨c, hc, hx⟩ => h c hc x hx, fun h c hc x hx => h x ⟨c, hc, hx⟩⟩

theorem treePotentialList_append {n : ℕ} (A : Subgroup (Perm (Fin n))) (l₁ l₂ : List (RootTree n)) :
    treePotentialList A (l₁ ++ l₂) = treePotentialList A l₁ * treePotentialList A l₂ := by
  induction l₁ with
  | nil => simp [treePotentialList]
  | cons c tl ih => simp [treePotentialList, ih, mul_assoc]

theorem treePotentialList_pos {n : ℕ} (A : Subgroup (Perm (Fin n))) (l : List (RootTree n))
    (hV : ∀ c ∈ l, c.Valid) : 1 ≤ treePotentialList A l := by
  induction l with
  | nil => simp [treePotentialList]
  | cons c tl ih =>
    have h1 := (treePotential_pos_and_le (A ⊓ autTree c) (hV c (by simp))).1
    have h2 := ih fun x hx => hV x (by simp [hx])
    simp only [treePotentialList]
    exact Nat.mul_pos h1 h2

/-- Reverse filtration theorem for Case I (`O2_GiantCoreTree.md` Theorem 2.4 Part 1):
if `A = M_0 ≥ M_1 ≥ … ≥ M_d = U` satisfies `M_{i-1} ⊓ fixKer cs[i-1] ≤ M_i` and
`M_i / (M_i ⊓ fixKer cs[i-1]) ∈ P^*` for every `i`, then `U / (U ⊓ fixKer (.node cs)) ∈ P^*`. -/
theorem inPStar_of_caseI_chain {n : ℕ} {cs : List (RootTree n)}
    {A U : Subgroup (Perm (Fin n))} (hA : ∀ c ∈ cs, A ≤ autTree c)
    (Ms : List (Subgroup (Perm (Fin n))))
    (hlen : Ms.length = cs.length + 1)
    (hlast : ∀ (h : cs.length < Ms.length), Ms[cs.length]'h = U)
    (hleA : ∀ (i : ℕ) (hi : i < Ms.length), Ms[i]'hi ≤ A)
    (hdec : ∀ (i : ℕ) (hi1 : i + 1 < Ms.length) (hi2 : i < Ms.length), Ms[i + 1]'hi1 ≤ Ms[i]'hi2)
    (hfix : ∀ (i : ℕ) (hi1 : i + 1 < Ms.length) (hi2 : i < Ms.length) (hic : i < cs.length),
      Ms[i]'hi2 ⊓ fixKer (cs[i]'hic) ≤ Ms[i + 1]'hi1)
    (hP : ∀ (i : ℕ) (hi1 : i + 1 < Ms.length) (hic : i < cs.length),
      letI : ((Ms[i + 1]'hi1 ⊓ fixKer (cs[i]'hic)).subgroupOf (Ms[i + 1]'hi1)).Normal :=
        fixKer_subgroupOf_normal ((hleA (i + 1) hi1).trans (hA (cs[i]'hic) (List.getElem_mem hic)))
      InPStar (Ms[i + 1]'hi1 ⧸
        (Ms[i + 1]'hi1 ⊓ fixKer (cs[i]'hic)).subgroupOf (Ms[i + 1]'hi1))) :
    letI : ((U ⊓ fixKer (.node cs)).subgroupOf U).Normal :=
      fixKer_subgroupOf_normal (fun g hg =>
        TreeMapsTo.node rfl 1 fun i =>
          hA cs[i] (List.getElem_mem _) (hleA cs.length (by omega) ((hlast (by omega)).symm ▸ hg)))
    InPStar (U ⧸ (U ⊓ fixKer (.node cs)).subgroupOf U) := by
  have hU_eq : Ms[cs.length]'(by omega) = U := hlast (by omega)
  have hU_le_A : U ≤ A := hU_eq ▸ hleA cs.length (by omega)
  have hdec_le : ∀ i j (hi : i ≤ j) (hj : j ≤ cs.length),
      Ms[j]'(by omega) ≤ Ms[i]'(by omega) := by
    intro i j hij hj
    induction hdiff : j - i generalizing j with
    | zero =>
      have : j = i := by omega
      subst this; exact le_rfl
    | succ d ih =>
      have hj1 : i ≤ j - 1 := by omega
      have hstep : Ms[j]'(by omega) ≤ Ms[j - 1]'(by omega) := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ j)] using hdec (j - 1) (by omega) (by omega)
      exact hstep.trans (ih (j - 1) hj1 (by omega) (by omega))
  have hnorm_fkl : ∀ (ls : List (RootTree n)), (∀ c ∈ ls, c ∈ cs) →
      ∀ g ∈ A, ∀ k ∈ fixKerList ls, g * k * g⁻¹ ∈ fixKerList ls := by
    intro ls hls g hg k hk c hc
    exact fixKer_normal_in_autTree c g (hA c (hls c hc) hg) k (hk c hc)
  let J : ℕ → Subgroup (Perm (Fin n)) := fun i => U ⊓ fixKerList (cs.drop i)
  have hJ0 : J 0 = U ⊓ fixKer (.node cs) := by simp [J, fixKerList_eq_fixKer_node]
  have hJd : J cs.length = U := by
    ext g; simp [J, fixKerList]
  have hJle : ∀ i < cs.length, J i ≤ J (i + 1) := by
    intro i hi g ⟨hgU, hgfix⟩
    refine ⟨hgU, fun c hc => hgfix c ?_⟩
    rw [List.drop_eq_getElem_cons hi]
    exact List.mem_cons_of_mem _ hc
  have hJnorm : ∀ i < cs.length, ∀ m ∈ J (i + 1), ∀ j ∈ J i, m * j * m⁻¹ ∈ J i := by
    intro i _ m hm j hj
    refine ⟨U.mul_mem (U.mul_mem hm.1 hj.1) (U.inv_mem hm.1),
      hnorm_fkl (cs.drop i) (fun c hc => List.mem_of_mem_drop hc) m (hU_le_A hm.1) j hj.2⟩
  -- Key reverse-filtration equality: `J (i + 1) = Ms[i + 1] ⊓ fixKerList (cs.drop (i + 1))`
  have hJ_eq_M : ∀ (i : ℕ) (hi : i < cs.length),
      J (i + 1) = Ms[i + 1]'(by omega) ⊓ fixKerList (cs.drop (i + 1)) := by
    intro i hi
    apply le_antisymm
    · intro g ⟨hgU, hgf⟩
      exact ⟨hdec_le (i + 1) cs.length (by omega) le_rfl (hU_eq.symm ▸ hgU), hgf⟩
    · intro g ⟨hgM, hgf⟩
      have hclimb : ∀ (k : ℕ) (hk1 : i + 1 ≤ k) (hk2 : k ≤ cs.length),
          g ∈ Ms[k]'(by omega) := by
        intro k hk1 hk2
        induction hdiff : k - (i + 1) generalizing k with
        | zero =>
          have : k = i + 1 := by omega
          subst this; exact hgM
        | succ d ih =>
          have hkprev : g ∈ Ms[k - 1]'(by omega) := ih (k - 1) (by omega) (by omega) (by omega)
          have hmem_drop : cs[k - 1]'(by omega) ∈ cs.drop (i + 1) := by
            rw [List.mem_iff_getElem]
            refine ⟨k - 1 - (i + 1), by simp; omega, by simp; congr 1; omega⟩
          have hfk : g ∈ fixKer (cs[k - 1]'(by omega)) := hgf _ hmem_drop
          have hstep := hfix (k - 1) (by omega) (by omega) (by omega) ⟨hkprev, hfk⟩
          simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using hstep
      exact ⟨hU_eq ▸ hclimb cs.length (by omega) le_rfl, hgf⟩
  have hKnorm : ∀ h ∈ U, ∀ k ∈ U ⊓ fixKer (.node cs), h * k * h⁻¹ ∈ U ⊓ fixKer (.node cs) := by
    intro h hh k hk
    refine ⟨U.mul_mem (U.mul_mem hh hk.1) (U.inv_mem hh), ?_⟩
    rw [← fixKerList_eq_fixKer_node] at hk ⊢
    exact hnorm_fkl cs (fun _ hc => hc) h (hU_le_A hh) k hk.2
  have hmain := inPStar_quot_of_filtration (H := U) (K := U ⊓ fixKer (.node cs))
    inf_le_left hKnorm cs.length J hJ0 hJd hJle hJnorm (fun i hi => by
      let M := Ms[i + 1]'(by omega)
      have hM_le_A : M ≤ A := hleA (i + 1) (by omega)
      letI : ((M ⊓ fixKer (cs[i]'hi)).subgroupOf M).Normal :=
        fixKer_subgroupOf_normal (hM_le_A.trans (hA (cs[i]'hi) (List.getElem_mem hi)))
      have hJM : J (i + 1) ≤ M := (hJ_eq_M i hi).le.trans inf_le_left
      let φ : J (i + 1) →* (M ⧸ (M ⊓ fixKer (cs[i]'hi)).subgroupOf M) :=
        (QuotientGroup.mk' ((M ⊓ fixKer (cs[i]'hi)).subgroupOf M)).comp (Subgroup.inclusion hJM)
      refine ⟨_, inferInstance, φ, ?_, ?_⟩
      · ext x
        simp only [MonoidHom.mem_ker, φ, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_inclusion,
          Subgroup.mem_inf, J]
        constructor
        · rintro ⟨-, hxi⟩
          refine ⟨x.2.1, fun c hc => ?_⟩
          rw [List.drop_eq_getElem_cons hi] at hc
          rcases List.mem_cons.1 hc with rfl | hc
          · exact hxi
          · exact x.2.2 c hc
        · rintro ⟨-, hxdrop⟩
          refine ⟨hJM x.2, hxdrop (cs[i]'hi) ?_⟩
          rw [List.drop_eq_getElem_cons hi]; exact List.mem_cons_self
      · have hJ_norm_M : ((J (i + 1)).subgroupOf M).Normal := ⟨fun x hx m => by
          rw [hJ_eq_M i hi] at hx ⊢
          refine ⟨M.mul_mem (M.mul_mem m.2 hx.1) (M.inv_mem m.2),
            hnorm_fkl (cs.drop (i + 1)) (fun c hc => List.mem_of_mem_drop hc) m.1 (hM_le_A m.2) x.1 hx.2⟩⟩
        have hrng_eq : φ.range = ((J (i + 1)).subgroupOf M).map
            (QuotientGroup.mk' ((M ⊓ fixKer (cs[i]'hi)).subgroupOf M)) := by
          ext q; constructor
          · rintro ⟨x, rfl⟩; exact ⟨⟨x.1, hJM x.2⟩, x.2, rfl⟩
          · rintro ⟨m, hm, rfl⟩; exact ⟨⟨m.1, hm⟩, rfl⟩
        have hN_rng : φ.range.Normal := by
          rw [hrng_eq]
          exact hJ_norm_M.map _ (QuotientGroup.mk'_surjective _)
        exact inPStar_of_isSubnormal (hP i (by omega) hi) (isSubnormal_of_normal φ.range))
  have : ((U ⊓ fixKer (.node cs)).subgroupOf U).Normal :=
    fixKer_subgroupOf_normal (fun g hg =>
      TreeMapsTo.node rfl 1 fun i =>
        hA cs[i] (List.getElem_mem _) (hleA cs.length (by omega) ((hlast (by omega)).symm ▸ hg)))
  exact inPStar_quot_congr rfl hmain

/-- **Complete specification of `runCaseIChildrenP` (Case I)**, including the reverse filtration
proof of `InPStar (U ⧸ (U ⊓ fixKer T).subgroupOf U)`. -/
theorem runCaseIChildrenP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree) {M : ℕ}
    {recCall : List (Perm (Fin f.natDegree)) → RootTree f.natDegree → GProg (GiantCoreOut f.natDegree)}
    {cs : List (RootTree f.natDegree)} (hV : (RootTree.node cs).Valid)
    {A : Subgroup (Perm (Fin f.natDegree))} {aGens : List (Perm (Fin f.natDegree))}
    (haGens : genGroup aGens = A) (haLen : aGens.length ≤ f.natDegree * f.natDegree)
    (hAG : A ≤ GalLab f ℓ) (hAaut : InAutTree A (.node cs))
    (hTopTriv : ∀ g ∈ A, topPermOfTree cs g = 1)
    (hM : A.relIndex (GalLab f ℓ) * treePotential A (.node cs) ≤ M)
    (hRec : ∀ (gens : List (Perm (Fin f.natDegree))) (c : RootTree f.natDegree),
      c ∈ cs → genGroup gens ≤ A → gens.length ≤ f.natDegree * f.natDegree →
      (genGroup gens).relIndex (GalLab f ℓ) * treePotential (genGroup gens) c ≤ M →
      GiantCoreRecSpec f ℓ (genGroup gens) c ((recCall gens c).run O)) :
    GiantCoreRecSpec f ℓ A (.node cs) ((runCaseIChildrenP f a M recCall cs aGens).run O) := by
  cases hV with
  | node hd2 hch hnd =>
  have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node hd2 hch hnd
  have hA_fixChild : ∀ c ∈ cs, A ≤ autTree c := by
    intro c hc g hgA
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
    have hsp := topPermOfTree_spec hVnode (hAaut hgA) ⟨i, hi⟩
    have h1 : topPermOfTree cs g ⟨i, hi⟩ = ⟨i, hi⟩ := by rw [hTopTriv g hgA]; rfl
    have hcs : cs[topPermOfTree cs g ⟨i, hi⟩] = cs[i] := congrArg (fun idx : Fin cs.length => cs[idx]) h1
    exact hcs ▸ hsp
  have hpot_node : treePotential A (.node cs) = treePotentialList A cs := by
    have hact : nodeActionOf A cs = .triv := by unfold nodeActionOf; exact if_pos hTopTriv
    simp [treePotential, hact, phi]
  set r := (RootTree.node cs).leaves.length
  have hr_pos : 1 ≤ r := RootTree.leaves_length_pos_of_valid hVnode
  have hr_le_n : r ≤ f.natDegree := by
    have := hnd.length_le_card; simpa [Fintype.card_fin] using this
  let mergeZ : Option (SLP f.natDegree) → Option (SLP f.natDegree) → List (Perm (Fin f.natDegree)) →
      GProg (Option (SLP f.natDegree)) := fun z1Opt z2Opt csTail =>
    z1Opt.elim (pure z2Opt) fun z1 =>
      z2Opt.elim (pure (some z1)) fun z2 => do
        let zComb ← combineSLPsP f a M z1 z2 csTail
        pure (some zComb)
  let stepFn := fun (st : List (Perm (Fin f.natDegree)) × List (Perm (Fin f.natDegree)) ×
      Option (SLP f.natDegree) × List (RootTree f.natDegree)) (c : RootTree f.natDegree) => do
    let (curGens, curCosets, curZOpt, builtRev) := st
    let outC ← recCall curGens c
    let newCosets := composeTransversals curCosets outC.cosets
    let newZOpt ← mergeZ curZOpt outC.zSLP newCosets.tail
    pure (outC.uGens, newCosets, newZOpt, outC.tree :: builtRev)
  -- Prefix invariant for the fold over `cs = pref ++ rem`
  let FoldInv : List (RootTree f.natDegree) → List (RootTree f.natDegree) →
      (List (Perm (Fin f.natDegree)) × List (Perm (Fin f.natDegree)) ×
        Option (SLP f.natDegree) × List (RootTree f.natDegree)) → Prop :=
    fun pref rem st =>
      let B := genGroup st.1
      let built := st.2.2.2.reverse
      B ≤ A ∧
      A ⊓ fixKerList pref ≤ B ∧
      st.1.length ≤ f.natDegree * f.natDegree ∧
      built.length = pref.length ∧
      (∀ (i : ℕ) (hi1 : i < built.length) (hi2 : i < pref.length),
        (built[i]'hi1).Valid ∧
        (∀ x, x ∈ (built[i]'hi1).leaves ↔ x ∈ (pref[i]'hi2).leaves) ∧
        InAutTree B (built[i]'hi1)) ∧
      (∃ Ms : List (Subgroup (Perm (Fin f.natDegree))),
        Ms.length = pref.length + 1 ∧
        (∀ (hl : pref.length < Ms.length), Ms[pref.length]'hl = B) ∧
        (∀ (i : ℕ) (hi : i < Ms.length), Ms[i]'hi ≤ A) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < Ms.length) (hi2 : i < Ms.length), Ms[i + 1]'hi1 ≤ Ms[i]'hi2) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < Ms.length) (hi2 : i < Ms.length) (hip : i < pref.length),
          Ms[i]'hi2 ⊓ fixKer (pref[i]'hip) ≤ Ms[i + 1]'hi1) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < Ms.length) (hip : i < pref.length),
          ∀ (hA_i : A ≤ autTree (pref[i]'hip)) (hle_i : Ms[i + 1]'hi1 ≤ A),
          letI : ((Ms[i + 1]'hi1 ⊓ fixKer (pref[i]'hip)).subgroupOf (Ms[i + 1]'hi1)).Normal :=
            fixKer_subgroupOf_normal (hle_i.trans hA_i)
          InPStar (Ms[i + 1]'hi1 ⧸
            (Ms[i + 1]'hi1 ⊓ fixKer (pref[i]'hip)).subgroupOf (Ms[i + 1]'hi1)))) ∧
      IsLeftTransversal A B st.2.1 ∧
      st.2.1.head? = some 1 ∧
      B.relIndex A * treePotentialList B built * treePotentialList B rem ≤ treePotentialList A cs ∧
      (st.2.2.1 = none ↔ B = A) ∧
      (∀ z, st.2.2.1 = some z →
        let D_acc := Nat.log 2 (treePotentialList A cs) -
          Nat.log 2 (treePotentialList B built * treePotentialList B rem)
        z.WellFormed ∧
        z.VarsIn (RootTree.node cs).leaves ∧
        z.ConstBitsLe (8 * f.natDegree + 6) ∧
        z.gates.length + 3 ≤ 10 * r ^ 2 * D_acc ∧
        z.deg ≤ 2 * r ^ 2 + 4 * r * D_acc ∧
        ∀ g ∈ A, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ B)
  -- Induction on `rem` preserving `FoldInv`
  have hstep : ∀ (rem pref : List (RootTree f.natDegree)) (st),
      cs = pref ++ rem → FoldInv pref rem st → FoldInv cs [] ((rem.foldlM stepFn st).run O) := by
    intro rem
    induction rem with
    | nil =>
      intro pref st hcs hinv
      simp only [List.append_nil] at hcs; subst hcs
      simpa using hinv
    | cons c rest ih =>
      intro pref st hcs hinv
      rcases st with ⟨curGens, curCosets, curZOpt, builtRev⟩
      obtain ⟨hB_le, hfix_pref, hcurLen, hbuiltLen, hbuiltSpec, hMs, hBtr, hBhead, hBpot,
        hzNone, hzSome⟩ := hinv
      set B := genGroup curGens
      set built := builtRev.reverse
      have hc_mem : c ∈ cs := by rw [hcs]; simp
      have hcV : c.Valid := hch c hc_mem
      have hB_aut_c : B ≤ autTree c := hB_le.trans (hA_fixChild c hc_mem)
      have hB_inf_c : B ⊓ autTree c = B := inf_eq_left.2 hB_aut_c
      have hpot_built_pos : 1 ≤ treePotentialList B built := treePotentialList_pos B built fun t ht => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
        exact (hbuiltSpec i hi (by omega)).1
      have hpot_rest_pos : 1 ≤ treePotentialList B rest := treePotentialList_pos B rest fun t ht =>
        hch t (by rw [hcs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
      have hBpot_c : B.relIndex A * treePotential B c ≤ treePotentialList A cs := by
        have hsplit : treePotentialList B (c :: rest) = treePotential B c * treePotentialList B rest := by
          simp [treePotentialList, hB_inf_c]
        rw [hsplit] at hBpot
        calc B.relIndex A * treePotential B c
            = B.relIndex A * 1 * (treePotential B c * 1) := by ring
          _ ≤ B.relIndex A * treePotentialList B built * (treePotential B c * treePotentialList B rest) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ hpot_built_pos) (Nat.mul_le_mul_left _ hpot_rest_pos)
          _ ≤ treePotentialList A cs := hBpot
      have hB_M : B.relIndex (GalLab f ℓ) * treePotential B c ≤ M := by
        have hmul := Subgroup.relIndex_mul_relIndex B A (GalLab f ℓ) hB_le hAG
        calc B.relIndex (GalLab f ℓ) * treePotential B c
            = A.relIndex (GalLab f ℓ) * (B.relIndex A * treePotential B c) := by rw [← hmul]; ring
          _ ≤ A.relIndex (GalLab f ℓ) * treePotentialList A cs := Nat.mul_le_mul_left _ hBpot_c
          _ ≤ M := hpot_node ▸ hM
      have houtC := hRec curGens c hc_mem hB_le hcurLen hB_M
      set outC := (recCall curGens c).run O
      set C := genGroup outC.uGens
      have hC_le_B : C ≤ B := houtC.u_le
      have hC_le_A : C ≤ A := hC_le_B.trans hB_le
      set newCosets := composeTransversals curCosets outC.cosets
      have hCtr : IsLeftTransversal A C newCosets :=
        isLeftTransversal_compose hC_le_B hB_le hBtr houtC.cosets_trans
      have hChead : newCosets.head? = some 1 :=
        composeTransversals_head? hBhead houtC.cosets_head
      have hC_aut_outC : C ≤ autTree outC.tree := houtC.inAutTree
      have hC_inf_outC : C ⊓ autTree outC.tree = C := inf_eq_left.2 hC_aut_outC
      have hCpot_step : C.relIndex A * treePotentialList C (built ++ [outC.tree]) * treePotentialList C rest ≤
          treePotentialList A cs := by
        have hmul := Subgroup.relIndex_mul_relIndex C B A hC_le_B hB_le
        have h1 : treePotentialList C (built ++ [outC.tree]) =
            treePotentialList C built * treePotential C outC.tree := by
          simp [treePotentialList_append, treePotentialList, hC_inf_outC]
        have h2 : treePotentialList B (c :: rest) = treePotential B c * treePotentialList B rest := by
          simp [treePotentialList, hB_inf_c]
        rw [h1, ← hmul]
        calc C.relIndex B * B.relIndex A * (treePotentialList C built * treePotential C outC.tree) *
              treePotentialList C rest
            = B.relIndex A * treePotentialList C built * (C.relIndex B * treePotential C outC.tree) *
              treePotentialList C rest := by ring
          _ ≤ B.relIndex A * treePotentialList B built * treePotential B c * treePotentialList B rest := by
              refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _
                (treePotentialList_mono hC_le_B built)) houtC.pot_conserve)
                (treePotentialList_mono hC_le_B rest)
          _ = B.relIndex A * treePotentialList B built * (treePotential B c * treePotentialList B rest) := by ring
          _ = B.relIndex A * treePotentialList B built * treePotentialList B (c :: rest) := by rw [← h2]
          _ ≤ treePotentialList A cs := hBpot
      have hC_idx_M : C.relIndex (GalLab f ℓ) ≤ M := by
        have hpos1 : 1 ≤ treePotentialList C (built ++ [outC.tree]) :=
          treePotentialList_pos C _ fun t ht => by
            rcases List.mem_append.1 ht with ht | ht
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht; exact (hbuiltSpec i hi (by omega)).1
            · rw [List.mem_singleton.1 ht]; exact houtC.tree_valid
        have hpos2 : 1 ≤ treePotentialList C rest := treePotentialList_pos C rest fun t ht =>
          hch t (by rw [hcs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
        have hC_idx_A : C.relIndex A ≤ treePotentialList A cs := by
          calc C.relIndex A = C.relIndex A * 1 * 1 := by ring
            _ ≤ C.relIndex A * treePotentialList C (built ++ [outC.tree]) * treePotentialList C rest :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hpos1) hpos2
            _ ≤ treePotentialList A cs := hCpot_step
        have hmul := Subgroup.relIndex_mul_relIndex C A (GalLab f ℓ) hC_le_A hAG
        calc C.relIndex (GalLab f ℓ) = A.relIndex (GalLab f ℓ) * C.relIndex A := by rw [← hmul, mul_comm]
          _ ≤ A.relIndex (GalLab f ℓ) * treePotentialList A cs := Nat.mul_le_mul_left _ hC_idx_A
          _ ≤ M := hpot_node ▸ hM
      have hnewCosets_len : newCosets.length ≤ 8 ^ f.natDegree := by
        rw [isLeftTransversal_length_eq_relIndex hC_le_A hCtr]
        have hpos1 : 1 ≤ treePotentialList C (built ++ [outC.tree]) :=
          treePotentialList_pos C _ fun t ht => by
            rcases List.mem_append.1 ht with ht | ht
            · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht; exact (hbuiltSpec i hi (by omega)).1
            · rw [List.mem_singleton.1 ht]; exact houtC.tree_valid
        have hpos2 : 1 ≤ treePotentialList C rest := treePotentialList_pos C rest fun t ht =>
          hch t (by rw [hcs]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
        have h1 : C.relIndex A ≤ treePotential A (.node cs) := by
          rw [hpot_node]
          calc C.relIndex A = C.relIndex A * 1 * 1 := by ring
            _ ≤ C.relIndex A * treePotentialList C (built ++ [outC.tree]) * treePotentialList C rest :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hpos1) hpos2
            _ ≤ treePotentialList A cs := hCpot_step
        exact h1.trans ((treePotential_pos_and_le A hVnode).2.trans
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
      set P_tot := treePotentialList A cs
      set P_prev := treePotentialList B built * treePotentialList B (c :: rest)
      set P_next := treePotentialList C (built ++ [outC.tree]) * treePotentialList C rest
      have hlog_add : (Nat.log 2 P_tot - Nat.log 2 P_prev) + (potLog B c - potLog C outC.tree) ≤
          Nat.log 2 P_tot - Nat.log 2 P_next := by
        obtain ⟨et, het⟩ := treePotentialList_isTwoPow A cs
        change P_tot = 2 ^ et at het
        obtain ⟨eb, heb⟩ := treePotentialList_isTwoPow B built
        obtain ⟨er, her⟩ := treePotentialList_isTwoPow B rest
        obtain ⟨ec1, hec1⟩ := treePotentialList_isTwoPow C built
        obtain ⟨ec2, hec2⟩ := treePotentialList_isTwoPow C rest
        have hle_b : ec1 ≤ eb := by
          have := treePotentialList_mono hC_le_B built
          rw [heb, hec1] at this; exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
        have hle_r : ec2 ≤ er := by
          have := treePotentialList_mono hC_le_B rest
          rw [her, hec2] at this; exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 this
        have hle_c : potLog C outC.tree ≤ potLog B c := potLog_le_iff.2 (by
          have hpos : 1 ≤ C.relIndex B := relIndex_pos' C B
          exact (Nat.le_mul_of_pos_left _ hpos).trans houtC.pot_conserve)
        have hPprev_pow : P_prev = 2 ^ (eb + potLog B c + er) := by
          simp only [P_prev, treePotentialList, hB_inf_c, heb, her, ← two_pow_potLog B c, pow_add]; ring
        have hPnext_pow : P_next = 2 ^ (ec1 + potLog C outC.tree + ec2) := by
          simp only [P_next, treePotentialList_append, treePotentialList, hC_inf_outC, hec1, hec2,
            ← two_pow_potLog C outC.tree, pow_add]; ring
        have hprev_le_tot : eb + potLog B c + er ≤ et := by
          have h1 : P_prev ≤ P_tot := by
            have hpos : 1 ≤ B.relIndex A := relIndex_pos' B A
            calc P_prev = 1 * P_prev := (one_mul _).symm
              _ ≤ B.relIndex A * P_prev := Nat.mul_le_mul_right _ hpos
              _ = B.relIndex A * treePotentialList B built * treePotentialList B (c :: rest) := by ring
              _ ≤ P_tot := hBpot
          rw [hPprev_pow, het] at h1
          exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 h1
        rw [het, hPprev_pow, hPnext_pow, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num),
          Nat.log_pow (by norm_num)]
        omega
      have hcs' : cs = (pref ++ [c]) ++ rest := by simpa [List.append_assoc] using hcs
      simp only [List.foldlM_cons, Prog.run_bind]
      refine ih (pref ++ [c]) ((stepFn (curGens, curCosets, curZOpt, builtRev) c).run O) hcs' ?_
      set newZOpt := (mergeZ curZOpt outC.zSLP newCosets.tail).run O
      have hst_eq : (stepFn (curGens, curCosets, curZOpt, builtRev) c).run O =
          (outC.uGens, newCosets, newZOpt, outC.tree :: builtRev) := by
        simp [stepFn, outC, newCosets, newZOpt]
      rw [hst_eq]
      dsimp only [FoldInv]
      have hrev_eq : (outC.tree :: builtRev).reverse = built ++ [outC.tree] := by
        simp [built]
      rw [hrev_eq]
      refine ⟨hC_le_A, ?_, houtC.uGens_len, by simp [hbuiltLen], ?_, ?_, hCtr, hChead, hCpot_step, ?_, ?_⟩
      · intro g ⟨hgA, hgfix⟩
        have hgB : g ∈ B := hfix_pref ⟨hgA, fun t ht => hgfix t (List.mem_append_left _ ht)⟩
        have hgc : g ∈ fixKer c := hgfix c (by simp)
        exact houtC.fixKer_le_u ⟨hgB, hgc⟩
      · intro i hi1 hi2
        simp only [List.length_append, List.length_singleton] at hi1 hi2
        by_cases hip : i < pref.length
        · have h1 := hbuiltSpec i (by omega) hip
          have hget1 : (built ++ [outC.tree])[i]'(by simp; omega) = built[i]'(by omega) :=
            List.getElem_append_left (by omega)
          have hget2 : (pref ++ [c])[i]'(by simp; omega) = pref[i]'hip :=
            List.getElem_append_left hip
          rw [hget1, hget2]
          exact ⟨h1.1, h1.2.1, hC_le_B.trans h1.2.2⟩
        · have hi_eq : i = pref.length := by omega
          subst hi_eq
          have hget1 : (built ++ [outC.tree])[pref.length]'(by simp [hbuiltLen]) = outC.tree := by
            rw [List.getElem_append_right (by omega)]; simp [hbuiltLen]
          have hget2 : (pref ++ [c])[pref.length]'(by simp) = c := by
            rw [List.getElem_append_right le_rfl]; simp
          rw [hget1, hget2]
          exact ⟨houtC.tree_valid, houtC.tree_leaves_iff, houtC.inAutTree⟩
      · obtain ⟨Ms, hMsLen, hMsLast, hMsLeA, hMsDec, hMsFix, hMsP⟩ := hMs
        refine ⟨Ms ++ [C], by simp [hMsLen], ?_, ?_, ?_, ?_, ?_⟩
        · intro hl
          rw [List.getElem_append_right (by simp [hMsLen])]
          simp [hMsLen, C]
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases him : i < Ms.length
          · rw [List.getElem_append_left him]; exact hMsLeA i him
          · have : i = Ms.length := by omega
            subst this; rw [List.getElem_append_right le_rfl]; simp [hC_le_A]
        · intro i hi1 hi2
          simp only [List.length_append, List.length_singleton] at hi1 hi2
          by_cases hip : i < pref.length
          · rw [List.getElem_append_left (show i + 1 < Ms.length by omega),
              List.getElem_append_left (show i < Ms.length by omega)]
            exact hMsDec i (by omega) (by omega)
          · have hi_eq : i = pref.length := by omega
            subst hi_eq
            rw [List.getElem_append_right (show Ms.length ≤ pref.length + 1 by omega),
              List.getElem_append_left (show pref.length < Ms.length by omega)]
            simpa [hMsLen, hMsLast (by omega)] using hC_le_B
        · intro i hi1 hi2 hip
          simp only [List.length_append, List.length_singleton] at hi1 hi2 hip
          by_cases hip' : i < pref.length
          · rw [List.getElem_append_left (show i < Ms.length by omega),
              List.getElem_append_left hip',
              List.getElem_append_left (show i + 1 < Ms.length by omega)]
            exact hMsFix i (by omega) (by omega) hip'
          · have hi_eq : i = pref.length := by omega
            subst hi_eq
            rw [List.getElem_append_left (show pref.length < Ms.length by omega),
              List.getElem_append_right le_rfl,
              List.getElem_append_right (show Ms.length ≤ pref.length + 1 by omega)]
            simpa [hMsLen, hMsLast (by omega)] using houtC.fixKer_le_u
        · intro i hi1 hip hA_i hle_i
          simp only [List.length_append, List.length_singleton] at hi1 hip
          by_cases hip' : i < pref.length
          · have hgetM : (Ms ++ [C])[i + 1]'(by simp; omega) = Ms[i + 1]'(by omega) :=
              List.getElem_append_left (by omega)
            have hgetP : (pref ++ [c])[i]'(by simp; omega) = pref[i]'hip' :=
              List.getElem_append_left hip'
            have h1 := hMsP i (by omega) hip' (hgetP ▸ hA_i) (hgetM ▸ hle_i)
            generalize_proofs hN1
            revert hN1
            rw [hgetM, hgetP]
            intro hN1
            exact inPStar_quot_congr rfl h1
          · have hi_eq : i = pref.length := by omega
            subst hi_eq
            have hgetM : (Ms ++ [C])[pref.length + 1]'(by simp [hMsLen]) = C := by
              rw [List.getElem_append_right (by omega)]; simp [hMsLen]
            have hgetP : (pref ++ [c])[pref.length]'(by simp) = c := by
              rw [List.getElem_append_right le_rfl]; simp
            have hP_C := houtC.inPStar_quot
            dsimp only at hP_C
            generalize_proofs hN1
            revert hN1
            rw [hgetM, hgetP]
            intro hN1
            exact inPStar_quot_congr rfl hP_C
      · cases hcurZ : curZOpt with
        | none =>
          have hBA : B = A := hzNone.1 hcurZ
          cases houtZ : outC.zSLP with
          | none =>
            have hCB : C = B := houtC.zSLP_none_iff.1 houtZ
            change newZOpt = none ↔ C = A
            simp [newZOpt, mergeZ, hcurZ, houtZ, Option.elim, hCB, hBA]
          | some z2 =>
            have hCneB : C ≠ B := fun h => by
              have := houtC.zSLP_none_iff.2 h; rw [houtZ] at this; cases this
            change newZOpt = none ↔ C = A
            simp [newZOpt, mergeZ, hcurZ, houtZ, Option.elim, ← hBA, hCneB]
        | some z1 =>
          have hBneA : B ≠ A := fun h => by
            have := hzNone.2 h; rw [hcurZ] at this; cases this
          have hCneA : C ≠ A := fun h => hBneA (le_antisymm hB_le (h ▸ hC_le_B))
          change newZOpt = none ↔ C = A
          cases houtZ : outC.zSLP with
          | none => simp [newZOpt, mergeZ, hcurZ, houtZ, Option.elim, hCneA]
          | some z2 => simp [newZOpt, mergeZ, hcurZ, houtZ, Option.elim, hCneA]
      · intro z hz
        have hsub_c : ∀ x ∈ c.leaves, x ∈ (RootTree.node cs).leaves := fun x hx => by
          rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
          exact List.mem_flatMap.2 ⟨c, hc_mem, hx⟩
        have hcle_r : c.leaves.length ≤ r := by
          have h1 := Finset.card_le_card (fun x hx => List.mem_toFinset.2 (hsub_c x (List.mem_toFinset.1 hx)))
          rw [List.toFinset_card_of_nodup (RootTree.leaves_nodup_of_valid hcV),
            List.toFinset_card_of_nodup hnd] at h1
          exact h1
        cases hcurZ : curZOpt with
        | none =>
          have hBA : B = A := hzNone.1 hcurZ
          cases houtZ : outC.zSLP with
          | none => simp [newZOpt, mergeZ, hcurZ, houtZ] at hz
          | some z2 =>
            simp only [newZOpt, mergeZ, hcurZ, houtZ, Option.elim, Prog.run_pure', Option.some.injEq] at hz
            subst hz
            obtain ⟨hW2, hV2, hCB2, hG2, hDeg2, hStab2⟩ := houtC.zSLP_some z2 houtZ
            have hDc_le : potLog B c - potLog C outC.tree ≤
                Nat.log 2 P_tot - Nat.log 2 P_next := by omega
            refine ⟨hW2, SLP.varsIn_mono hsub_c hV2, hCB2, ?_, ?_,
              fun g hg => hStab2 g (show g ∈ B by rw [hBA]; exact hg)⟩
            · exact hG2.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hcle_r 2)) hDc_le)
            · exact hDeg2.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcle_r 2))
                (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hcle_r) hDc_le))
        | some z1 =>
          cases houtZ : outC.zSLP with
          | none =>
            have hCB : C = B := houtC.zSLP_none_iff.1 houtZ
            simp only [newZOpt, mergeZ, hcurZ, houtZ, Option.elim, Prog.run_pure', Option.some.injEq] at hz
            subst hz
            obtain ⟨hW1, hV1, hCB1, hG1, hDeg1, hStab1⟩ := hzSome z1 hcurZ
            have hDp_le : Nat.log 2 P_tot - Nat.log 2 P_prev ≤
                Nat.log 2 P_tot - Nat.log 2 P_next := by omega
            refine ⟨hW1, hV1, hCB1, hG1.trans (Nat.mul_le_mul_left _ hDp_le),
              hDeg1.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hDp_le) _),
              fun g hg => by change _ ↔ g ∈ C; rw [hCB]; exact hStab1 g hg⟩
          | some z2 =>
            simp only [newZOpt, mergeZ, hcurZ, houtZ, Option.elim, Prog.run_bind, Prog.run_pure', Option.some.injEq] at hz
            obtain ⟨hW1, hV1, hCB1, hG1, hDeg1, hStab1⟩ := hzSome z1 hcurZ
            obtain ⟨hW2, hV2, hCB2, hG2, hDeg2, hStab2⟩ := houtC.zSLP_some z2 houtZ
            have hBneA : B ≠ A := fun h => by have := hzNone.2 h; rw [hcurZ] at this; cases this
            have hCneB : C ≠ B := fun h => by
              have := houtC.zSLP_none_iff.2 h; rw [houtZ] at this; cases this
            have hDp_pos : 1 ≤ Nat.log 2 P_tot - Nat.log 2 P_prev := by
              have h2 : 2 ≤ B.relIndex A := by
                by_contra hlt; push Not at hlt
                have hpos : 0 < B.relIndex A := relIndex_pos' B A
                exact hBneA (eq_of_le_of_relIndex_eq_one hB_le (by omega))
              obtain ⟨et, het⟩ := treePotentialList_isTwoPow A cs
              change P_tot = 2 ^ et at het
              obtain ⟨ep1, hep1⟩ := treePotentialList_isTwoPow B built
              obtain ⟨ep2, hep2⟩ := treePotentialList_isTwoPow B (c :: rest)
              have hPprev : P_prev = 2 ^ (ep1 + ep2) := by simp [P_prev, hep1, hep2, pow_add]
              have hmul : 2 ^ (1 + (ep1 + ep2)) ≤ 2 ^ et := by
                rw [pow_add, pow_one, ← hPprev, ← het]
                calc 2 * P_prev ≤ B.relIndex A * P_prev := Nat.mul_le_mul_right _ h2
                  _ = B.relIndex A * treePotentialList B built * treePotentialList B (c :: rest) := by ring
                  _ ≤ P_tot := hBpot
              have hle := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hmul
              rw [het, hPprev, Nat.log_pow (by norm_num), Nat.log_pow (by norm_num)]
              omega
            have hDc_pos : 1 ≤ potLog B c - potLog C outC.tree := by
              have := potLog_sub_pos_of_ne hC_le_B hCneB houtC.pot_conserve
              omega
            have hComb := combineSLPsP_spec hO hg hn hAG hC_le_A hC_idx_M hCtr hChead hnewCosets_len
              hW1 hW2 hV1 (SLP.varsIn_mono hsub_c hV2) hCB1 hCB2
              (fun u hu => ⟨(hStab1 u (hC_le_A hu)).2 (hC_le_B hu), (hStab2 u (hC_le_B hu)).2 hu⟩)
              (fun g hg hgC => by
                by_cases hgB : g ∈ B
                · exact Or.inr fun heq => hgC ((hStab2 g hgB).1 heq)
                · exact Or.inl fun heq => hgB ((hStab1 g hg).1 heq))
            subst hz
            have hG2' : z2.gates.length + 3 ≤ 10 * r ^ 2 * (potLog B c - potLog C outC.tree) :=
              hG2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hcle_r 2)))
            have hDeg2' : z2.deg ≤ 2 * r ^ 2 + 4 * r * (potLog B c - potLog C outC.tree) :=
              hDeg2.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcle_r 2))
                (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hcle_r)))
            refine ⟨hComb.1, hComb.2.1, hComb.2.2.1, ?_, ?_, hComb.2.2.2.2.2⟩
            · rw [hComb.2.2.2.1]
              exact gates_combine_bound hG1 hG2' hlog_add
            · exact hComb.2.2.2.2.1.trans (deg_combine_bound hr_pos hDp_pos hDc_pos hlog_add hDeg1 hDeg2')
  -- Apply `hstep` to initial state `(aGens, [1], none, [])`
  have hinit : FoldInv [] cs (aGens, [1], none, []) := by
    refine ⟨haGens.le, by rw [haGens]; exact inf_le_left, haLen, rfl,
      fun _ _ hi => by simp at hi,
      ⟨[A], rfl, fun _ => by simpa using haGens.symm, fun i hi => by
          have : i = 0 := by simp at hi; omega
          subst this; exact le_rfl,
        fun _ hi1 _ => by simp at hi1, fun _ _ _ hip => by simp at hip,
        fun _ _ hip => by simp at hip⟩,
      by rw [haGens]; exact isLeftTransversal_self A, rfl,
      by rw [haGens, Subgroup.relIndex_self]; simp [treePotentialList],
      by simp [haGens], fun _ h => by cases h⟩
  have hfin := hstep cs [] (aGens, [1], none, []) rfl hinit
  set fin := (cs.foldlM stepFn (aGens, [1], none, [])).run O
  have hrun_eq : (runCaseIChildrenP f a M recCall cs aGens).run O =
      ⟨fin.1, fin.2.1, fin.2.2.1, .node fin.2.2.2.reverse⟩ := by
    unfold runCaseIChildrenP
    simp only [Prog.run_bind, Prog.run_pure']
    have hfold : ∀ (f1 : _ → _ → GProg _) (l : List (RootTree f.natDegree)) (s),
        (∀ st c, (f1 st c).run O = (stepFn st c).run O) →
        (l.foldlM f1 s).run O = (l.foldlM stepFn s).run O := by
      intro f1 l; induction l with
      | nil => intro _ _; simp
      | cons x tl ih => intro s h1; simp only [List.foldlM_cons, Prog.run_bind, h1]; exact ih _ h1
    rw [hfold _ cs (aGens, [1], none, []) fun ⟨cg, cc, cz, br⟩ c => by
      simp only [stepFn, mergeZ, Prog.run_bind]
      cases cz <;> cases (recCall cg c).run O |>.zSLP <;> simp [Option.elim]]
  rw [hrun_eq]
  obtain ⟨hU_le, hfix_cs, hUlen, hbuiltLen, hbuiltSpec, hMs, hUtr, hUhead, hUpot, hzNone, hzSome⟩ := hfin
  set U := genGroup fin.1
  set built := fin.2.2.2.reverse
  have hbuilt_valid : (RootTree.node built).Valid := by
    refine RootTree.Valid.node (by omega) ?_ ?_
    · intro c hc; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc; exact (hbuiltSpec i hi (by omega)).1
    · have aux : ∀ (l₁ l₂ : List (RootTree f.natDegree)) (hl : l₁.length = l₂.length),
          (RootTree.leavesList l₂).Nodup →
          (∀ (i : ℕ) (hi : i < l₁.length), (l₁[i]'hi).leaves.Nodup ∧
            (∀ x, x ∈ (l₁[i]'hi).leaves ↔ x ∈ (l₂[i]'(by omega)).leaves)) →
          (RootTree.leavesList l₁).Nodup := by
        intro l₁; induction l₁ with
        | nil => intro _ _ _ _; simp [RootTree.leavesList]
        | cons a tl₁ ihL =>
          intro l₂ hl hnd₂ hsp
          cases l₂ with
          | nil => simp at hl
          | cons b tl₂ =>
            have htl_len : tl₁.length = tl₂.length := by simpa using hl
            simp only [RootTree.leavesList, List.nodup_append] at hnd₂ ⊢
            have h0 := hsp 0 (by simp)
            refine ⟨h0.1, ihL tl₂ htl_len hnd₂.2.1 (fun i hi => hsp (i + 1) (by simpa using hi)),
              fun x hx y hy hxy => ?_⟩
            subst hxy
            have hxb : x ∈ b.leaves := (h0.2 x).1 hx
            rw [RootTree.leavesList_eq_flatMap, List.mem_flatMap] at hy
            obtain ⟨c', hc', hxc'⟩ := hy
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc'
            have hxi : x ∈ (tl₂[i]'(by omega)).leaves :=
              ((hsp (i + 1) (by simpa using hi)).2 x).1 hxc'
            have hxtl : x ∈ RootTree.leavesList tl₂ := by
              rw [RootTree.leavesList_eq_flatMap]
              exact List.mem_flatMap.2 ⟨tl₂[i]'(by omega), List.getElem_mem _, hxi⟩
            exact hnd₂.2.2 x hxb x hxtl rfl
      exact aux built cs hbuiltLen hnd fun i hi =>
        ⟨RootTree.leaves_nodup_of_valid (hbuiltSpec i hi (by omega)).1, (hbuiltSpec i hi (by omega)).2.1⟩
  have hleaves_iff : ∀ x, x ∈ (RootTree.node built).leaves ↔ x ∈ (RootTree.node cs).leaves := by
    intro x
    simp only [RootTree.leaves, RootTree.leavesList_eq_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hxt⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ht
      exact ⟨cs[i]'(by omega), List.getElem_mem _, ((hbuiltSpec i hi (by omega)).2.1 x).1 hxt⟩
    · rintro ⟨c, hc, hxc⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      exact ⟨built[i]'(by omega), List.getElem_mem _, ((hbuiltSpec i (by omega) hi).2.1 x).2 hxc⟩
  have hUaut : InAutTree U (.node built) := fun g hg =>
    TreeMapsTo.node rfl 1 fun i => (hbuiltSpec i.1 i.isLt (by omega)).2.2 hg
  have hTopTriv_built : ∀ g ∈ U, topPermOfTree built g = 1 := fun g hg =>
    topPermOfTree_unique hbuilt_valid fun i => (hbuiltSpec i.1 i.isLt (by omega)).2.2 hg
  have hpot_built_node : treePotential U (.node built) = treePotentialList U built := by
    have hact : nodeActionOf U built = .triv := by unfold nodeActionOf; exact if_pos hTopTriv_built
    simp [treePotential, hact, phi]
  obtain ⟨Ms, hMsLen, hMsLast, hMsLeA, hMsDec, hMsFix, hMsP⟩ := hMs
  have hPStar := inPStar_of_caseI_chain hA_fixChild Ms hMsLen hMsLast hMsLeA hMsDec hMsFix
    (fun i hi1 hic => hMsP i hi1 hic (hA_fixChild (cs[i]'hic) (List.getElem_mem hic)) (hMsLeA (i + 1) hi1))
  refine ⟨hU_le, by rw [← fixKerList_eq_fixKer_node]; exact hfix_cs, hUlen,
    hbuilt_valid, hleaves_iff, hUaut, ?_, hUtr, hUhead, ?_, hzNone, ?_⟩
  · dsimp only
    have : ((U ⊓ fixKer (.node cs)).subgroupOf U).Normal := by
      rw [← fixKer_eq_of_leaves_iff hleaves_iff]
      exact fixKer_subgroupOf_normal hUaut
    exact inPStar_quot_congr rfl hPStar
  · rw [hpot_built_node, hpot_node]
    simpa [treePotentialList] using hUpot
  · intro z hz
    have hzSpec := hzSome z hz
    have hD_eq : Nat.log 2 (treePotentialList A cs) - Nat.log 2 (treePotentialList U built * treePotentialList U []) =
        potLog A (.node cs) - potLog U (.node built) := by
      simp [potLog, hpot_node, hpot_built_node, treePotentialList]
    rw [hD_eq] at hzSpec
    exact hzSpec

end CaseISpec

end GaloisGroups.E2E.Primitive

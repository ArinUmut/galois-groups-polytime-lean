import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.PolySliceLift
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.TWHC
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupLift
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1CompRecogA
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1CompRecog
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Primality
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1SliceEquivar

set_option autoImplicit false

/-!
# Polynomial-Time `PA-F1` Branch (`PhaseB_PA_Cameron_F1/F1Branch.lean`)

End-to-end `PA-F1` branch parameterized by `(ops : PAWreathLiftOps) (stage : RootStageProg)
(nf : NFSubProg)` (matching `PhaseA_TW_HC_CD.PolySliceLift` and `PhaseB_PA_Classical.SetupLift`).

- `paF1CandLiftP`: recognizes a large-component `PA-F1` slice via `paF1CompRecogP`, aligns
  all `cand.l` slices computably via `f1AlignAndGens?`, computes the top action on `cand.l`
  via `paTopGalP`, and lifts generators for `GalLab f ℓ` via `paQuotientLiftP` (`baseCap = 2`,
  `capExp = 2`).
- `paF1BranchProgWith`: handles small components (`|H₀| ≤ m^8`) via `polySliceLiftP 8 2` and
  large `F1` components (`m^8 < |H₀|`) via `coarsenCartCandsP` + `paF1CandLiftP`.
- `paF1BranchProgWith_isPABranchAlg`: soundness, completeness for `IsPAF1Comp`, and uniform
  `PolyB` oracle cost.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical
open scoped Polynomial

private lemma permCongrHom_apply {α β : Type*} (e : α ≃ β) (σ : Perm α) :
    permCongrHom e σ = e.permCongr σ := rfl

private lemma perm_inv_apply {α : Type*} (p : Perm α) (x : α) : p⁻¹ (p x) = x := by
  rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]

private lemma perm_apply_inv {α : Type*} (p : Perm α) (x : α) : p (p⁻¹ x) = x := by
  rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]

private lemma permCongr_symm_apply' {α β : Type*} (e : α ≃ β) (p : Perm α) (x : β) :
    (e.permCongr p).symm x = e (p.symm (e.symm x)) := rfl

private lemma coordVecEquiv_wrToPerm_apply {n : ℕ} (cand : CartProdCand n) (w : Wr cand.m cand.l)
    (u : Fin n) : cand.coordVecEquiv (cand.wrToPerm w u) = vecAct w (cand.coordVecEquiv u) :=
  funext fun i => cand.coord_wrToPerm w u i

/-! ### 1. Computable slice alignment and alternating generator construction -/

private def permOfFun? (m : ℕ) (f g : Fin m → Fin m) : Option (Perm (Fin m)) :=
  if hL : (List.finRange m).all (fun x => g (f x) == x) then
    if hR : (List.finRange m).all (fun y => f (g y) == y) then
      some
        { toFun := f
          invFun := g
          left_inv := fun x => beq_iff_eq.1 (List.all_eq_true.1 hL x (List.mem_finRange x))
          right_inv := fun y => beq_iff_eq.1 (List.all_eq_true.1 hR y (List.mem_finRange y)) }
    else none
  else none

private def relEq {d : ℕ} (R₁ R₂ : Fin d → Fin d → Bool) : Bool :=
  (List.finRange d).all fun u => (List.finRange d).all fun v => R₁ u v == R₂ u v

private lemma relEq_eq_true {d : ℕ} {R₁ R₂ : Fin d → Fin d → Bool} :
    relEq R₁ R₂ = true ↔ R₁ = R₂ := by
  simp only [relEq, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨fun h => funext fun u => funext fun v => h u v, fun h => h ▸ fun _ _ => rfl⟩

private def f1AlignSlice? {n : ℕ} {cand : CartProdCand n} (fc : F1CompData n cand)
    (c : Fin cand.l) : Option (Perm (Fin cand.m)) :=
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  let f : Fin cand.m → Fin cand.m := fun x =>
    ((List.finRange cand.m).find? fun x' => relEq (fc.rel c₀ x') (fc.rel c x)).getD x
  let g : Fin cand.m → Fin cand.m := fun x' =>
    ((List.finRange cand.m).find? fun x => relEq (fc.rel c x) (fc.rel c₀ x')).getD x'
  if (List.finRange cand.m).all (fun x => relEq (fc.rel c₀ (f x)) (fc.rel c x)) then
    permOfFun? cand.m f g
  else none

private def f1LiftAltGen? {n : ℕ} {cand : CartProdCand n} (fc : F1CompData n cand)
    (τ : Perm (Fin (fc.a_p * fc.b_p))) : Option (Perm (Fin cand.m)) :=
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  let f : Fin cand.m → Fin cand.m := fun x =>
    ((List.finRange cand.m).find? fun x' =>
      relEq (fc.rel c₀ x') (fun u v => fc.rel c₀ x (τ⁻¹ u) (τ⁻¹ v))).getD x
  let g : Fin cand.m → Fin cand.m := fun x =>
    ((List.finRange cand.m).find? fun x' =>
      relEq (fc.rel c₀ x') (fun u v => fc.rel c₀ x (τ u) (τ v))).getD x
  if (List.finRange cand.m).all (fun x =>
      relEq (fc.rel c₀ (f x)) (fun u v => fc.rel c₀ x (τ⁻¹ u) (τ⁻¹ v))) then
    permOfFun? cand.m f g
  else none

/-- Align all slices `c : Fin cand.l` to slice `c₀` and lift alternating generators `dswapGens d`. -/
def f1AlignAndGens? {n : ℕ} {cand : CartProdCand n} (fc : F1CompData n cand) :
    Option ((Fin cand.l → Perm (Fin cand.m)) × List (Perm (Fin cand.m))) := do
  let alignList ← (List.finRange cand.l).mapM (f1AlignSlice? fc)
  if hlen : alignList.length = cand.l then
    let coordAlign : Fin cand.l → Perm (Fin cand.m) := fun c => alignList[c.1]'(by omega)
    let baseGens ← (giantGens (fc.a_p * fc.b_p) false).mapM (f1LiftAltGen? fc)
    pure (coordAlign, baseGens)
  else none

/-- Lift a single `PA-F1` Cartesian candidate with large coordinate component (`cand.m ^ 8 < |H₀|`). -/
def paF1CandLiftP (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  match ← paF1CompRecogP f a cand with
  | none => pure none
  | some fc =>
  let d := fc.a_p * fc.b_p
  if !(2 ^ cand.l ≤ f.natDegree && 4 ^ d < cand.m ^ 4 && d ^ 4 ≤ f.natDegree ^ 2 &&
      2 ≤ f.natDegree ^ 2) then
    pure none
  else
  match f1AlignAndGens? fc with
  | none => pure none
  | some (coordAlign, baseGens) =>
  match ← paTopGalP ops stage nf f a cand fc.st.tower with
  | none => pure none
  | some topGens =>
  paQuotientLiftP ops stage nf f a cand fc.st.tower coordAlign topGens baseGens 2 2

/-- Parameterized `PA-F1` branch program (`|H₀| ≤ m^8` via `polySliceLiftP 8 2`,
`m^8 < |H₀|` via `paF1CandLiftP`). -/
def paF1BranchProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  match ← polySliceLiftP ops stage nf 8 2 f a with
  | some gens => pure (some gens)
  | none =>
  let cands ← coarsenCartCandsP f a 2
  firstSomeM (paF1CandLiftP ops stage nf f a) cands

/-- Concrete `PA-F1` branch program instantiated with `paWreathLiftOps` (`WreathLift`). -/
def paF1BranchProg (stage : RootStageProg) (nf : NFSubProg) : BranchProg :=
  paF1BranchProgWith paWreathLiftOps stage nf

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.permOfFun?
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1AlignSlice?
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1LiftAltGen?
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.f1AlignAndGens?
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1CandLiftP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProgWith
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1BranchProg

/-! ### 2. Alignment soundness/completeness and `PA-Case2` bridge -/

section AlignmentBridge

private lemma mapM_eq_some_get {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (out : List β), l.mapM f = some out →
      out.length = l.length ∧ ∀ (i : Fin l.length) (h : i.1 < out.length), f (l[i.1]'i.2) = some (out[i.1]'h)
  | [], out, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨rfl, fun i => Fin.elim0 i⟩
  | a :: l, out, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, out', hout', rfl⟩ := h; obtain ⟨hlen, hget⟩ := mapM_eq_some_get f l out' hout'
    refine ⟨by simp [hlen], fun i hi => ?_⟩
    cases i using Fin.cases with
    | zero => simpa using hb
    | succ j => simpa using hget j (by simpa using hi)
private lemma mapM_eq_some_forall {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (out : List β), l.mapM f = some out →
      out.length = l.length ∧ ∀ a ∈ l, ∃ b ∈ out, f a = some b
  | [], out, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ ha => by cases ha⟩
  | a :: l, out, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, out', hout', rfl⟩ := h; obtain ⟨hlen, hforall⟩ := mapM_eq_some_forall f l out' hout'
    refine ⟨by simp [hlen], fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨b, List.mem_cons.2 (Or.inl rfl), hb⟩
    · obtain ⟨b', hb', hfb⟩ := hforall x hx; exact ⟨b', List.mem_cons.2 (Or.inr hb'), hfb⟩
private lemma mapM_some_of_forall {α β : Type*} (f : α → Option β) :
    ∀ (l : List α), (∀ a ∈ l, ∃ b, f a = some b) → ∃ out, l.mapM f = some out
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := h a (List.mem_cons.2 (Or.inl rfl))
    obtain ⟨out, hout⟩ := mapM_some_of_forall f l (fun x hx => h x (List.mem_cons.2 (Or.inr hx)))
    exact ⟨b :: out, by simp [List.mapM_cons, hb, hout]⟩
private lemma length_dswapGens_le (d : ℕ) : (dswapGens d).length ≤ d ^ 4 := by
  have hs : (swapGens d).length ≤ d * d := by
    unfold swapGens; rw [List.length_flatMap]; refine (List.sum_le_length_nsmul _ d ?_).trans ?_
    · intro x hx; obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
      rw [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    · simp
  unfold dswapGens
  rw [List.length_flatMap]
  have hd : (List.map (fun s => (List.map (fun x => s * x) (swapGens d)).length) (swapGens d)).sum ≤
      (swapGens d).length * (swapGens d).length := by
    refine (List.sum_le_length_nsmul _ (swapGens d).length ?_).trans ?_
    · intro x hx; obtain ⟨s, -, rfl⟩ := List.mem_map.1 hx; rw [List.length_map]
    · simp
  calc (List.map (fun s => (List.map (fun x => s * x) (swapGens d)).length) (swapGens d)).sum
    _ ≤ (swapGens d).length * (swapGens d).length := hd
    _ ≤ (d * d) * (d * d) := Nat.mul_le_mul hs hs
    _ = d ^ 4 := by ring

private lemma permOfFun?_eq_some {m : ℕ} {f g : Fin m → Fin m} {π : Perm (Fin m)}
    (h : permOfFun? m f g = some π) : ⇑π = f := by
  unfold permOfFun? at h
  split at h
  · split at h
    · have hπ := Option.some.inj h; subst hπ; rfl
    · cases h
  · cases h

private lemma f1AlignSlice?_sound {n : ℕ} {cand : CartProdCand n} (fc : F1CompData n cand)
    (c : Fin cand.l) {π : Perm (Fin cand.m)} (h : f1AlignSlice? fc c = some π) :
    ∀ x : Fin cand.m, fc.rel ⟨0, by have := cand.hl; omega⟩ (π x) = fc.rel c x := by
  unfold f1AlignSlice? at h; dsimp only at h
  split at h
  · next hall =>
    rw [permOfFun?_eq_some h]
    intro x; exact relEq_eq_true.1 (List.all_eq_true.1 hall x (List.mem_finRange x))
  · cases h

private lemma f1LiftAltGen?_sound {n : ℕ} {cand : CartProdCand n} (fc : F1CompData n cand)
    (τ : Perm (Fin (fc.a_p * fc.b_p))) {π : Perm (Fin cand.m)}
    (h : f1LiftAltGen? fc τ = some π) :
    ∀ x u v, fc.rel ⟨0, by have := cand.hl; omega⟩ (π x) u v =
      fc.rel ⟨0, by have := cand.hl; omega⟩ x (τ⁻¹ u) (τ⁻¹ v) := by
  unfold f1LiftAltGen? at h; dsimp only at h
  split at h
  · next hall =>
    rw [permOfFun?_eq_some h]
    intro x u v
    exact congrFun (congrFun (relEq_eq_true.1 (List.all_eq_true.1 hall x (List.mem_finRange x))) u) v
  · cases h

private lemma f1AlignAndGens?_sound {f : ℤ[X]} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {fc : F1CompData f.natDegree cand}
    (hrel : F1RelSound f ℓ cand fc)
    {coordAlign : Fin cand.l → Perm (Fin cand.m)} {baseGens : List (Perm (Fin cand.m))}
    (halign : f1AlignAndGens? fc = some (coordAlign, baseGens)) :
    let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    let hcard := hrel.choose
    let heq := hrel.choose_spec.choose
    let hnd := hrel.choose_spec.choose_spec.choose
    let e₀ := f1RelToEquiv fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀)
    (∀ c x, fc.rel c₀ (coordAlign c x) = fc.rel c x) ∧
    genGroup baseGens =
      ((alternatingGroup (Fin (fc.a_p * fc.b_p))).map (partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p))).map
        (permCongrHom e₀.symm).toMonoidHom ∧
    baseGens.length = (giantGens (fc.a_p * fc.b_p) false).length := by
  classical
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  obtain ⟨hcard, heq, hnd, -, -⟩ := hrel
  let e₀ := f1RelToEquiv fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀)
  unfold f1AlignAndGens? at halign
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at halign
  obtain ⟨alignList, hmapA, hrest⟩ := halign
  split_ifs at hrest with hlenA
  obtain ⟨baseGens', hmapB, hpair⟩ := Option.bind_eq_some_iff.1 hrest
  have hp := Option.some.inj hpair
  have hc_eq : coordAlign = fun c => alignList[c.1]'(by omega) := congrArg Prod.fst hp |>.symm
  have hb_eq : baseGens = baseGens' := congrArg Prod.snd hp |>.symm
  subst hc_eq hb_eq
  obtain ⟨hlenA', hgetA⟩ := mapM_eq_some_get (f1AlignSlice? fc) (List.finRange cand.l) alignList hmapA
  obtain ⟨hlenB, hforallB⟩ := mapM_eq_some_forall (f1LiftAltGen? fc) (giantGens (fc.a_p * fc.b_p) false) baseGens hmapB
  have hrel_align : ∀ c x, fc.rel c₀ ((alignList[c.1]'(by omega)) x) = fc.rel c x := fun c x => by
    have hgc := hgetA ⟨c.1, by simp [c.2]⟩ (by omega)
    have hfin : (List.finRange cand.l)[c.1]'(by simp [c.2]) = c := by simp
    rw [hfin] at hgc
    exact f1AlignSlice?_sound fc c hgc x
  have hlhs_eq : ∀ τ (g : Perm (Fin cand.m)), f1LiftAltGen? fc τ = some g →
      g = permCongrHom e₀.symm (partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p) τ) := by
    intro τ g hg
    have hrel_τ := f1LiftAltGen?_sound fc τ hg
    apply Equiv.ext; intro x
    apply e₀.injective
    rw [permCongrHom_apply, Equiv.permCongr_apply, e₀.apply_symm_apply]
    apply equivar_same_of_rel (by have := fc.ha; omega : 1 ≤ fc.a_p)
    intro j₁ j₂
    have h1 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) (g x) j₁ j₂
    have h2 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x (τ⁻¹ j₁) (τ⁻¹ j₂)
    change (∃ S ∈ (e₀ (g x)).1, j₁ ∈ S ∧ j₂ ∈ S) ↔ (∃ S ∈ (partAct τ (e₀ x)).1, j₁ ∈ S ∧ j₂ ∈ S)
    rw [h1, hrel_τ x j₁ j₂]; simp_rw [partAct_swap_mem_iff]
    constructor
    · intro hτ
      obtain ⟨B, hB, hj1, hj2⟩ := h2.2 hτ
      refine ⟨B.map τ.toEmbedding, ⟨B, hB, rfl⟩, Finset.mem_map.2 ⟨τ⁻¹ j₁, hj1, by simp⟩,
        Finset.mem_map.2 ⟨τ⁻¹ j₂, hj2, by simp⟩⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, hj1, hj2⟩
      obtain ⟨u', hu', hu'eq⟩ := Finset.mem_map.1 hj1
      obtain ⟨v', hv', hv'eq⟩ := Finset.mem_map.1 hj2
      exact h2.1 ⟨B, hB, (τ.eq_symm_apply.2 hu'eq) ▸ hu', (τ.eq_symm_apply.2 hv'eq) ▸ hv'⟩
  have hmem_iff : ∀ g, g ∈ baseGens ↔ ∃ τ ∈ giantGens (fc.a_p * fc.b_p) false,
      g = permCongrHom e₀.symm (partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p) τ) := by
    intro g; constructor
    · intro hg
      obtain ⟨k, hk, hgk⟩ := List.mem_iff_getElem.1 hg
      have hfk := (mapM_eq_some_get (f1LiftAltGen? fc) (giantGens (fc.a_p * fc.b_p) false) baseGens hmapB).2
        ⟨k, by omega⟩ (by omega)
      have heq_get : baseGens[k]'(by omega) = g := hgk
      rw [heq_get] at hfk
      exact ⟨(giantGens (fc.a_p * fc.b_p) false)[k]'(by omega), List.getElem_mem _, hlhs_eq _ g hfk⟩
    · rintro ⟨τ, hτ, rfl⟩
      obtain ⟨g', hg', hfg'⟩ := hforallB τ hτ
      rwa [hlhs_eq τ g' hfg'] at hg'
  refine ⟨hrel_align, ?_, hlenB⟩
  apply le_antisymm
  · rw [genGroup, Subgroup.closure_le]
    intro g hg
    obtain ⟨τ, hτ, rfl⟩ := (hmem_iff g).1 hg
    refine Subgroup.mem_map.2 ⟨partActHom _ _ _ τ, Subgroup.mem_map.2 ⟨τ, ?_, rfl⟩, rfl⟩
    rw [← closure_dswapGens]
    exact Subgroup.subset_closure hτ
  · rintro _ ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    rw [← closure_dswapGens] at hσ
    induction hσ using Subgroup.closure_induction with
    | mem τ hτ => exact Subgroup.subset_closure ((hmem_iff _).2 ⟨τ, hτ, rfl⟩)
    | one => rw [map_one, map_one]; exact Subgroup.one_mem _
    | mul x y _ _ ihx ihy => rw [map_mul, map_mul]; exact Subgroup.mul_mem _ ihx ihy
    | inv x _ ihx => rw [map_inv, map_inv]; exact Subgroup.inv_mem _ ihx

private lemma f1AlignAndGens?_complete {f : ℤ[X]} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {fc : F1CompData f.natDegree cand}
    (hrel : F1RelSound f ℓ cand fc) :
    ∃ coordAlign baseGens, f1AlignAndGens? fc = some (coordAlign, baseGens) := by
  classical
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  obtain ⟨hcard, heq, hnd, -, -⟩ := hrel
  let e₀ := f1RelToEquiv fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀)
  have hall_align : ∀ c ∈ List.finRange cand.l, ∃ π, f1AlignSlice? fc c = some π := fun c _ => by
    let ec := f1RelToEquiv fc.ha fc.hb hcard (fc.rel c) (heq c) (hnd c)
    have hrel_c : ∀ x : Fin cand.m, fc.rel c₀ (e₀.symm (ec x)) = fc.rel c x := fun x => by
      ext u v
      have h1 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) (e₀.symm (ec x)) u v
      have h2 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c) (heq c) (hnd c) x u v
      rw [e₀.apply_symm_apply] at h1
      exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
    have hrel_c' : ∀ x' : Fin cand.m, fc.rel c (ec.symm (e₀ x')) = fc.rel c₀ x' := fun x' => by
      ext u v
      have h1 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c) (heq c) (hnd c) (ec.symm (e₀ x')) u v
      have h2 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x' u v
      rw [ec.apply_symm_apply] at h1
      exact Bool.eq_iff_iff.2 (h1.symm.trans h2)
    have hfind_f : ∀ x : Fin cand.m,
        ((List.finRange cand.m).find? fun x' => relEq (fc.rel c₀ x') (fc.rel c x)).getD x = e₀.symm (ec x) := fun x => by
      have hex : ∃ x' ∈ List.finRange cand.m, relEq (fc.rel c₀ x') (fc.rel c x) = true :=
        ⟨e₀.symm (ec x), List.mem_finRange _, relEq_eq_true.2 (hrel_c x)⟩
      obtain ⟨x', hx'f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
      rw [hx'f, Option.getD_some]
      have hrel'b : _ = true := List.find?_some hx'f
      have hrel' := relEq_eq_true.1 hrel'b
      exact e₀.injective (by
        rw [e₀.apply_symm_apply]
        apply equivar_same_of_rel (by have := fc.ha; omega : 1 ≤ fc.a_p)
        intro u v
        rw [f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x' u v, hrel',
          f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c) (heq c) (hnd c) x u v])
    have hfind_g : ∀ x' : Fin cand.m,
        ((List.finRange cand.m).find? fun x => relEq (fc.rel c x) (fc.rel c₀ x')).getD x' = ec.symm (e₀ x') := fun x' => by
      have hex : ∃ x ∈ List.finRange cand.m, relEq (fc.rel c x) (fc.rel c₀ x') = true :=
        ⟨ec.symm (e₀ x'), List.mem_finRange _, relEq_eq_true.2 (hrel_c' x')⟩
      obtain ⟨x, hxf⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
      rw [hxf, Option.getD_some]
      have hrel'b : _ = true := List.find?_some hxf
      have hrel' := relEq_eq_true.1 hrel'b
      exact ec.injective (by
        rw [ec.apply_symm_apply]
        apply equivar_same_of_rel (by have := fc.ha; omega : 1 ≤ fc.a_p)
        intro u v
        rw [f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c) (heq c) (hnd c) x u v, hrel',
          f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x' u v])
    have hall_ok : (List.finRange cand.m).all (fun x => relEq (fc.rel c₀
        (((List.finRange cand.m).find? fun x' => relEq (fc.rel c₀ x') (fc.rel c x)).getD x)) (fc.rel c x)) = true :=
      List.all_eq_true.2 fun x _ => by rw [hfind_f x]; exact relEq_eq_true.2 (hrel_c x)
    have hL : (List.finRange cand.m).all (fun x =>
        (((List.finRange cand.m).find? fun x' => relEq (fc.rel c x') (fc.rel c₀
          (((List.finRange cand.m).find? fun x'' => relEq (fc.rel c₀ x'') (fc.rel c x)).getD x))).getD
            (((List.finRange cand.m).find? fun x'' => relEq (fc.rel c₀ x'') (fc.rel c x)).getD x)) == x) = true :=
      List.all_eq_true.2 fun x _ => by rw [hfind_f x, hfind_g _, e₀.apply_symm_apply, ec.symm_apply_apply]; simp
    have hR : (List.finRange cand.m).all (fun y =>
        (((List.finRange cand.m).find? fun x' => relEq (fc.rel c₀ x') (fc.rel c
          (((List.finRange cand.m).find? fun x'' => relEq (fc.rel c x'') (fc.rel c₀ y)).getD y))).getD
            (((List.finRange cand.m).find? fun x'' => relEq (fc.rel c x'') (fc.rel c₀ y)).getD y)) == y) = true :=
      List.all_eq_true.2 fun y _ => by rw [hfind_g y, hfind_f _, ec.apply_symm_apply, e₀.symm_apply_apply]; simp
    refine ⟨_, by unfold f1AlignSlice?; dsimp only; rw [ite_eq_left hall_ok]; unfold permOfFun?; rw [dite_eq_left hL, dite_eq_left hR]⟩
  have hall_gens : ∀ τ ∈ giantGens (fc.a_p * fc.b_p) false, ∃ π, f1LiftAltGen? fc τ = some π := fun τ _ => by
    have hrel_τ : ∀ (σ : Perm (Fin (fc.a_p * fc.b_p))) (x : Fin cand.m),
        fc.rel c₀ (e₀.symm (partAct σ (e₀ x))) = fun u v => fc.rel c₀ x (σ⁻¹ u) (σ⁻¹ v) := fun σ x => by
      ext u v
      have h1 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) (e₀.symm (partAct σ (e₀ x))) u v
      have h2 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x (σ⁻¹ u) (σ⁻¹ v)
      rw [e₀.apply_symm_apply] at h1; simp_rw [partAct_swap_mem_iff] at h1
      refine Bool.eq_iff_iff.2 ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨_, ⟨B, hB, rfl⟩, hu, hv⟩ := h1.2 h
        obtain ⟨u', hu', hu'e⟩ := Finset.mem_map.1 hu
        obtain ⟨v', hv', hv'e⟩ := Finset.mem_map.1 hv
        exact h2.1 ⟨B, hB, σ.eq_symm_apply.2 hu'e ▸ hu', σ.eq_symm_apply.2 hv'e ▸ hv'⟩
      · obtain ⟨B, hB, hu, hv⟩ := h2.2 h
        exact h1.1 ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩,
          Finset.mem_map.2 ⟨σ⁻¹ u, hu, by simp⟩, Finset.mem_map.2 ⟨σ⁻¹ v, hv, by simp⟩⟩
    have hfind : ∀ (σ : Perm (Fin (fc.a_p * fc.b_p))) (x : Fin cand.m),
        ((List.finRange cand.m).find? fun x' =>
          relEq (fc.rel c₀ x') (fun u v => fc.rel c₀ x (σ⁻¹ u) (σ⁻¹ v))).getD x = e₀.symm (partAct σ (e₀ x)) := fun σ x => by
      have hex : ∃ x' ∈ List.finRange cand.m,
          relEq (fc.rel c₀ x') (fun u v => fc.rel c₀ x (σ⁻¹ u) (σ⁻¹ v)) = true :=
        ⟨e₀.symm (partAct σ (e₀ x)), List.mem_finRange _, relEq_eq_true.2 (hrel_τ σ x)⟩
      obtain ⟨x', hx'f⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 hex)
      rw [hx'f, Option.getD_some]
      have hrel'b : _ = true := List.find?_some hx'f
      have hrel' := relEq_eq_true.1 hrel'b
      exact e₀.injective (by
        rw [e₀.apply_symm_apply]
        apply equivar_same_of_rel (by have := fc.ha; omega : 1 ≤ fc.a_p)
        intro u v
        rw [f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x' u v, hrel']
        simp_rw [partAct_swap_mem_iff]
        have h2 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x (σ⁻¹ u) (σ⁻¹ v)
        constructor
        · intro h
          obtain ⟨B, hB, hu, hv⟩ := h2.2 h
          exact ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩,
            Finset.mem_map.2 ⟨σ⁻¹ u, hu, by simp⟩, Finset.mem_map.2 ⟨σ⁻¹ v, hv, by simp⟩⟩
        · rintro ⟨_, ⟨B, hB, rfl⟩, hu, hv⟩
          obtain ⟨u', hu', hu'e⟩ := Finset.mem_map.1 hu
          obtain ⟨v', hv', hv'e⟩ := Finset.mem_map.1 hv
          exact h2.1 ⟨B, hB, (σ.eq_symm_apply.2 hu'e) ▸ hu', (σ.eq_symm_apply.2 hv'e) ▸ hv'⟩)
    have hall_ok : (List.finRange cand.m).all (fun x => relEq (fc.rel c₀
        (((List.finRange cand.m).find? fun x' =>
          relEq (fc.rel c₀ x') (fun u v => fc.rel c₀ x (τ⁻¹ u) (τ⁻¹ v))).getD x))
        (fun u v => fc.rel c₀ x (τ⁻¹ u) (τ⁻¹ v))) = true :=
      List.all_eq_true.2 fun x _ => by rw [hfind τ x]; exact relEq_eq_true.2 (hrel_τ τ x)
    have hL : (List.finRange cand.m).all (fun x =>
        (((List.finRange cand.m).find? fun x' => relEq (fc.rel c₀ x') (fun u v =>
          fc.rel c₀ (((List.finRange cand.m).find? fun x'' =>
            relEq (fc.rel c₀ x'') (fun u v => fc.rel c₀ x (τ⁻¹ u) (τ⁻¹ v))).getD x)
            (τ u) (τ v))).getD
            (((List.finRange cand.m).find? fun x'' =>
              relEq (fc.rel c₀ x'') (fun u v => fc.rel c₀ x (τ⁻¹ u) (τ⁻¹ v))).getD x)) == x) = true :=
      List.all_eq_true.2 fun x _ => by
        rw [hfind τ x]
        have h' := hfind τ⁻¹ (e₀.symm (partAct τ (e₀ x)))
        simp only [inv_inv] at h'
        rw [h', e₀.apply_symm_apply]
        have heq_act : partAct τ⁻¹ (partAct τ (e₀ x)) = e₀ x := by
          change partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p) τ⁻¹
            (partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p) τ (e₀ x)) = e₀ x
          rw [← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl
        rw [heq_act, e₀.symm_apply_apply]; simp
    have hR : (List.finRange cand.m).all (fun y =>
        (((List.finRange cand.m).find? fun x' => relEq (fc.rel c₀ x') (fun u v =>
          fc.rel c₀ (((List.finRange cand.m).find? fun x'' =>
            relEq (fc.rel c₀ x'') (fun u v => fc.rel c₀ y (τ u) (τ v))).getD y)
            (τ⁻¹ u) (τ⁻¹ v))).getD
            (((List.finRange cand.m).find? fun x'' =>
              relEq (fc.rel c₀ x'') (fun u v => fc.rel c₀ y (τ u) (τ v))).getD y)) == y) = true :=
      List.all_eq_true.2 fun y _ => by
        have h' := hfind τ⁻¹ y
        simp only [inv_inv] at h'
        rw [h', hfind τ (e₀.symm (partAct τ⁻¹ (e₀ y))), e₀.apply_symm_apply]
        have heq_act : partAct τ (partAct τ⁻¹ (e₀ y)) = e₀ y := by
          change partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p) τ
            (partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p) τ⁻¹ (e₀ y)) = e₀ y
          rw [← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
        rw [heq_act, e₀.symm_apply_apply]; simp
    refine ⟨_, by unfold f1LiftAltGen?; dsimp only; rw [ite_eq_left hall_ok]; unfold permOfFun?; rw [dite_eq_left hL, dite_eq_left hR]⟩
  obtain ⟨alignList, hmapA⟩ := mapM_some_of_forall (f1AlignSlice? fc) (List.finRange cand.l) hall_align
  obtain ⟨baseGens, hmapB⟩ := mapM_some_of_forall (f1LiftAltGen? fc) (giantGens (fc.a_p * fc.b_p) false) hall_gens
  have hlenA : alignList.length = cand.l := by
    rw [(mapM_eq_some_get _ _ _ hmapA).1, List.length_finRange]
  exact ⟨fun c => alignList[c.1]'(by omega), baseGens, by
    unfold f1AlignAndGens?
    simp only [Option.bind_eq_bind, hmapA, Option.bind_some, hlenA, dite_eq_left hlenA, hmapB]
    rfl⟩

private lemma paAlignedWrHom_rightHom_eq {n : ℕ} (cand : CartProdCand n)
    (G : Subgroup (Perm (Fin n))) (coordAlign : Fin cand.l → Perm (Fin cand.m)) :
    (G.comap (paAlignedWrHom cand coordAlign)).map SemidirectProduct.rightHom =
      (G.comap cand.wrToPerm).map SemidirectProduct.rightHom := by
  have heq_al : ∀ (w : Wr cand.m cand.l),
      paAlignedWrHom cand coordAlign w =
        cand.wrToPerm ⟨fun i => (coordAlign i)⁻¹ * w.left i * coordAlign (w.right⁻¹ i), w.right⟩ := by
    intro w; apply Equiv.ext; intro u; apply cand.coordVecEquiv.injective; funext i
    simp [paAlignedWrHom, CartProdCand.wrToPerm, permCongrHom_apply, Equiv.permCongr_apply,
      vecHom_apply, vecAct, Equiv.piCongrRight_apply, Perm.mul_apply, perm_inv_apply, perm_apply_inv]
  have heq_wr : ∀ (w : Wr cand.m cand.l),
      cand.wrToPerm w =
        paAlignedWrHom cand coordAlign ⟨fun i => coordAlign i * w.left i * (coordAlign (w.right⁻¹ i))⁻¹, w.right⟩ := by
    intro w; apply Equiv.ext; intro u; apply cand.coordVecEquiv.injective; funext i
    simp [paAlignedWrHom, CartProdCand.wrToPerm, permCongrHom_apply, Equiv.permCongr_apply,
      vecHom_apply, vecAct, Equiv.piCongrRight_apply, Perm.mul_apply, perm_inv_apply, perm_apply_inv]
  ext τ; constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨fun i => (coordAlign i)⁻¹ * w.left i * coordAlign (w.right⁻¹ i), w.right⟩, ?_, rfl⟩
    change cand.wrToPerm _ ∈ G; rwa [← heq_al]
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨fun i => coordAlign i * w.left i * (coordAlign (w.right⁻¹ i))⁻¹, w.right⟩, ?_, rfl⟩
    change paAlignedWrHom cand coordAlign _ ∈ G; rwa [← heq_wr]

private lemma prodCompGroup_map_piCongrRight {α β : Type*} {l : ℕ}
    (G : Subgroup (Perm (Fin l → α))) (e : α ≃ β) (c : Fin l) :
    prodCompGroup (G.map (permCongrHom (Equiv.piCongrRight fun _ => e)).toMonoidHom) c =
      (prodCompGroup G c).map (permCongrHom e).toMonoidHom := by
  ext s; constructor
  · rintro ⟨_, ⟨g, hgG, rfl⟩, τ, σ, hact, hτ, rfl⟩
    refine ⟨permCongrHom e.symm (σ c), ⟨g, hgG, τ, fun i => permCongrHom e.symm (σ i), fun z i => ?_, hτ, rfl⟩,
      by apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]⟩
    have h := hact (fun j => e (z j)) i
    change e (g ((Equiv.piCongrRight fun _ => e).symm (fun j => e (z j))) (τ i)) = σ i (e (z i)) at h
    have hz_id : (Equiv.piCongrRight fun _ => e).symm (fun j => e (z j)) = z := by
      funext j; simp [Equiv.piCongrRight_symm_apply]
    rw [hz_id] at h
    dsimp only
    rw [permCongrHom_apply, Equiv.permCongr_apply, ← Equiv.symm_apply_eq]; exact h
  · rintro ⟨h, ⟨g, hgG, τ, σ, hact, hτ, rfl⟩, rfl⟩
    refine ⟨permCongrHom (Equiv.piCongrRight fun _ => e) g, Subgroup.mem_map.2 ⟨g, hgG, rfl⟩,
      τ, fun i => permCongrHom e (σ i), fun z i => ?_, hτ, rfl⟩
    change e (g ((Equiv.piCongrRight fun _ => e).symm z) (τ i)) = e (σ i (e.symm (z i)))
    exact congrArg e (hact (fun j => e.symm (z j)) i)

private lemma coordCompGroup_conj_of_wr_right {n : ℕ} (cand : CartProdCand n)
    {G : Subgroup (Perm (Fin n))} (w : Wr cand.m cand.l) (hw : cand.wrToPerm w ∈ G)
    (c₀ c : Fin cand.l) (hwc : w.right c₀ = c) :
    CartProdCore.coordCompGroup cand G c = (CartProdCore.coordCompGroup cand G c₀).map (permCongrHom (w.left c)).toMonoidHom := by
  ext h; constructor
  · intro hh
    obtain ⟨u, huG, huc, rfl⟩ := (mem_coordCompGroup cand G c h).1 hh
    let v := w⁻¹ * u * w
    have hvG : cand.wrToPerm v ∈ G := by
      rw [map_mul, map_mul, map_inv]; exact G.mul_mem (G.mul_mem (G.inv_mem hw) huG) hw
    have hvr : v.right c₀ = c₀ := by
      change w.right⁻¹ (u.right (w.right c₀)) = c₀
      rw [hwc, huc]
      calc w.right⁻¹ c = w.right⁻¹ (w.right c₀) := congrArg (fun x => (w.right⁻¹ : Perm (Fin cand.l)) x) hwc.symm
        _ = c₀ := perm_inv_apply _ _
    have hvl : v.left c₀ = (w.left c)⁻¹ * u.left c * w.left c := by
      have hv_act : ∀ x : Fin cand.m, vecAct v (fun _ => x) c₀ = ((w.left c)⁻¹ * u.left c * w.left c) x := by
        intro x
        rw [show v = w⁻¹ * u * w from rfl, vecAct_mul, vecAct_mul]
        have huc' : u.right⁻¹ c = c := by
          calc u.right⁻¹ c = u.right⁻¹ (u.right c) := congrArg (fun x => (u.right⁻¹ : Perm (Fin cand.l)) x) huc.symm
            _ = c := perm_inv_apply _ _
        simp only [vecAct, Wr.inv_right', inv_inv, hwc, Wr.inv_left_apply]
        rw [huc']; simp [Perm.mul_apply]
      ext x
      have h1 : vecAct v (fun _ => x) c₀ = v.left c₀ x := by simp [vecAct]
      rw [← h1, hv_act]
    refine ⟨v.left c₀, (mem_coordCompGroup cand G c₀ _).2 ⟨v, hvG, hvr, rfl⟩, ?_⟩
    change Equiv.permCongr (w.left c) (v.left c₀) = u.left c
    rw [hvl]
    apply Equiv.ext; intro x; simp [Equiv.permCongr_apply, Perm.mul_apply, perm_inv_apply]
  · rintro ⟨h₀, hh0, rfl⟩
    obtain ⟨u, huG, huc, rfl⟩ := (mem_coordCompGroup cand G c₀ h₀).1 hh0
    let v := w * u * w⁻¹
    have hvG : cand.wrToPerm v ∈ G := by
      rw [map_mul, map_mul, map_inv]; exact G.mul_mem (G.mul_mem hw huG) (G.inv_mem hw)
    have hw1 : w.right⁻¹ c = c₀ := by
      calc w.right⁻¹ c = w.right⁻¹ (w.right c₀) := congrArg (fun x => (w.right⁻¹ : Perm (Fin cand.l)) x) hwc.symm
        _ = c₀ := perm_inv_apply _ _
    have hvr : v.right c = c := by
      change w.right (u.right (w.right⁻¹ c)) = c
      rw [hw1, huc, hwc]
    have hvl : v.left c = w.left c * u.left c₀ * (w.left c)⁻¹ := by
      have hv_act : ∀ x : Fin cand.m, vecAct v (fun _ => x) c = (w.left c * u.left c₀ * (w.left c)⁻¹) x := by
        intro x
        rw [show v = w * u * w⁻¹ from rfl, vecAct_mul, vecAct_mul]
        have hu1 : u.right⁻¹ c₀ = c₀ := by
          calc u.right⁻¹ c₀ = u.right⁻¹ (u.right c₀) := congrArg (fun x => (u.right⁻¹ : Perm (Fin cand.l)) x) huc.symm
            _ = c₀ := perm_inv_apply _ _
        simp only [vecAct, hw1, hu1, Wr.inv_left_apply, perm_inv_apply, hwc, Perm.mul_apply]
      ext x
      have h1 : vecAct v (fun _ => x) c = v.left c x := by simp [vecAct]
      rw [← h1, hv_act]
    exact (mem_coordCompGroup cand G c _).2 ⟨v, hvG, hvr, by simpa [permCongrHom_apply, Equiv.permCongr_apply] using hvl⟩

private lemma f1_simple_idx2_unique {m : ℕ} {H S₁ S₂ : Subgroup (Perm (Fin m))}
    (hS1_le : S₁ ≤ H) (hS2_le : S₂ ≤ H) (hS1_norm : (S₁.subgroupOf H).Normal)
    (hS2_simp : IsSimpleGroup S₂) (hcard_le : Nat.card H ≤ 2 * Nat.card S₁)
    (hcard_eq : Nat.card S₁ = Nat.card S₂) (hgt : 2 < Nat.card S₂) : S₁ = S₂ := by
  classical
  have hS1_idx : (S₁.subgroupOf H).index ≤ 2 := by
    have hmul := (S₁.subgroupOf H).card_mul_index
    have hcard_S1 : Nat.card (S₁.subgroupOf H) = Nat.card S₁ := by
      refine Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hS1_le x.2⟩, x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [hcard_S1] at hmul
    have hpos : 0 < Nat.card S₁ := Nat.card_pos
    nlinarith
  let inter : Subgroup S₂ := S₁.comap S₂.subtype
  have hinter_norm : inter.Normal := ⟨fun ⟨x, hx⟩ hx_mem ⟨y, hy⟩ => by
    change y * x * y⁻¹ ∈ S₁
    exact hS1_norm.conj_mem ⟨x, hS2_le hx⟩ hx_mem ⟨y, hS2_le hy⟩⟩
  haveI : inter.Normal := hinter_norm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal inter with hbot | htop
  · exfalso
    let q : S₂ →* H ⧸ (S₁.subgroupOf H) :=
      (QuotientGroup.mk' (S₁.subgroupOf H)).comp (Subgroup.inclusion hS2_le)
    have hker : q.ker = ⊥ := by
      rw [eq_bot_iff]; intro ⟨x, hx⟩ hx_ker
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hx_ker
      have hx_inter : (⟨x, hx⟩ : S₂) ∈ inter := hx_ker
      rw [hbot, Subgroup.mem_bot] at hx_inter
      exact Subgroup.mem_bot.2 hx_inter
    have hinj := (MonoidHom.ker_eq_bot_iff q).1 hker
    have hcard_q := Nat.card_le_card_of_injective q hinj
    rw [Subgroup.index_eq_card] at hS1_idx
    have hq_le : Nat.card S₂ ≤ 2 := hcard_q.trans hS1_idx
    omega
  · have hS2_le_S1 : S₂ ≤ S₁ := fun x hx => by
      have hx' : (⟨x, hx⟩ : S₂) ∈ inter := htop.symm ▸ Subgroup.mem_top _
      exact hx'
    haveI : Fintype S₁ := Fintype.ofFinite S₁
    haveI : Fintype S₂ := Fintype.ofFinite S₂
    exact (Subgroup.eq_of_le_of_card_ge hS2_le_S1 hcard_eq.le).symm

private lemma f1_case2_hyp_of_relSound {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hPrimLit : PrimitiveLiterature) {stage : RootStageProg}
    {nf : NFSubProg} {ops : PAWreathLiftOps} (hops : PAWreathLiftCorrectSpec O stage nf ops)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {fc : F1CompData f.natDegree cand}
    (hrun_rec : (paF1CompRecogP f a cand).run O = some fc)
    (hrel : F1RelSound f ℓ cand fc)
    {coordAlign : Fin cand.l → Perm (Fin cand.m)} {baseGens : List (Perm (Fin cand.m))}
    (halign : f1AlignAndGens? fc = some (coordAlign, baseGens))
    {topGens : List (Perm (Fin cand.l))}
    (hrun_top : (paTopGalP ops stage nf f a cand fc.st.tower).run O = some topGens) :
    PACase2LiftHyp a ℓ fc.st.tower coordAlign topGens baseGens 2 := by
  classical
  obtain ⟨hst, ⟨hd8, -, -⟩, hord, -⟩ := paF1CompRecogP_sound hO hAut hPrimLit hg hprim hle hrun_rec
  obtain ⟨hcard, heq, hnd, hequiv_wr, hle_range, htr_c0⟩ := id hrel
  obtain ⟨hrel_align, hbaseGens_eq, -⟩ := f1AlignAndGens?_sound hrel halign
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  let d := fc.a_p * fc.b_p
  let e₀ := f1RelToEquiv fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀)
  let H₀ := CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀
  have hle_range' : H₀.map (permCongrHom e₀).toMonoidHom ≤ (partActHom fc.a_p fc.b_p d).range := hle_range
  have hprim_cand := (isPrimitiveGal_iff ℓ).1 hprim
  have hprim0 := coord_prim_of_global_prim cand hprim_cand hle c₀
  have htransPart : IsPretransitive (((H₀.map (permCongrHom e₀).toMonoidHom).comap
      (partActHom fc.a_p fc.b_p d)).map (partActHom fc.a_p fc.b_p d)) (Equipartition fc.a_p fc.b_p d) := by
    rw [Subgroup.map_comap_eq_self hle_range']
    exact (isPreprimitive_map_permCongr e₀ hprim0).toIsPretransitive
  have hord_e0 : Nat.card (Equipartition fc.a_p fc.b_p d) ^ 8 <
      Nat.card ((H₀.map (permCongrHom e₀).toMonoidHom).comap (partActHom fc.a_p fc.b_p d) |>.map
        (partActHom fc.a_p fc.b_p d)) := by
    rw [Subgroup.map_comap_eq_self hle_range',
      Subgroup.card_map_of_injective (permCongrHom e₀).injective,
      Nat.card_congr e₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
    exact hord
  obtain ⟨-, hGiant⟩ := f1_giant_cert_of_irred hPrimLit fc.ha fc.hb htr_c0 htransPart hord_e0
  have hAlt_sub : alternatingGroup (Fin d) ≤
      (H₀.map (permCongrHom e₀).toMonoidHom).comap (partActHom fc.a_p fc.b_p d) :=
    fun g hg => hGiant (by simpa [IsGiant] using hg)
  let H_d := (H₀.map (permCongrHom e₀).toMonoidHom).comap (partActHom fc.a_p fc.b_p d)
  have hHd_eq : H_d.map (partActHom fc.a_p fc.b_p d) = H₀.map (permCongrHom e₀).toMonoidHom :=
    Subgroup.map_comap_eq_self hle_range'
  let A_eq : Subgroup (Perm (Equipartition fc.a_p fc.b_p d)) :=
    (alternatingGroup (Fin d)).map (partActHom fc.a_p fc.b_p d)
  let B₀ := genGroup baseGens
  have hB0_eq : B₀ = A_eq.map (permCongrHom e₀.symm).toMonoidHom := hbaseGens_eq
  have hB0_le_H0 : B₀ ≤ H₀ := by
    rw [hB0_eq]
    intro g hg
    obtain ⟨_, ⟨a₀, ha₀, rfl⟩, rfl⟩ := hg
    have ha' : partActHom fc.a_p fc.b_p d a₀ ∈ H₀.map (permCongrHom e₀).toMonoidHom := hAlt_sub ha₀
    obtain ⟨g', hg', hge⟩ := ha'
    have hg'_eq : g' = (permCongrHom e₀.symm).toMonoidHom (partActHom fc.a_p fc.b_p d a₀) :=
      (permCongrHom e₀).injective (by rw [← hge]; apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply])
    exact hg'_eq ▸ hg'
  have hB0_norm_H0 : (B₀.subgroupOf H₀).Normal := ⟨fun ⟨g, hg⟩ hgB ⟨h, hh⟩ => by
    rw [Subgroup.mem_subgroupOf, hB0_eq] at hgB ⊢
    obtain ⟨_, ⟨a₀, ha₀, rfl⟩, haeq⟩ := hgB
    dsimp only at haeq
    obtain ⟨σh, hσh⟩ := hle_range' ⟨h, hh, rfl⟩
    refine ⟨partActHom fc.a_p fc.b_p d (σh * a₀ * σh⁻¹), Subgroup.mem_map.2
      ⟨σh * a₀ * σh⁻¹, (inferInstance : (alternatingGroup (Fin d)).Normal).conj_mem a₀ ha₀ σh, rfl⟩, ?_⟩
    have h1 : permCongrHom e₀ (h * g * h⁻¹) =
        partActHom fc.a_p fc.b_p d σh * permCongrHom e₀ g * (partActHom fc.a_p fc.b_p d σh)⁻¹ := by
      rw [map_mul, map_mul, map_inv, show permCongrHom e₀ h = partActHom fc.a_p fc.b_p d σh from hσh.symm]
    have h2 : permCongrHom e₀ g = partActHom fc.a_p fc.b_p d a₀ := by
      rw [← haeq]; apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]
    rw [h2, ← map_inv, ← map_mul, ← map_mul] at h1
    apply (permCongrHom e₀).injective
    dsimp only [Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [h1]; apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]⟩
  have hH0_card_le : Nat.card H₀ ≤ 2 * Nat.card B₀ := by
    have h1 : Nat.card H₀ = Nat.card H_d := by
      have hcard_map : Nat.card (H₀.map (permCongrHom e₀).toMonoidHom) = Nat.card H₀ :=
        Subgroup.card_map_of_injective (permCongrHom e₀).injective
      have hcard_comap : Nat.card (H_d.map (partActHom fc.a_p fc.b_p d)) = Nat.card H_d :=
        Subgroup.card_map_of_injective (partActHom_injective fc.ha fc.hb rfl)
      rw [hHd_eq] at hcard_comap
      exact hcard_map.symm.trans hcard_comap
    have h2 : Nat.card B₀ = Nat.card (alternatingGroup (Fin d)) := by
      rw [hB0_eq, Subgroup.card_map_of_injective (permCongrHom e₀.symm).injective,
        Subgroup.card_map_of_injective (partActHom_injective fc.ha fc.hb rfl)]
    rw [h1, h2]
    have hd1 : 2 ≤ d := by have := fc.ha; have := fc.hb; dsimp [d]; nlinarith
    haveI : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.2 hd1
    have hle_perm : Nat.card H_d ≤ Nat.card (Perm (Fin d)) :=
      Nat.card_le_card_of_injective H_d.subtype Subtype.val_injective
    have hidx := (alternatingGroup (Fin d)).card_mul_index
    rw [alternatingGroup.index_eq_two] at hidx
    omega
  have htop_tr := pa_top_pretransitive_of_prim hprim_cand hle
  have hHc_card_eq : ∀ c : Fin cand.l, Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) = Nat.card H₀ := fun c => by
    obtain ⟨⟨τ, hτ⟩, hτc⟩ := htop_tr.exists_smul_eq c₀ c
    obtain ⟨w, hwG, rfl⟩ := hτ
    rw [coordCompGroup_conj_of_wr_right cand w hwG c₀ c hτc]
    exact Subgroup.card_map_of_injective (permCongrHom (w.left c)).injective
  have halign_comp_eq : ∀ c : Fin cand.l,
      paAlignedCompGroup cand (GalLab f ℓ) coordAlign c = H₀ := fun c => by
    obtain ⟨⟨τ, hτ⟩, hτc⟩ := htop_tr.exists_smul_eq c₀ c
    obtain ⟨w, hwG, rfl⟩ := hτ
    have hw_c : w.right c₀ = c := hτc
    have hHc : CartProdCore.coordCompGroup cand (GalLab f ℓ) c = H₀.map (permCongrHom (w.left c)).toMonoidHom :=
      coordCompGroup_conj_of_wr_right cand w hwG c₀ c hw_c
    obtain ⟨σ, hσ_rel⟩ := hequiv_wr w hwG c₀
    have he0_conj : permCongrHom e₀ (coordAlign c * w.left c) = partActHom fc.a_p fc.b_p d σ := by
      apply Equiv.ext; intro P; obtain ⟨x, rfl⟩ := e₀.surjective P
      apply equivar_same_of_rel (by have := fc.ha; omega : 1 ≤ fc.a_p)
      intro j₁ j₂
      have h1 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) (coordAlign c (w.left c x)) j₁ j₂
      have h2 := f1RelToEquiv_rel_iff fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀) x (σ⁻¹ j₁) (σ⁻¹ j₂)
      simp only [permCongrHom_apply, Equiv.permCongr_apply, e₀.symm_apply_apply, Perm.mul_apply]
      change (∃ S ∈ (e₀ (coordAlign c (w.left c x))).1, j₁ ∈ S ∧ j₂ ∈ S) ↔
        (∃ S ∈ (partAct σ (e₀ x)).1, j₁ ∈ S ∧ j₂ ∈ S)
      rw [h1, hrel_align c (w.left c x)]; simp_rw [partAct_swap_mem_iff]
      have h3 := hσ_rel x (σ⁻¹ j₁) (σ⁻¹ j₂)
      rw [hw_c] at h3; simp only [perm_apply_inv] at h3
      constructor
      · intro hr
        obtain ⟨B, hB, hj1, hj2⟩ := h2.2 (h3.symm.trans hr)
        refine ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩, Finset.mem_map.2 ⟨σ⁻¹ j₁, hj1, by simp⟩,
          Finset.mem_map.2 ⟨σ⁻¹ j₂, hj2, by simp⟩⟩
      · rintro ⟨_, ⟨B, hB, rfl⟩, hj1, hj2⟩
        obtain ⟨u', hu', hu'e⟩ := Finset.mem_map.1 hj1
        obtain ⟨v', hv', hv'e⟩ := Finset.mem_map.1 hj2
        exact h3.trans (h2.1 ⟨B, hB, σ.eq_symm_apply.2 hu'e ▸ hu', σ.eq_symm_apply.2 hv'e ▸ hv'⟩)
    have hHd_norm_conj : H_d.map (permCongrHom σ).toMonoidHom = H_d := by
      have hconj_mem : ∀ τ : Perm (Fin d), ∀ y ∈ H_d, τ * y * τ⁻¹ ∈ H_d := fun τ y hy => by
        have hcomm : τ * y * τ⁻¹ * y⁻¹ ∈ H_d := hAlt_sub (Equiv.Perm.mem_alternatingGroup.2 (by
          rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_assoc (Equiv.Perm.sign τ),
            mul_comm (Equiv.Perm.sign y), ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel]))
        simpa [mul_assoc] using H_d.mul_mem hcomm hy
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩; exact hconj_mem σ y hy
      · intro hx; refine ⟨σ⁻¹ * x * σ, hconj_mem σ⁻¹ x hx, ?_⟩
        apply Equiv.ext; intro u; simp [permCongrHom_apply, Equiv.permCongr_apply, mul_assoc]
    have hcomp_eq : H₀.map (permCongrHom (coordAlign c * w.left c)).toMonoidHom = H₀ := by
      have h1 : (H₀.map (permCongrHom (coordAlign c * w.left c)).toMonoidHom).map (permCongrHom e₀).toMonoidHom =
          H₀.map (permCongrHom e₀).toMonoidHom := by
        rw [Subgroup.map_map]
        have hcomp_hom : ((permCongrHom e₀).toMonoidHom.comp (permCongrHom (coordAlign c * w.left c)).toMonoidHom) =
            ((permCongrHom (partActHom fc.a_p fc.b_p d σ)).toMonoidHom.comp (permCongrHom e₀).toMonoidHom) := by
          rw [← he0_conj]
          apply MonoidHom.ext; intro g; apply Equiv.ext; intro P
          simp [permCongrHom_apply, Equiv.permCongr_apply, permCongr_symm_apply']
        rw [hcomp_hom, ← Subgroup.map_map, ← hHd_eq, Subgroup.map_map]
        have hpart_hom : ((permCongrHom (partActHom fc.a_p fc.b_p d σ)).toMonoidHom.comp (partActHom fc.a_p fc.b_p d)) =
            ((partActHom fc.a_p fc.b_p d).comp (permCongrHom σ).toMonoidHom) := by
          apply MonoidHom.ext; intro τ; apply Equiv.ext; intro P; simp [permCongrHom_apply, Equiv.permCongr_apply, ← map_inv, ← map_mul]
        rw [hpart_hom, ← Subgroup.map_map, hHd_norm_conj, hHd_eq]
      ext g; constructor <;> intro hg
      · have hmem : permCongrHom e₀ g ∈ H₀.map (permCongrHom e₀).toMonoidHom :=
          h1 ▸ Subgroup.mem_map.2 ⟨g, hg, rfl⟩
        obtain ⟨y, hy, hye⟩ := hmem; exact (permCongrHom e₀).injective hye ▸ hy
      · have hmem : permCongrHom e₀ g ∈ (H₀.map (permCongrHom (coordAlign c * w.left c)).toMonoidHom).map
            (permCongrHom e₀).toMonoidHom := h1.symm ▸ Subgroup.mem_map.2 ⟨g, hg, rfl⟩
        obtain ⟨y, hy, hye⟩ := hmem; exact (permCongrHom e₀).injective hye ▸ hy
    unfold paAlignedCompGroup
    rw [hHc, Subgroup.map_map]
    have hmul : ((permCongrHom (coordAlign c)).toMonoidHom.comp (permCongrHom (w.left c)).toMonoidHom) =
        (permCongrHom (coordAlign c * w.left c)).toMonoidHom := by
      ext g x; simp [permCongrHom_apply, Equiv.permCongr_apply]
    rw [hmul, hcomp_eq]
  -- Global socle via paF1_glob_top_of_slice0 + paF1_socle_in_base
  obtain ⟨π_c, -, hG_glob_top, hG_glob_comp, -⟩ := paF1_glob_top_of_slice0 hprim_cand hle c₀
  let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm)
  let G_glob := (GalLab f ℓ).map (permCongrHom ι_glob).toMonoidHom
  let G''_glob := (GalLab f ℓ).map (permCongrHom (ι_glob.trans (Equiv.piCongrRight fun _ => e₀))).toMonoidHom
  have hG''_glob_eq : G''_glob = G_glob.map (permCongrHom (Equiv.piCongrRight fun _ => e₀)).toMonoidHom := by
    dsimp only [G''_glob, G_glob]
    rw [Subgroup.map_map]
    refine congrArg (fun φ => (GalLab f ℓ).map φ) (MonoidHom.ext fun g => Equiv.ext fun z => rfl)
  have hprim_G'' : IsPreprimitive G''_glob (Fin cand.l → Equipartition fc.a_p fc.b_p d) :=
    isPreprimitive_map_permCongr (ι_glob.trans (Equiv.piCongrRight fun _ => e₀)) hprim_cand
  have hG''_top : G''_glob ≤ productGroup (H_d.map (partActHom fc.a_p fc.b_p d)) cand.l := by
    rw [hHd_eq, hG''_glob_eq]
    rintro _ ⟨g, hgG, rfl⟩
    obtain ⟨τ, σ, hσH, hform⟩ := hG_glob_top hgG
    refine ⟨τ, fun c => permCongrHom e₀ (σ c), fun c => Subgroup.mem_map.2 ⟨σ c, hσH c, rfl⟩, fun z k => ?_⟩
    change e₀ (g ((Equiv.piCongrRight fun _ => e₀).symm z) (τ k)) = e₀ (σ k (e₀.symm (z k)))
    exact congrArg e₀ (hform (fun i => e₀.symm (z i)) k)
  have hG''_comp : ∀ c, prodCompGroup G''_glob c = H_d.map (partActHom fc.a_p fc.b_p d) := fun c => by
    rw [hG''_glob_eq, prodCompGroup_map_piCongrRight, show prodCompGroup G_glob c = H₀ from hG_glob_comp c, hHd_eq]
  have hSocle_G'' := paF1_socle_in_base hAut hPrimLit fc.ha fc.hb cand.hl hd8 hprim_G'' hAlt_sub hG''_top hG''_comp
  have hBase_glob : baseGroup B₀ cand.l ≤ G_glob := by
    intro g hg
    obtain ⟨α, hα, rfl⟩ := mem_baseGroup.1 hg
    have hg'' : baseHom (Equipartition fc.a_p fc.b_p d) cand.l (fun c => permCongrHom e₀ (α c)) ∈ G''_glob := by
      refine hSocle_G'' (mem_baseGroup.2 ⟨_, fun c => ?_, rfl⟩)
      obtain ⟨_, ⟨a₀, ha₀, rfl⟩, hαc⟩ := hB0_eq ▸ hα c
      refine ⟨a₀, ha₀, ?_⟩
      change partActHom fc.a_p fc.b_p d a₀ = permCongrHom e₀ (α c)
      rw [← hαc]; apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]
    rw [hG''_glob_eq] at hg''
    obtain ⟨g', hg'G, hge⟩ := hg''
    have hg'_eq : g' = baseHom (Fin cand.m) cand.l α := by
      apply Equiv.ext; intro z; funext c
      have hz := congrFun (congrArg (fun f => f (fun i => e₀ (z i))) hge) c
      have hpi : (Equiv.piCongrRight fun _ => e₀).symm (fun i => e₀ (z i)) = z :=
        funext fun i => e₀.symm_apply_apply (z i)
      have hge' : ((Equiv.piCongrRight fun _ => e₀).permCongrHom.toMonoidHom g') (fun i => e₀ (z i)) c = e₀ (g' z c) := by
        change (Equiv.piCongrRight fun _ => e₀).permCongr g' (fun i => e₀ (z i)) c = e₀ (g' z c)
        rw [Equiv.permCongr_apply, Equiv.piCongrRight_apply, hpi]
        rfl
      rw [hge'] at hz
      exact e₀.injective (hz.trans (by simp [baseHom_apply, Equiv.permCongrHom_coe, Equiv.permCongr_apply]))
    exact hg'_eq ▸ hg'G
  have hHc_eq_glob : ∀ c : Fin cand.l,
      H₀.map (permCongrHom (π_c c)).toMonoidHom = CartProdCore.coordCompGroup cand (GalLab f ℓ) c := fun c => by
    have hle_c : H₀.map (permCongrHom (π_c c)).toMonoidHom ≤ CartProdCore.coordCompGroup cand (GalLab f ℓ) c := by
      rintro _ ⟨h, hh0, rfl⟩
      have hh0' : h ∈ prodCompGroup G_glob c := by rw [show prodCompGroup G_glob c = H₀ from hG_glob_comp c]; exact hh0
      obtain ⟨_, ⟨g, hgG, rfl⟩, τ, σ, hcomp, hτc, rfl⟩ := hh0'
      obtain ⟨w, rfl⟩ := hle hgG
      have hwc : w.right c = c := by
        by_contra hne
        have ha0 : (⟨0, by have := cand.hm; omega⟩ : Fin cand.m) ≠ ⟨1, by have := cand.hm; omega⟩ := by
          intro h1; have := congrArg Fin.val h1; simp at this
        let a₀ : Fin cand.m := ⟨0, by have := cand.hm; omega⟩
        let a₁ : Fin cand.m := ⟨1, by have := cand.hm; omega⟩
        let z₀ : Fin cand.l → Fin cand.m := fun _ => a₀
        let z₁ : Fin cand.l → Fin cand.m := Function.update z₀ (w.right⁻¹ c) a₁
        have hwr_ne : w.right⁻¹ c ≠ c := fun h1 => hne ((w.right).symm_apply_eq.1 h1).symm
        have h1 := hcomp z₀ c
        have h2 := hcomp z₁ c
        have hz1c : z₁ c = a₀ := Function.update_of_ne hwr_ne.symm a₁ z₀
        rw [hτc] at h1 h2; rw [hz1c, ← h1] at h2
        simp only [ι_glob, permCongrHom_apply, Equiv.permCongr_apply, Equiv.permCongrHom_coe,
          MulEquiv.coe_toMonoidHom, Equiv.piCongrRight_symm_apply,
          Equiv.piCongrRight_apply, coordVecEquiv_wrToPerm_apply, vecHom_apply, vecAct,
          Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.apply_symm_apply] at h2
        have hinj : Function.Injective (fun t : Fin cand.m =>
            (π_c c).symm (w.left c (π_c (w.right⁻¹ c) t))) :=
          (π_c c).symm.injective.comp ((w.left c).injective.comp (π_c (w.right⁻¹ c)).injective)
        have hz_eq := hinj h2
        have hval : z₁ (w.right⁻¹ c) = z₀ (w.right⁻¹ c) := hz_eq
        simp only [z₁, Function.update_self] at hval
        exact ha0 hval.symm
      refine (mem_coordCompGroup cand (GalLab f ℓ) c _).2 ⟨w, hgG, hwc, ?_⟩
      apply Equiv.ext; intro x
      have hwinv : w.right⁻¹ c = c := Equiv.Perm.inv_eq_iff_eq.2 hwc.symm
      have hx := hcomp (fun _ => (π_c c).symm x) c
      rw [hτc] at hx
      simp only [ι_glob, permCongrHom_apply, Equiv.permCongr_apply, Equiv.permCongrHom_coe,
        MulEquiv.coe_toMonoidHom, Equiv.piCongrRight_symm_apply, Equiv.piCongrRight_apply,
        coordVecEquiv_wrToPerm_apply, vecHom_apply, vecAct, Equiv.symm_symm, hwinv, hwc,
        Equiv.apply_symm_apply, Equiv.trans_apply, Equiv.symm_trans_apply, Pi.map_apply] at hx
      show w.left c x = (π_c c) (σ c ((π_c c).symm x))
      rw [← hx, Equiv.apply_symm_apply]
    haveI : Fintype (H₀.map (permCongrHom (π_c c)).toMonoidHom) := Fintype.ofFinite _
    haveI : Fintype (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) := Fintype.ofFinite _
    have hcard_eq : Nat.card (H₀.map (permCongrHom (π_c c)).toMonoidHom) =
        Nat.card (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) := by
      rw [Subgroup.card_map_of_injective (permCongrHom (π_c c)).injective, hHc_card_eq c]
    exact Subgroup.eq_of_le_of_card_ge hle_c (by
      simpa only [← Nat.card_eq_fintype_card] using hcard_eq.ge)
  have hS_eq : ∀ c : Fin cand.l,
      B₀.map (permCongrHom (π_c c)).toMonoidHom = B₀.map (permCongrHom (coordAlign c).symm).toMonoidHom := fun c => by
    let H_c := CartProdCore.coordCompGroup cand (GalLab f ℓ) c
    let S₁ := B₀.map (permCongrHom (π_c c)).toMonoidHom
    let S₂ := B₀.map (permCongrHom (coordAlign c).symm).toMonoidHom
    have hS1_le : S₁ ≤ H_c := by
      dsimp only [S₁, H_c]; rw [← hHc_eq_glob c]; exact Subgroup.map_mono hB0_le_H0
    have hS2_le : S₂ ≤ H_c := by
      intro x hx
      obtain ⟨y, hyB, rfl⟩ := hx
      have hy : y ∈ paAlignedCompGroup cand (GalLab f ℓ) coordAlign c := (halign_comp_eq c).symm ▸ hB0_le_H0 hyB
      obtain ⟨x', hx', hxe⟩ := hy
      have hx'_eq : x' = (permCongrHom (coordAlign c).symm).toMonoidHom y :=
        (permCongrHom (coordAlign c)).injective (by
          rw [show (permCongrHom (coordAlign c)) x' = y from hxe]
          apply Equiv.ext; intro z; simp [permCongrHom_apply, Equiv.permCongr_apply])
      exact hx'_eq ▸ hx'
    have hS1_norm : (S₁.subgroupOf H_c).Normal := by
      let φc : H₀ ≃* H_c :=
        { toFun := fun x => ⟨permCongrHom (π_c c) x.1, by
            change permCongrHom (π_c c) x.1 ∈ CartProdCore.coordCompGroup cand (GalLab f ℓ) c
            rw [← hHc_eq_glob c]; exact Subgroup.mem_map.2 ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y =>
            let hy : y.1 ∈ H₀.map (permCongrHom (π_c c)).toMonoidHom := by
              rw [hHc_eq_glob c]; exact y.2
            ⟨permCongrHom (π_c c).symm y.1, by
              obtain ⟨x, hx0, hxy⟩ := Subgroup.mem_map.1 hy
              have hx_eq : permCongrHom (π_c c).symm y.1 = x := (permCongrHom (π_c c)).injective (by
                rw [← hxy]; apply Equiv.ext; intro z; simp [permCongrHom_apply, Equiv.permCongr_apply])
              exact hx_eq ▸ hx0⟩
          left_inv := fun x => Subtype.ext (by apply Equiv.ext; intro z; simp [permCongrHom_apply, Equiv.permCongr_apply])
          right_inv := fun y => Subtype.ext (by apply Equiv.ext; intro z; simp [permCongrHom_apply, Equiv.permCongr_apply])
          map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
      refine ⟨fun ⟨g, hg⟩ hgS ⟨h, hh⟩ => ?_⟩
      obtain ⟨g₀, hg₀_eq⟩ := φc.surjective ⟨g, hg⟩
      obtain ⟨h₀, hh₀_eq⟩ := φc.surjective ⟨h, hh⟩
      have hg0B : g₀ ∈ B₀.subgroupOf H₀ := by
        have hg' : permCongrHom (π_c c) g₀.1 ∈ S₁ := by
          change (φc g₀).1 ∈ S₁; rw [hg₀_eq]; exact hgS
        obtain ⟨b, hbB, hbe⟩ := hg'
        change g₀.1 ∈ B₀
        exact ((permCongrHom (π_c c)).injective hbe) ▸ hbB
      have hconj := hB0_norm_H0.conj_mem g₀ hg0B h₀
      change h * g * h⁻¹ ∈ S₁
      have hh' : permCongrHom (π_c c) h₀.1 = h := Subtype.ext_iff.1 hh₀_eq
      have hg' : permCongrHom (π_c c) g₀.1 = g := Subtype.ext_iff.1 hg₀_eq
      have heq : h * g * h⁻¹ = permCongrHom (π_c c) (h₀.1 * g₀.1 * h₀.1⁻¹) := by
        rw [← hh', ← hg', ← map_inv, ← map_mul, ← map_mul]
      rw [heq]
      exact Subgroup.mem_map.2 ⟨_, hconj, rfl⟩
    have hS2_simp : IsSimpleGroup S₂ := by
      have : IsSimpleGroup (alternatingGroup (Fin d)) :=
        alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; have := fc.ha; have := fc.hb; dsimp [d]; nlinarith)
      have hph_inj := partActHom_injective fc.ha fc.hb (rfl : d = fc.a_p * fc.b_p)
      let ePH : Perm (Fin d) ≃* (partActHom fc.a_p fc.b_p d).range :=
        MulEquiv.ofBijective (partActHom fc.a_p fc.b_p d).rangeRestrict
          ⟨fun _ _ h => hph_inj (congrArg Subtype.val h), (partActHom fc.a_p fc.b_p d).rangeRestrict_surjective⟩
      let eB2 : alternatingGroup (Fin d) ≃* S₂ :=
        { toFun := fun g => ⟨permCongrHom (coordAlign c).symm (permCongrHom e₀.symm (partActHom fc.a_p fc.b_p d g.1)),
            Subgroup.mem_map.2 ⟨_, hB0_eq ▸ Subgroup.mem_map.2 ⟨_, Subgroup.mem_map.2 ⟨g.1, g.2, rfl⟩, rfl⟩, rfl⟩⟩
          invFun := fun y => ⟨ePH.symm ⟨permCongrHom e₀ (permCongrHom (coordAlign c) y.1), by
              obtain ⟨b, hb, hby⟩ := y.2
              rw [hB0_eq] at hb
              obtain ⟨_, ⟨a₀, ha₀, rfl⟩, rfl⟩ := hb
              refine ⟨a₀, ?_⟩
              rw [← hby]; apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]⟩, by
            obtain ⟨b, hb, hby⟩ := y.2
            rw [hB0_eq] at hb
            obtain ⟨_, ⟨a₀, ha₀, rfl⟩, rfl⟩ := hb
            have hpa : permCongrHom e₀ (permCongrHom (coordAlign c) y.1) = partActHom fc.a_p fc.b_p d a₀ := by
              rw [← hby]; apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]
            have heq : ePH.symm ⟨permCongrHom e₀ (permCongrHom (coordAlign c) y.1),
                by rw [hpa]; exact ⟨a₀, rfl⟩⟩ = a₀ := ePH.symm_apply_eq.2 (Subtype.ext hpa)
            rw [heq]; exact Equiv.Perm.mem_alternatingGroup.1 ha₀⟩
          left_inv := fun g => Subtype.ext <| by
            refine ePH.symm_apply_eq.2 (Subtype.ext ?_)
            dsimp only [ePH, MulEquiv.ofBijective]
            apply Equiv.ext; intro x
            simp [permCongrHom_apply, Equiv.permCongr_apply]
            rfl
          right_inv := fun y => Subtype.ext <| by
            have hy_mem : permCongrHom e₀ (permCongrHom (coordAlign c) y.1) ∈ (partActHom fc.a_p fc.b_p d).range := by
              obtain ⟨b, hb, hby⟩ := y.2
              rw [hB0_eq] at hb
              obtain ⟨_, ⟨a₀, _, rfl⟩, rfl⟩ := hb
              refine ⟨a₀, ?_⟩
              rw [← hby]; apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]
            change permCongrHom (coordAlign c).symm (permCongrHom e₀.symm
              (ePH (ePH.symm ⟨permCongrHom e₀ (permCongrHom (coordAlign c) y.1), hy_mem⟩)).1) = y.1
            rw [ePH.apply_symm_apply]
            apply Equiv.ext; intro x; simp [permCongrHom_apply, Equiv.permCongr_apply]
          map_mul' := fun g₁ g₂ => Subtype.ext <| by simp [map_mul] }
      exact eB2.symm.isSimpleGroup
    have hcard_H : Nat.card H_c ≤ 2 * Nat.card S₁ := by
      rw [hHc_card_eq c, Subgroup.card_map_of_injective (permCongrHom (π_c c)).injective]
      exact hH0_card_le
    have hcard_S12 : Nat.card S₁ = Nat.card S₂ := by
      rw [Subgroup.card_map_of_injective (permCongrHom (π_c c)).injective,
        Subgroup.card_map_of_injective (permCongrHom (coordAlign c).symm).injective]
    have hgt : 2 < Nat.card S₂ := by
      rw [Subgroup.card_map_of_injective (permCongrHom (coordAlign c).symm).injective]
      have hcard_d : Nat.card (Fin d) ^ 8 < Nat.card H₀ := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fin]
        calc d ^ 8 ≤ (Fintype.card (Equipartition fc.a_p fc.b_p d)) ^ 8 :=
              Nat.pow_le_pow_left (by have := card_le_equipartition fc.ha fc.hb (rfl : d = fc.a_p * fc.b_p); dsimp [d] at this ⊢; omega) 8
          _ = cand.m ^ 8 := by rw [← Nat.card_eq_fintype_card, Nat.card_congr e₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin]
          _ < Nat.card H₀ := hord
      have h8_le : 2 ^ 8 ≤ Nat.card (Fin d) ^ 8 :=
        Nat.pow_le_pow_left (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega) 8
      omega
    exact f1_simple_idx2_unique hS1_le hS2_le hS1_norm hS2_simp hcard_H hcard_S12 hgt
  have hBase_al : paWrBase B₀ ≤ (GalLab f ℓ).comap (paAlignedWrHom cand coordAlign) := by
    intro w₀ hw₀
    rw [paWrBase, Subgroup.mem_comap] at hw₀
    obtain ⟨α, hαB, hvec⟩ := mem_baseGroup.1 hw₀
    have hw_right : w₀.right = 1 := by
      have h1 : ∀ z i, vecAct w₀ z i = baseHom (Fin cand.m) cand.l α z i := fun z i => by
        rw [← vecHom_apply, ← hvec]
      by_contra hne
      have hex : ∃ i : Fin cand.l, w₀.right⁻¹ i ≠ i := by
        by_contra hall; push Not at hall
        exact hne (inv_eq_one.1 (Equiv.ext hall))
      obtain ⟨i, hi⟩ := hex
      have hm1 : 1 < cand.m := by have := cand.hm; omega
      let a₀ : Fin cand.m := ⟨0, by omega⟩
      let a₁ : Fin cand.m := ⟨1, by omega⟩
      have ha01 : a₀ ≠ a₁ := fun h => by have := congrArg Fin.val h; simp [a₀, a₁] at this
      let z : Fin cand.l → Fin cand.m := fun j => if j = w₀.right⁻¹ i then a₁ else a₀
      have hEq := h1 z i
      simp only [vecAct, z, ite_eq_left rfl, ite_eq_right hi.symm, baseHom_apply] at hEq
      have hEq0 := h1 (fun _ => a₀) i
      simp only [vecAct, baseHom_apply] at hEq0
      exact ha01 ((w₀.left i).injective (hEq0.trans hEq.symm))
    have hα_left : ∀ c : Fin cand.l, w₀.left c = α c := fun c => by
      apply Equiv.ext; intro x
      have h1 := congrFun (congrArg (fun p : Perm (Fin cand.l → Fin cand.m) => p (fun _ => x)) hvec) c
      simpa [vecHom_apply, vecAct, hw_right, baseHom_apply] using h1.symm
    have hα' : ∀ c : Fin cand.l, ∃ b ∈ B₀, permCongrHom (π_c c) b = permCongrHom (coordAlign c).symm (α c) := fun c => by
      change permCongrHom (coordAlign c).symm (α c) ∈ B₀.map (permCongrHom (π_c c)).toMonoidHom
      rw [hS_eq c]; exact ⟨α c, hαB c, rfl⟩
    choose β hβB hβeq using hα'
    have hg_glob : baseHom (Fin cand.m) cand.l β ∈ G_glob := hBase_glob (mem_baseGroup.2 ⟨β, hβB, rfl⟩)
    obtain ⟨g, hgG, hge⟩ := hg_glob
    have hgal_eq : g = paAlignedWrHom cand coordAlign w₀ := by
      apply Equiv.ext; intro u; apply cand.coordVecEquiv.injective; funext c
      have hu_id : ι_glob.symm (fun i => (π_c i).symm (cand.coordVecEquiv u i)) = u := by
        apply cand.coordVecEquiv.injective; funext i
        simp [ι_glob, Equiv.piCongrRight_symm_apply]
      have h1 := congrFun (congrArg (fun f => f (fun i => (π_c i).symm (cand.coordVecEquiv u i))) hge) c
      change ι_glob (g (ι_glob.symm (fun i => (π_c i).symm (cand.coordVecEquiv u i)))) c =
        (β c) ((π_c c).symm (cand.coordVecEquiv u c)) at h1
      rw [hu_id] at h1
      have h2 : cand.coordVecEquiv (g u) c = (π_c c) (β c ((π_c c).symm (cand.coordVecEquiv u c))) := by
        simpa [ι_glob] using congrArg (π_c c) h1
      have h3 := congrArg (fun f : Perm (Fin cand.m) => f (cand.coordVecEquiv u c)) (hβeq c)
      simp only [permCongrHom_apply, Equiv.permCongr_apply, Equiv.symm_symm] at h3
      rw [h2, h3]; simp [paAlignedWrHom, permCongrHom_apply, Equiv.permCongr_apply, vecHom_apply, vecAct, hw_right, hα_left]
    rw [Subgroup.mem_comap, ← hgal_eq]; exact hgG
  refine ⟨hg, hprim, hle, hst.tower_spec, ?_, hBase_al, fun c => ?_⟩
  · rw [paAlignedWrHom_rightHom_eq]
    exact (paTopGalP_sound_cor hops hst.tower_spec hg.1 hprim_cand hle hrun_top).2
  · rw [halign_comp_eq c]; exact ⟨hB0_le_H0, hB0_norm_H0, hH0_card_le⟩

end AlignmentBridge

/-! ### 3. Soundness, Completeness, and Uniform `PolyB` Cost -/

section SoundCompleteCost

theorem paF1CandLiftP_sound {O : GOracle} (hO : Level0Spec O) (hAut : AutAlternating)
    (hPrimLit : PrimitiveLiterature) {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paF1CandLiftP ops stage nf f a cand).run O = some gens) : genGroup gens = GalLab f ℓ := by
  unfold paF1CandLiftP at hrun; rw [Prog.run_bind] at hrun
  cases hrec : (paF1CompRecogP f a cand).run O with
  | none => rw [hrec] at hrun; cases hrun
  | some fc =>
    rw [hrec] at hrun; dsimp only at hrun; split_ifs at hrun with hguard; · cases hrun
    cases halign : f1AlignAndGens? fc with
    | none => rw [halign] at hrun; cases hrun
    | some ab =>
      rcases ab with ⟨coordAlign, baseGens⟩; rw [halign] at hrun; dsimp only at hrun; rw [Prog.run_bind] at hrun
      cases htop : (paTopGalP ops stage nf f a cand fc.st.tower).run O with
      | none => rw [htop] at hrun; cases hrun
      | some topGens =>
        rw [htop] at hrun; dsimp only at hrun
        have hrel := paF1_rel_equivar_of_run hO hg hle hrec
        have hhyp := f1_case2_hyp_of_relSound hO hAut hPrimLit hops hg hprim hle hrec hrel halign htop
        exact (paQuotientLiftP_sound_cor hops coordAlign topGens baseGens 2 2 hhyp hrun).2.2

theorem paF1BranchProgWith_sound {O : GOracle} (hO : Level0Spec O) (hAut : AutAlternating)
    (hPrimLit : PrimitiveLiterature) {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paF1BranchProgWith ops stage nf f a).run O = some gens) : genGroup gens = GalLab f ℓ := by
  unfold paF1BranchProgWith at hrun; rw [Prog.run_bind] at hrun
  cases hsl : (polySliceLiftP ops stage nf 8 2 f a).run O with
  | some g => rw [hsl, Prog.run_pure', Option.some.injEq] at hrun; subst hrun; exact polySliceLiftP_sound_cor hO hO.fhs hops hg hprim 8 2 hsl
  | none =>
    rw [hsl, Prog.run_bind] at hrun; obtain ⟨cand, hcand, hcand_run⟩ := firstSomeM_eq_some hrun
    exact paF1CandLiftP_sound hO hAut hPrimLit hops hg hprim (coarsenCartCandsP_sound hO hO.fhs hg 2 hcand).2.2.2.2 hcand_run

theorem paF1CandLiftP_complete {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree}
    (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (hF1 : IsF1PartitionAS (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩))
    (hord : cand.m ^ 8 < Nat.card (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩)) :
    ∃ gens, (paF1CandLiftP ops stage nf f a cand).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  obtain ⟨fc, hrec⟩ := paF1CompRecogP_complete hO hg hprim hle hF1 hord
  obtain ⟨hst, ⟨hd8, hd_sq, h4lt⟩, -, -⟩ := paF1CompRecogP_sound hO hAut hPrimLit hg hprim hle hrec
  have hrel := paF1_rel_equivar_of_run hO hg hle hrec
  obtain ⟨coordAlign, baseGens, halign⟩ := f1AlignAndGens?_complete hrel
  have h2pow : 2 ^ cand.l ≤ f.natDegree := cand_two_pow_l_le cand
  have hd_le_m : (fc.a_p * fc.b_p) ^ 4 ≤ f.natDegree ^ 2 := by
    have hm16 : 16 < cand.m := by
      by_contra hm16'
      have hbad : 4 ^ 8 < 16 ^ 4 := (Nat.pow_le_pow_right (by omega) hd8).trans_lt
        (h4lt.trans_le (Nat.pow_le_pow_left (by omega : cand.m ≤ 16) 4))
      norm_num at hbad
    have hsq2 : (fc.a_p * fc.b_p) ^ 2 ≤ 2 * cand.m := by rw [sq]; exact Nat.le_sqrt.1 hd_sq
    have hd4 : (fc.a_p * fc.b_p) ^ 4 ≤ 4 * cand.m ^ 2 :=
      calc (fc.a_p * fc.b_p) ^ 4 = ((fc.a_p * fc.b_p) ^ 2) ^ 2 := by ring
        _ ≤ (2 * cand.m) ^ 2 := Nat.pow_le_pow_left hsq2 2
        _ = 4 * cand.m ^ 2 := by ring
    have hm_le_m4 : 4 * cand.m ^ 2 ≤ cand.m ^ 4 := by
      calc 4 * cand.m ^ 2 ≤ cand.m * cand.m ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ ≤ cand.m * cand.m ^ 2 * cand.m := Nat.le_mul_of_pos_right _ (by omega)
        _ = cand.m ^ 4 := by ring
    have hm2_deg : cand.m ^ 2 ≤ f.natDegree :=
      (Nat.pow_le_pow_right (by have := cand.hm; omega) cand.hl).trans_eq cand.hpow.symm
    have hm4_deg2 : cand.m ^ 4 ≤ f.natDegree ^ 2 :=
      (by ring : cand.m ^ 4 = (cand.m ^ 2) ^ 2) ▸ Nat.pow_le_pow_left hm2_deg 2
    exact hd4.trans (hm_le_m4.trans hm4_deg2)
  have h2_deg2 : 2 ≤ f.natDegree ^ 2 := by
    have : 4 ≤ f.natDegree := by
      have := cand_two_pow_l_le cand
      have : 2 ^ 2 ≤ 2 ^ cand.l := Nat.pow_le_pow_right (by omega) cand.hl
      omega
    nlinarith
  have hguard_b : (!(2 ^ cand.l ≤ f.natDegree && 4 ^ (fc.a_p * fc.b_p) < cand.m ^ 4 &&
      (fc.a_p * fc.b_p) ^ 4 ≤ f.natDegree ^ 2 && 2 ≤ f.natDegree ^ 2)) = false := by
    simp [h2pow, h4lt, hd_le_m, h2_deg2]
  obtain ⟨topGens, htop, -⟩ := paTopGalP_complete_cor hops hg hprim hle hst.tower_spec h2pow
  have hhyp := f1_case2_hyp_of_relSound hO hAut hPrimLit hops hg hprim hle hrec hrel halign htop
  have htop_len : topGens.length ≤ f.natDegree ^ 2 := hlen f a cand fc.st.tower topGens htop
  have hbase_len : baseGens.length ≤ f.natDegree ^ 2 := by
    have hlen_eq := (f1AlignAndGens?_sound hrel halign).2.2
    rw [hlen_eq, giantGens]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact (length_dswapGens_le _).trans hd_le_m
  obtain ⟨outGens, hout, hout_gen⟩ := paQuotientLiftP_complete_cor hops coordAlign topGens baseGens 2 2 hhyp
    ⟨h2pow, h2_deg2, htop_len, hbase_len⟩
  refine ⟨outGens, ?_, hout_gen⟩
  unfold paF1CandLiftP
  simp only [Prog.run_bind, hrec, hguard_b, Bool.false_eq_true, ↓reduceIte, halign, htop, hout]

private lemma f1_alt_le_socle {m a_p b_p : ℕ} {H S : Subgroup (Perm (Fin m))}
    (hSH : S ≤ H) (hSn : (S.subgroupOf H).Normal) (hSnonab : ∃ x y : S, x * y ≠ y * x)
    {eH : Fin m ≃ Equipartition a_p b_p (a_p * b_p)} (ha_p : 3 ≤ a_p) (hb_p : 2 ≤ b_p)
    (hAlt_eq : (alternatingGroup (Fin (a_p * b_p))).map (partActHom a_p b_p (a_p * b_p)) ≤
      H.map (permCongrHom eH).toMonoidHom)
    (hTop_eq : H.map (permCongrHom eH).toMonoidHom ≤ (partActHom a_p b_p (a_p * b_p)).range) :
    (alternatingGroup (Fin (a_p * b_p))).map (partActHom a_p b_p (a_p * b_p)) ≤
      S.map (permCongrHom eH).toMonoidHom := by
  classical
  let d_p := a_p * b_p
  let A_eq := (alternatingGroup (Fin d_p)).map (partActHom a_p b_p d_p)
  let H' := H.map (permCongrHom eH).toMonoidHom
  let S' := S.map (permCongrHom eH).toMonoidHom
  have hS'_norm : (S'.subgroupOf H').Normal := ⟨fun ⟨g, hgH⟩ hgS ⟨h, hhH⟩ => by
    rw [Subgroup.mem_subgroupOf] at hgS ⊢
    obtain ⟨g₀, hg0, rfl⟩ := hgS; obtain ⟨h₀, hh0, rfl⟩ := hhH
    exact ⟨h₀ * g₀ * h₀⁻¹, hSn.conj_mem ⟨g₀, hSH hg0⟩ hg0 ⟨h₀, hh0⟩, by simp [map_mul, map_inv]⟩⟩
  have hph_inj := partActHom_injective ha_p hb_p (rfl : d_p = a_p * b_p)
  let ePH : Perm (Fin d_p) ≃* (partActHom a_p b_p d_p).range :=
    MulEquiv.ofBijective (partActHom a_p b_p d_p).rangeRestrict
      ⟨fun _ _ h => hph_inj (congrArg Subtype.val h), (partActHom a_p b_p d_p).rangeRestrict_surjective⟩
  have hA_simp : IsSimpleGroup A_eq := by
    have hI : IsSimpleGroup (alternatingGroup (Fin d_p)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; dsimp [d_p]; nlinarith)
    let _ := hI
    let φA : alternatingGroup (Fin d_p) ≃* A_eq :=
      { toFun := fun g => ⟨partActHom a_p b_p d_p g.1, Subgroup.mem_map.2 ⟨g.1, g.2, rfl⟩⟩
        invFun := fun y => ⟨ePH.symm ⟨y.1, Subgroup.map_le_range _ _ y.2⟩, by
          obtain ⟨a₀, ha₀, ha₀e⟩ := Subgroup.mem_map.1 y.2
          have : (⟨y.1, Subgroup.map_le_range _ _ y.2⟩ : (partActHom a_p b_p d_p).range) = ePH a₀ :=
            Subtype.ext ha₀e.symm
          rw [this, ePH.symm_apply_apply]; exact ha₀⟩
        left_inv := fun g => Subtype.ext (ePH.symm_apply_apply g.1)
        right_inv := fun y => Subtype.ext <| by
          change (ePH (ePH.symm ⟨y.1, Subgroup.map_le_range _ _ y.2⟩)).1 = y.1
          rw [ePH.apply_symm_apply]
        map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _) }
    exact φA.symm.isSimpleGroup
  let inter : Subgroup A_eq := S'.comap A_eq.subtype
  have hinter_norm : inter.Normal := ⟨fun ⟨x, hx⟩ hx_mem ⟨y, hy⟩ =>
    hS'_norm.conj_mem ⟨x, hAlt_eq hx⟩ hx_mem ⟨y, hAlt_eq hy⟩⟩
  haveI : inter.Normal := hinter_norm
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal inter with hbot | htop
  · exfalso
    let sgnS : S' →* ℤˣ :=
      Equiv.Perm.sign.comp (ePH.symm.toMonoidHom.comp (Subgroup.inclusion (fun x hx => hTop_eq (by
        obtain ⟨s₀, hs₀, rfl⟩ := hx; exact Subgroup.mem_map.2 ⟨s₀, hSH hs₀, rfl⟩))))
    have hker : sgnS.ker = ⊥ := by
      rw [eq_bot_iff]; intro ⟨x, hx⟩ h1
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MonoidHom.comp_apply] at h1
      have hx_range : x ∈ (partActHom a_p b_p d_p).range := hTop_eq (by
        obtain ⟨s₀, hs₀, rfl⟩ := hx; exact Subgroup.mem_map.2 ⟨s₀, hSH hs₀, rfl⟩)
      have hxA : x ∈ A_eq := ⟨ePH.symm ⟨x, hx_range⟩, Equiv.Perm.mem_alternatingGroup.2 h1, by
        change (ePH (ePH.symm ⟨x, hx_range⟩)).1 = x; rw [ePH.apply_symm_apply]⟩
      have hx_int : (⟨x, hxA⟩ : A_eq) ∈ inter := hx
      rw [hbot, Subgroup.mem_bot] at hx_int
      exact Subgroup.mem_bot.2 (Subtype.ext (congrArg (fun z : A_eq => z.1) hx_int))
    have hinj := (MonoidHom.ker_eq_bot_iff sgnS).1 hker
    haveI : Fintype S' := Fintype.ofFinite S'
    have hcard_le : Nat.card S' ≤ 2 := by
      rw [Nat.card_eq_fintype_card]
      exact (Fintype.card_le_of_injective sgnS hinj).trans (by decide)
    have hcard_eq : Nat.card S = Nat.card S' :=
      Nat.card_congr (Subgroup.equivMapOfInjective S (permCongrHom eH).toMonoidHom (permCongrHom eH).injective).toEquiv
    obtain ⟨x, y, hxy⟩ := hSnonab
    have hgt2 : 2 < Nat.card S := by
      have hnc : ¬ IsCyclic S := fun hc => hxy <| by
        obtain ⟨z, hz⟩ := hc.exists_generator
        obtain ⟨m, rfl⟩ := hz x; obtain ⟨n, rfl⟩ := hz y
        rw [← zpow_add, ← zpow_add, add_comm]
      haveI : Fintype S := Fintype.ofFinite S
      by_contra hle2
      have : Nat.card S ≤ 2 := by omega
      rcases Nat.lt_trichotomy (Nat.card S) 2 with h1 | h2 | h3
      · have hsub : Subsingleton S := Fintype.card_le_one_iff_subsingleton.1 (by rw [← Nat.card_eq_fintype_card]; omega)
        rw [Subsingleton.elim x y] at hxy; exact hxy rfl
      · haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        exact absurd (isCyclic_of_prime_card h2) hnc
      · omega
    omega
  · intro x hx
    have hx' : (⟨x, hx⟩ : A_eq) ∈ inter := htop.symm ▸ Subgroup.mem_top _
    exact hx'

theorem paF1BranchProgWith_complete {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : PAWreathLiftCorrectSpec O stage nf ops) (hlen : PATopGalLenBound O stage nf ops 2)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hF1 : IsPAF1Comp f ℓ) :
    ∃ gens, (paF1BranchProgWith ops stage nf f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  classical
  have hprim_gal : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) := (isPrimitiveGal_iff ℓ).1 hprim
  unfold paF1BranchProgWith
  rw [Prog.run_bind]
  cases hsl : (polySliceLiftP ops stage nf 8 2 f a).run O with
  | some g =>
    exact ⟨g, rfl, polySliceLiftP_sound_cor hO hO.fhs hops hg hprim 8 2 hsl⟩
  | none =>
    obtain ⟨m, r, H, S, hr, hHprim, -, hF1H, hSH, hSn, -, hSnonab, ι, hBase, hTop, hTrans⟩ := hF1
    let G' := (GalLab f ℓ).map (permCongrHom ι).toMonoidHom
    obtain ⟨a_p, b_p, eH, ha_p, hb_p, hd8_p, hAlt_eq, hTop_eq⟩ := hF1H
    let d_p := a_p * b_p
    have hm2 : 2 ≤ m := by
      have hle_eq := card_le_equipartition ha_p hb_p (rfl : d_p = a_p * b_p)
      have hcard_eq : Fintype.card (Equipartition a_p b_p d_p) = m := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using (Nat.card_congr eH).symm
      dsimp [d_p] at hle_eq; nlinarith
    haveI : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.2 hm2
    have hA_le_S := f1_alt_le_socle hSH hSn hSnonab ha_p hb_p hAlt_eq hTop_eq
    have hF1_comp : ∀ c : Fin r, IsF1PartitionAS (prodCompGroup G' c) := fun c => by
      refine ⟨a_p, b_p, eH, ha_p, hb_p, hd8_p, ?_, ?_⟩
      · exact hA_le_S.trans (Subgroup.map_mono fun s hs =>
          ⟨baseHom (Fin m) r (Function.update 1 c s), hBase (mem_baseGroup.2 ⟨_, fun i => by
            by_cases hi : i = c <;> simp [hi, hs], rfl⟩),
            1, Function.update 1 c s, fun z i => by simp [baseHom_apply], rfl, by simp⟩)
      · exact (Subgroup.map_mono (prodCompGroup_le_of_le_productGroup hTop c)).trans hTop_eq
    have hSne : S ≠ ⊥ := fun hbot => by
      obtain ⟨x, y, hxy⟩ := hSnonab
      have hx : x.1 = 1 := Subgroup.mem_bot.1 (hbot ▸ x.2)
      have hy : y.1 = 1 := Subgroup.mem_bot.1 (hbot ▸ y.2)
      exact hxy (Subtype.ext (by simp [hx, hy]))
    have hS_tr : MulAction.IsPretransitive S (Fin m) := by
      have hnt : S.subgroupOf H ≠ ⊥ := fun hbot => by
        obtain ⟨x, y, hxy⟩ := hSnonab
        have hx1 : (⟨x.1, hSH x.2⟩ : H) = 1 := Subgroup.mem_bot.1 (hbot ▸ x.2)
        have hy1 : (⟨y.1, hSH y.2⟩ : H) = 1 := Subgroup.mem_bot.1 (hbot ▸ y.2)
        have hx : x.1 = 1 := congrArg Subtype.val hx1
        have hy : y.1 = 1 := congrArg Subtype.val hy1
        exact hxy (Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_mul, hx, hy]))
      have htr := MulAction.IsQuasiPreprimitive.isPretransitive_of_normal (G := H) (X := Fin m)
        (N := S.subgroupOf H) fun hfix => hnt (eq_bot_iff.2 fun a ha =>
          Subgroup.mem_bot.2 <| Subtype.ext <| Equiv.ext fun x =>
            MulAction.mem_fixedPoints.mp (hfix ▸ Set.mem_univ x) ⟨a, ha⟩)
      exact ⟨fun a b => let ⟨⟨g, hg⟩, hgab⟩ := htr.exists_smul_eq a b; ⟨⟨g.1, hg⟩, hgab⟩⟩
    have hG'_wr : G' ≤ wreathProd (Fin m) r := hTop.trans fun g hg =>
      let ⟨τ, σ, _, hform⟩ := mem_productGroup.1 hg
      mem_wreathProd.2 ⟨τ, σ, hform⟩
    have hprime_comp : ∀ (c : Fin r) (x₀ y₀ : Fin m) (hne : x₀ ≠ y₀),
        E2E.IsPrimeGraph (symOrbGraph (prodCompGroup G' c) x₀ y₀ hne) := fun c x₀ y₀ hne =>
      f1_isPrimeGraph_of_isF1PartitionAS hPrimLit (hF1_comp c) hne
    obtain ⟨cand, hcand_mem, hcand_l, hcand_m, τ, ψ, hcoord⟩ :=
      findCartCandsP_complete_of_product_iso hO hO.fhs hLit.sabidussi hg hr
        (mMin := 2) (by simpa using hm2) ι hS_tr hBase hG'_wr hTrans hprime_comp
    have hcand_le : GalLab f ℓ ≤ cand.wrToPerm.range :=
      (coarsenCartCandsP_sound hO hO.fhs hg 2 hcand_mem).2.2.2.2
    let c₀_cand : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    have hord_cand : cand.m ^ 8 < Nat.card (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀_cand) := by
      by_contra hle_m8
      rw [not_lt] at hle_m8
      obtain ⟨gens, hrun, -⟩ := polySliceLiftP_complete_cor hO hO.fhs hops hlen hg hprim 8 2
        ⟨cand, hcand_mem, cand.hm, hle_m8⟩
      rw [hsl] at hrun
      cases hrun
    have hcomp_eq : PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀_cand =
        (prodCompGroup G' (τ c₀_cand)).map (permCongrHom (ψ c₀_cand).symm).toMonoidHom := by
      have hntm : Nontrivial (Fin m) :=
        Fintype.one_lt_card_iff_nontrivial.1 (by simp; omega)
      ext σ; simp only [Subgroup.mem_map]; constructor
      · intro hσ
        change σ ∈ CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀_cand at hσ
        rw [mem_coordCompGroup] at hσ; obtain ⟨w, hwG, hwc, rfl⟩ := hσ
        refine ⟨(ψ c₀_cand).permCongr (w.left c₀_cand), ?_, by ext x; simp [permCongrHom, Equiv.permCongr_apply]⟩
        refine ⟨permCongrHom ι (cand.wrToPerm w), ⟨cand.wrToPerm w, hwG, rfl⟩, τ.permCongr w.right,
          fun k => (ψ (τ.symm k)).symm.trans ((w.left (w.right (τ.symm k))).trans (ψ (w.right (τ.symm k)))),
          fun z k => ?_, by change τ (w.right (τ.symm (τ c₀_cand))) = τ c₀_cand; rw [τ.symm_apply_apply, hwc],
          by ext x; simp [hwc, Equiv.permCongr_apply]⟩
        have hz_c : ∀ j, cand.coord (ι.symm z) j = (ψ j).symm (z (τ j)) := fun j => by
          have h1 := hcoord (ι.symm z) j; rw [ι.apply_symm_apply] at h1; exact (ψ j).eq_symm_apply.2 h1.symm
        change ι (cand.wrToPerm w (ι.symm z)) (τ (w.right (τ.symm k))) = _
        rw [hcoord _ (w.right (τ.symm k))]
        have hwr : cand.coord (cand.wrToPerm w (ι.symm z)) (w.right (τ.symm k)) =
            w.left (w.right (τ.symm k)) (cand.coord (ι.symm z) (τ.symm k)) := by
          change cand.coord (cand.coordInv (vecHom cand.m cand.l w (cand.coord (ι.symm z)))) (w.right (τ.symm k)) = _
          rw [cand.coord_coordInv]; simp [vecHom_apply, vecAct]
        rw [hwr, hz_c (τ.symm k), τ.apply_symm_apply]; rfl
      · rintro ⟨h, ⟨_, ⟨π, hπG, rfl⟩, τg, σg, hf, hτg, rfl⟩, rfl⟩
        obtain ⟨w, hw⟩ := hcand_le hπG
        have hwc : w.right c₀_cand = c₀_cand := by
          by_contra hne
          obtain ⟨a₀, a₁, ha01⟩ := hntm.exists_pair_ne
          let c' : Fin cand.l := w.right⁻¹ c₀_cand
          have hc' : c' ≠ c₀_cand := fun h1 => hne ((congrArg w.right h1).symm.trans ((w.right).apply_symm_apply c₀_cand))
          let z₀ : Fin r → Fin m := fun _ => a₀
          let z₁ : Fin r → Fin m := Function.update z₀ (τ c') a₁
          have hz_c0 : z₁ (τ c₀_cand) = z₀ (τ c₀_cand) := Function.update_of_ne (fun h1 => hc' (τ.injective h1.symm)) a₁ z₀
          have hgz0 : permCongrHom ι π z₀ (τ c₀_cand) = σg (τ c₀_cand) (z₀ (τ c₀_cand)) := by
            have := hf z₀ (τ c₀_cand); rw [hτg] at this; exact this
          have hgz1 : permCongrHom ι π z₁ (τ c₀_cand) = σg (τ c₀_cand) (z₁ (τ c₀_cand)) := by
            have := hf z₁ (τ c₀_cand); rw [hτg] at this; exact this
          have hgz_eq : permCongrHom ι π z₀ (τ c₀_cand) = permCongrHom ι π z₁ (τ c₀_cand) := by rw [hgz0, hgz1, hz_c0]
          have hcalc : ∀ z : Fin r → Fin m, permCongrHom ι π z (τ c₀_cand) =
              ψ c₀_cand (w.left c₀_cand ((ψ c').symm (z (τ c')))) := fun z => by
            change ι (π (ι.symm z)) (τ c₀_cand) = _; rw [hcoord, ← hw]
            have hwr : cand.coord (cand.wrToPerm w (ι.symm z)) (w.right c') = w.left (w.right c') (cand.coord (ι.symm z) c') := by
              change cand.coord (cand.coordInv (vecHom cand.m cand.l w (cand.coord (ι.symm z)))) (w.right c') = _
              rw [cand.coord_coordInv]; simp [vecHom_apply, vecAct]
            have hwr' : w.right c' = c₀_cand := (w.right).apply_symm_apply c₀_cand
            rw [hwr'] at hwr; rw [hwr]; congr 2
            have hz_c' := hcoord (ι.symm z) c'; rw [ι.apply_symm_apply] at hz_c'
            exact (ψ c').eq_symm_apply.2 hz_c'.symm
          rw [hcalc z₀, hcalc z₁] at hgz_eq
          have hinj : Function.Injective (fun t : Fin m => ψ c₀_cand (w.left c₀_cand ((ψ c').symm t))) :=
            (ψ c₀_cand).injective.comp ((w.left c₀_cand).injective.comp (ψ c').symm.injective)
          have heq_a := hinj hgz_eq; simp only [z₀, z₁, Function.update_self] at heq_a; exact ha01 heq_a
        refine (mem_coordCompGroup cand (GalLab f ℓ) c₀_cand _).2 ⟨w, hw.symm ▸ hπG, hwc, ?_⟩
        ext x
        have hcalc_x : ι (π (ι.symm (fun k => ψ (τ.symm k) x))) (τ c₀_cand) = ψ c₀_cand (w.left c₀_cand x) := by
          rw [hcoord, ← hw]
          have hwr : cand.coord (cand.wrToPerm w (ι.symm (fun k => ψ (τ.symm k) x))) (w.right c₀_cand) =
              w.left (w.right c₀_cand) (cand.coord (ι.symm (fun k => ψ (τ.symm k) x)) c₀_cand) := by
            change cand.coord (cand.coordInv (vecHom cand.m cand.l w (cand.coord (ι.symm _)))) (w.right c₀_cand) = _
            rw [cand.coord_coordInv]; simp [vecHom_apply, vecAct]
          rw [hwc] at hwr; rw [hwr]
          have h0 := hcoord (ι.symm (fun k => ψ (τ.symm k) x)) c₀_cand
          rw [ι.apply_symm_apply, τ.symm_apply_apply] at h0; rw [(ψ c₀_cand).injective h0.symm]
        have hx' : ψ (τ.symm (τ c₀_cand)) x = ψ c₀_cand x := by rw [τ.symm_apply_apply c₀_cand]
        have hfx' := hf (fun k => ψ (τ.symm k) x) (τ c₀_cand); rw [hτg, hx'] at hfx'
        have h1 : ψ c₀_cand (w.left c₀_cand x) = σg (τ c₀_cand) (ψ c₀_cand x) := by
          rw [← hcalc_x]; exact hfx'
        congr 1
        change w.left c₀_cand x = (ψ c₀_cand).symm (σg (τ c₀_cand) (ψ c₀_cand x))
        exact (ψ c₀_cand).eq_symm_apply.2 h1
    have hF1_cand : IsF1PartitionAS (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀_cand) := by
      rw [hcomp_eq]; obtain ⟨a₀, b₀, e₀, ha₀, hb₀, hd8₀, hAlt₀, hTop₀⟩ := hF1_comp (τ c₀_cand)
      have hmap : ∀ K : Subgroup (Perm (Fin m)),
          (K.map (permCongrHom (ψ c₀_cand).symm).toMonoidHom).map
            (permCongrHom ((ψ c₀_cand).trans e₀)).toMonoidHom = K.map (permCongrHom e₀).toMonoidHom := fun K => by
        ext g; simp only [Subgroup.mem_map]; constructor
        · rintro ⟨_, ⟨h₀, hh0, rfl⟩, rfl⟩; exact ⟨h₀, hh0, by ext x; simp [permCongrHom, Equiv.permCongr_apply]⟩
        · rintro ⟨h₀, hh0, rfl⟩
          exact ⟨permCongrHom (ψ c₀_cand).symm h₀, ⟨h₀, hh0, rfl⟩, by ext x; simp [permCongrHom, Equiv.permCongr_apply]⟩
      refine ⟨a₀, b₀, (ψ c₀_cand).trans e₀, ha₀, hb₀, hd8₀, by rw [hmap]; exact hAlt₀, by rw [hmap]; exact hTop₀⟩
    obtain ⟨gens₀, hcand_run0, -⟩ :=
      paF1CandLiftP_complete hO hAut hPrimLit hops hlen hg hprim hcand_le hF1_cand hord_cand
    obtain ⟨gens, hfirst⟩ := firstSomeM_isSome hcand_mem hcand_run0
    obtain ⟨cand', hcand'_mem, hcand'_run⟩ := firstSomeM_eq_some hfirst
    have hcand'_le := (coarsenCartCandsP_sound hO hO.fhs hg 2 hcand'_mem).2.2.2.2
    exact ⟨gens, by simp only [Prog.run_bind, hfirst, Prog.run_pure'],
      paF1CandLiftP_sound hO hAut hPrimLit hops hg hprim hcand'_le hcand'_run⟩

private lemma buildSliceTowerP_of_paF1CompRecogP {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {cand : CartProdCand f.natDegree} {fc : F1CompData f.natDegree cand}
    (hrun : (paF1CompRecogP f a cand).run O = some fc) :
    0 < f.natDegree ∧ (buildSliceTowerP f a cand).run O = some fc.st := by
  unfold paF1CompRecogP at hrun
  by_cases hdeg : 0 < f.natDegree
  swap; · rw [ite_eq_left (by simp [hdeg]), Prog.run_pure'] at hrun; cases hrun
  have hdeg_pos : 0 < f.natDegree := hdeg
  rw [ite_eq_right (by simp [hdeg]), Prog.run_bind] at hrun
  cases hst_r : (buildSliceTowerP f a cand).run O with
  | none => rw [hst_r] at hrun; cases hrun
  | some st =>
    rw [hst_r] at hrun; simp only [Prog.run_bind] at hrun; let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ 8)).run O with
    | some _ => rw [hcut] at hrun; cases hrun
    | none =>
      rw [hcut] at hrun; simp only [Prog.run_bind] at hrun; set Ω₃ := coordTupleEnum cand.l cand.m 3; set N₃ := Ω₃.length
      cases hres3 : (firstSomeLabResP f a N₃ (N₃ * 4 * (f.natDegree + 1) + 1) ((List.range (N₃ ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx))).run O with
      | none => rw [hres3] at hrun; cases hrun
      | some triple3 =>
        rcases triple3 with ⟨lam₀, R₃, b₃⟩; rw [hres3] at hrun; simp only [Prog.run_bind] at hrun
        obtain ⟨O_glob, -, hO_run⟩ := firstSomeM_eq_some hrun; split_ifs at hO_run with hN2; · cases hO_run
        rw [Prog.run_bind] at hO_run; set P_glob := f1PairEnum cand O_glob; set N₂ := P_glob.length
        cases hpair : (firstSomeOrbitsFilterP f a N₂ (N₂ * 7 * (f.natDegree + 1) + 1) ((List.range (N₂ ^ 2 * 6 + 1)).map (· + 1)) (fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) P_glob.get (fun _ => true) id).run O with
        | none => rw [hpair] at hO_run; cases hO_run
        | some pairOrbs =>
          rw [hpair] at hO_run; dsimp only at hO_run; obtain ⟨blk, -, hblk_run⟩ := firstSomeM_eq_some hO_run
          dsimp only [f1GraphOfPairOrb] at hblk_run; erw [Prog.run_bind, run_graphComponentsP] at hblk_run; split_ifs at hblk_run with hd; · cases hblk_run
          rw [Prog.run_bind] at hblk_run
          split at hblk_run
          · cases hblk_run
          rename_i c₁ R_p b_p _
          rw [Prog.run_bind] at hblk_run
          split at hblk_run
          · cases hblk_run
          simp only [Prog.run_bind, Prog.run_pure'] at hblk_run
          obtain ⟨_, O₁, _, -, hchk, -⟩ := List.findSome?_eq_some_iff.1 hblk_run; unfold f1CheckParams at hchk
          obtain ⟨_, p, _, -, hp, -⟩ := List.findSome?_eq_some_iff.1 hchk; try dsimp only at hp
          split_ifs at hp with hpar hall <;> first | (cases hp; exact ⟨hdeg_pos, rfl⟩) | cases hp

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

theorem paF1CandLiftP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps} (hops : PAWreathLiftCostSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a (cand : CartProdCand f.natDegree), (paF1CandLiftP ops stage nf f a cand).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Krec, hKrec⟩ := paF1CompRecogP_cost hO hA; obtain ⟨Kst, hKst⟩ := buildSliceTowerP_cost hO hA
  let Bst : ℕ → ℕ := fun X => Kst * (X + 2) ^ Kst; obtain ⟨Ktop, hKtop⟩ := paTopGalP_cost_of hops ⟨Kst, fun _ => le_rfl⟩
  let Bq : ℕ → ℕ := fun X => X * (X * (X * (Bst X + 7) + Bst X + 12) + 5) + X * (X * (X * (Bst X + 7) + 5)) + X * Bst X
  obtain ⟨Kq, hKq⟩ := paQuotientLiftP_cost_of hops (by dsimp only [Bq]; polyB_auto : PolyB Bq) 2
  let U : ℕ → ℕ := fun X => Krec * (X + 2) ^ Krec + (Ktop * (X + 2) ^ Ktop + Kq * (X + 2) ^ Kq)
  obtain ⟨K, hK⟩ : PolyB U := by dsimp only [U]; polyB_auto
  refine ⟨K, fun f a cand => le_trans ?_ (hK (inSize f a))⟩
  unfold paF1CandLiftP; rw [Prog.cost_bind]; refine Nat.add_le_add (hKrec f a cand) ?_
  cases hrec : (paF1CompRecogP f a cand).run O with
  | none => simp
  | some fc =>
    dsimp only; split_ifs; · simp
    · cases halign : f1AlignAndGens? fc with
      | none => simp
      | some ab =>
        rcases ab with ⟨coordAlign, baseGens⟩; dsimp only; rw [Prog.cost_bind]
        obtain ⟨hdeg, hst_r⟩ := buildSliceTowerP_of_paF1CompRecogP hrec; have hst_bnd := (hKst f a cand).2 fc.st hst_r
        refine Nat.add_le_add (hKtop f a cand fc.st.tower hst_bnd.2.2.1) ?_
        cases htop : (paTopGalP ops stage nf f a cand fc.st.tower).run O with
        | none => simp
        | some topGens =>
          dsimp only; exact hKq f a cand fc.st.tower coordAlign topGens baseGens 2
            (slpSum_le_of_sliceTower_cost hdeg hst_bnd.1 hst_bnd.2.1 hst_bnd.2.2.2.1 coordAlign)
theorem paF1BranchProgWith_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps} (hops : PAWreathLiftCostSpec O stage nf ops) :
    ∃ K : ℕ, ∀ f a, (paF1BranchProgWith ops stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Ksl, hKsl⟩ := polySliceLiftP_cost_of_cost hO hA hops 8 2
  obtain ⟨Kc, hKc⟩ := coarsenCartCandsP_cost hO hA; obtain ⟨Kl, hKl⟩ := paF1CandLiftP_cost hO hA hops
  let U : ℕ → ℕ := fun X => Ksl * (X + 2) ^ Ksl + (Kc * (X + 2) ^ Kc + Kc * (X + 2) ^ Kc * (Kl * (X + 2) ^ Kl))
  obtain ⟨K, hK⟩ : PolyB U := by dsimp only [U]; polyB_auto
  refine ⟨K, fun f a => le_trans ?_ (hK (inSize f a))⟩
  unfold paF1BranchProgWith; rw [Prog.cost_bind]; refine Nat.add_le_add (hKsl f a) ?_
  cases hsl : (polySliceLiftP ops stage nf 8 2 f a).run O with
  | some _ => simp
  | none =>
    dsimp only; rw [Prog.cost_bind]; refine Nat.add_le_add (hKc f a 2).1 ?_
    exact (CartProdCore.cost_firstSomeM_le O _ _ fun cand _ => hKl f a cand).trans (Nat.mul_le_mul_right _ (hKc f a 2).2)

/-- `IsPABranchAlg IsPAF1Comp` contract for `paF1BranchProgWith ops stage nf`. -/
theorem paF1BranchProgWith_isPABranchAlg (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → PAWreathLiftCorrectSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → PAWreathLiftCostSpec O stage nf ops)
    (hlen : ∀ O, Level0Spec O → PATopGalLenBound O stage nf ops 2) :
    IsPABranchAlg IsPAF1Comp (paF1BranchProgWith ops stage nf) := fun O hO =>
  ⟨fun hAut hLit hPrimLit _f _a _ℓ hg hprim =>
    ⟨fun _gens hrun => paF1BranchProgWith_sound hO hAut hPrimLit (hcor O hO hPrimLit) hg hprim hrun,
     fun _ hF1 => let ⟨gens, hrun, _⟩ :=
       paF1BranchProgWith_complete hO hAut hLit hPrimLit (hcor O hO hPrimLit) (hlen O hO) hg hprim hF1; ⟨gens, hrun⟩⟩,
   fun hA => paF1BranchProgWith_cost hO hA (hcost O hO hA)⟩

theorem paF1BranchProg_sound {O : GOracle} (hO : Level0Spec O) (hAut : AutAlternating)
    (hPrimLit : PrimitiveLiterature) {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (paF1BranchProg stage nf f a).run O = some gens) : genGroup gens = GalLab f ℓ :=
  paF1BranchProgWith_sound hO hAut hPrimLit (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2) hg hprim hrun
theorem paF1BranchProg_complete {O : GOracle} (hO : Level0Spec O) (hAut : AutAlternating)
    (hLit : Literature) (hPrimLit : PrimitiveLiterature) {stage : RootStageProg} {nf : NFSubProg}
    (himp : SingleExpImpLargeSpec O stage nf) (hcase2 : Case2WreathLiftCorrectFull O stage nf)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hF1 : IsPAF1Comp f ℓ) :
    ∃ gens, (paF1BranchProg stage nf f a).run O = some gens ∧ genGroup gens = GalLab f ℓ :=
  paF1BranchProgWith_complete hO hAut hLit hPrimLit (paWreathLiftOps_correctSpec hO hPrimLit himp hcase2)
    (paWreathLiftOps_paTopGalP_len_le O stage nf) hg hprim hF1
theorem paF1BranchProg_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} (hnf : CitedNFSubAlg nf) :
    ∃ K : ℕ, ∀ f a, (paF1BranchProg stage nf f a).cost O ≤ K * (inSize f a + 2) ^ K :=
  paF1BranchProgWith_cost hO hA (paWreathLiftOps_costSpec hO hA hnf)
/-- Concrete `IsPABranchAlg IsPAF1Comp` contract for `paF1BranchProg stage nf`
(open upstream obligations for correctness: `SingleExpImpLargeSpec`, `Case2WreathLiftCorrectFull`). -/
theorem paF1BranchProg_isPABranchAlg (stage : RootStageProg) (nf : NFSubProg) (hnf : CitedNFSubAlg nf)
    (himp : ∀ O, Level0Spec O → SingleExpImpLargeSpec O stage nf)
    (hcase2 : ∀ O, Level0Spec O → Case2WreathLiftCorrectFull O stage nf) :
    IsPABranchAlg IsPAF1Comp (paF1BranchProg stage nf) :=
  paF1BranchProgWith_isPABranchAlg paWreathLiftOps stage nf
    (fun O hO hPrimLit => paWreathLiftOps_correctSpec hO hPrimLit (himp O hO) (hcase2 O hO))
    (fun O hO hA => paWreathLiftOps_costSpec hO hA hnf) (fun O _ => paWreathLiftOps_paTopGalP_len_le O stage nf)
end SoundCompleteCost
end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

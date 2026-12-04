import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.AffineHeringBridge
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebra
import GaloisGroups.E2E.Classical.OuterQuotient
import GaloisGroups.E2E.Primitive.ClassicalCert

set_option autoImplicit false

/-!
# Tier-1 Affine `PA` Linking and Normalizer Lift (`PhaseB_PA_Classical.AffineLinkingL1L2`)

The group-theoretic linking steps of the affine `PA` branch, over the wreath-product API of
`PhaseA_TW_HC_CD.ProductAlgebra`:

* `blockEmb c`: the coordinate embedding `Perm Δ →* Perm (Fin l → Δ)` of the `c`-th block;
* `baseGroup_two_eq_sup`: the two-block base group is the join of the two coordinate embeddings;
* `paStepL1LinkP`: the L1 link program, closing component generators under conjugation by block
  movers, with soundness, base-group containment, a two-block generation theorem and a `PolyB` cost
  bound;
* `paStepL2NormalizerLiftP`: the L2 normalizer-lift program, closing `M₀`-generators under
  conjugation by ambient generators, with soundness and a `PolyB` cost bound;
* `stepL2_ker_piOut_eq_M0_mul_center`: the affine kernel identity: the kernel of the outer
  projection `AΓL(V) → PΓL(V)` is the translations times the scalars.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open scoped LinearAlgebra.Projectivization Pointwise

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first
    | assumption | exact polyB_id | exact polyB_const _
    | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

/-! ## Section 1: Coordinate block embeddings -/

section BlockEmbedding

/-- The coordinate embedding `Perm Δ →* Perm (Fin l → Δ)` acting on the `c`-th block. -/
def blockEmb {m l : ℕ} (c : Fin l) : Perm (Fin m) →* Perm (Fin l → Fin m) where
  toFun s := baseHom (Fin m) l (Function.update 1 c s)
  map_one' := by
    have h1 : Function.update (1 : Fin l → Perm (Fin m)) c 1 = 1 := by
      ext j
      by_cases hj : j = c <;> simp [Function.update, hj]
    rw [h1, map_one]
  map_mul' a b := by
    refine Equiv.ext fun z => funext fun i => ?_
    by_cases hi : i = c
    · subst hi
      simp [baseHom_apply, Function.update]
    · simp [baseHom_apply, Function.update, hi]

/-- The `c`-th block embedding lands in the base group. -/
theorem blockEmb_mem_baseGroup {m l : ℕ} {H : Subgroup (Perm (Fin m))} {c : Fin l}
    {h : Perm (Fin m)} (hh : h ∈ H) : blockEmb c h ∈ baseGroup H l := by
  refine mem_baseGroup.2 ⟨Function.update 1 c h, fun j => ?_, rfl⟩
  by_cases hj : j = c
  · subst hj
    simpa [Function.update] using hh
  · simp [Function.update, hj, H.one_mem]

/-- The two-block base group is the join of the two coordinate embeddings. -/
theorem baseGroup_two_eq_sup {m : ℕ} (H : Subgroup (Perm (Fin m))) :
    baseGroup H 2 = H.map (blockEmb (0 : Fin 2)) ⊔ H.map (blockEmb (1 : Fin 2)) := by
  refine le_antisymm ?_ ?_
  · intro g hg
    obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hg
    have hprod : baseHom (Fin m) 2 σ = blockEmb 0 (σ 0) * blockEmb 1 (σ 1) := by
      refine Equiv.ext fun z => funext fun i => ?_
      fin_cases i <;>
        simp [blockEmb, baseHom_apply, Function.update, Fin.isValue]
    rw [hprod]
    exact Subgroup.mul_mem _
      (Subgroup.mem_sup_left (Subgroup.mem_map_of_mem (blockEmb 0) (hσ 0)))
      (Subgroup.mem_sup_right (Subgroup.mem_map_of_mem (blockEmb 1) (hσ 1)))
  · refine sup_le ?_ ?_
    · rintro _ ⟨h, hh, rfl⟩
      exact blockEmb_mem_baseGroup hh
    · rintro _ ⟨h, hh, rfl⟩
      exact blockEmb_mem_baseGroup hh

end BlockEmbedding

/-! ## Section 2: L1 link program -/

section LinkProg

variable {O : GOracle}

/-- **L1 linking (`paStepL1LinkP`)**: emits the component generators, then every conjugate
`w * g * w⁻¹` of a component generator `g` by a block mover `w`.

Uncharged local steps: the double traversal of `movers × baseGens` (charged via `stepsLinP`). -/
def paStepL1LinkP (f : ℤ[X]) (a : List (ℚ × ℚ)) (baseGens movers : List (Perm (Fin f.natDegree))) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  stepsLinP (baseGens.length * movers.length + baseGens.length + 3)
  pure (some (baseGens ++ movers.flatMap fun w => baseGens.map fun g => w * g * w⁻¹))

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.blockEmb
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL1LinkP

/-- Run equation of `paStepL1LinkP`. -/
theorem paStepL1LinkP_run (f : ℤ[X]) (a : List (ℚ × ℚ))
    (baseGens movers : List (Perm (Fin f.natDegree))) :
    (paStepL1LinkP f a baseGens movers).run O =
      some (baseGens ++ movers.flatMap fun w => baseGens.map fun g => w * g * w⁻¹) := by
  simp only [paStepL1LinkP, Prog.run_bind, run_stepsLinP, Prog.run_pure']

/-- Soundness of the link: the output generates no more than the input generators. -/
theorem paStepL1LinkP_sound (f : ℤ[X]) (a : List (ℚ × ℚ))
    (baseGens movers : List (Perm (Fin f.natDegree))) {out : List (Perm (Fin f.natDegree))}
    (hrun : (paStepL1LinkP f a baseGens movers).run O = some out) :
    genGroup out ≤ genGroup (baseGens ++ movers) := by
  rw [paStepL1LinkP_run, Option.some.injEq] at hrun
  subst hrun
  rw [genGroup, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact Subgroup.subset_closure (List.mem_append.2 (Or.inl hx))
  · obtain ⟨w, hw, hgw⟩ := List.mem_flatMap.1 hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hgw
    have hW : w ∈ genGroup (baseGens ++ movers) :=
      Subgroup.subset_closure (List.mem_append.2 (Or.inr hw))
    have hG : g ∈ genGroup (baseGens ++ movers) :=
      Subgroup.subset_closure (List.mem_append.2 (Or.inl hg))
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hW hG) (Subgroup.inv_mem _ hW)

/-- Conjugating a base-group element by a product-group element stays in the base group. -/
theorem baseGroup_conj_productGroup {m l : ℕ} {H : Subgroup (Perm (Fin m))}
    {g x : Perm (Fin l → Fin m)} (hg : g ∈ productGroup H l) (hx : x ∈ baseGroup H l) :
    g * x * g⁻¹ ∈ baseGroup H l := by
  obtain ⟨τ, ρ, hρ, hgf⟩ := mem_productGroup.1 hg
  obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hx
  rw [baseHom_conj_productForm hgf]
  refine mem_baseGroup.2 ⟨fun j => ρ (τ⁻¹ j) * σ (τ⁻¹ j) * (ρ (τ⁻¹ j))⁻¹, fun j => ?_, rfl⟩
  exact H.mul_mem (H.mul_mem (hρ _) (hσ _)) (H.inv_mem (hρ _))

/-- The link keeps the generated group inside the base group, transported along a block
equivalence `e`. -/
theorem paStepL1LinkP_le_baseGroup {f : ℤ[X]} {a : List (ℚ × ℚ)} {l m : ℕ}
    (e : Fin f.natDegree ≃ (Fin l → Fin m)) (H : Subgroup (Perm (Fin m)))
    (baseGens movers : List (Perm (Fin f.natDegree))) {out : List (Perm (Fin f.natDegree))}
    (hrun : (paStepL1LinkP f a baseGens movers).run O = some out)
    (hbase : ∀ g ∈ baseGens,
      g ∈ (baseGroup H l).map (Equiv.permCongrHom e).symm.toMonoidHom)
    (hmov : ∀ w ∈ movers,
      w ∈ (productGroup H l).map (Equiv.permCongrHom e).symm.toMonoidHom) :
    genGroup out ≤ (baseGroup H l).map (Equiv.permCongrHom e).symm.toMonoidHom := by
  rw [paStepL1LinkP_run, Option.some.injEq] at hrun
  subst hrun
  rw [genGroup, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hbase x hx
  · obtain ⟨w, hw, hgw⟩ := List.mem_flatMap.1 hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hgw
    obtain ⟨w', hw', rfl⟩ := Subgroup.mem_map.1 (hmov w hw)
    obtain ⟨g'', hg'', rfl⟩ := Subgroup.mem_map.1 (hbase g hg)
    have hconj := baseGroup_conj_productGroup hw' hg''
    have hmapped : (Equiv.permCongrHom e).symm (w' * g'' * w'⁻¹) ∈
        (baseGroup H l).map (Equiv.permCongrHom e).symm.toMonoidHom :=
      Subgroup.mem_map_of_mem _ hconj
    have heq : (Equiv.permCongrHom e).symm (w' * g'' * w'⁻¹) =
        (Equiv.permCongrHom e).symm w' * (Equiv.permCongrHom e).symm g'' *
          ((Equiv.permCongrHom e).symm w')⁻¹ := by
      simp only [map_mul, map_inv]
    rwa [heq] at hmapped

/-- Uniform `PolyB` cost bound for `paStepL1LinkP`. -/
theorem paStepL1LinkP_cost (hO : Level0Spec O) {B_s B_m : ℕ → ℕ} (hB_s : PolyB B_s)
    (hB_m : PolyB B_m) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (baseGens movers : List (Perm (Fin f.natDegree))),
      baseGens.length ≤ B_s (inSize f a) → movers.length ≤ B_m (inSize f a) →
      (paStepL1LinkP f a baseGens movers).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_s X * B_m X + B_s X + 3
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a baseGens movers hs hm => ?_⟩
  have hk : baseGens.length * movers.length + baseGens.length + 3 ≤ S (inSize f a) := by
    have h1 : baseGens.length * movers.length ≤ B_s (inSize f a) * B_m (inSize f a) :=
      Nat.mul_le_mul hs hm
    dsimp only [S]
    omega
  have hcost : (stepsLinP (baseGens.length * movers.length + baseGens.length + 3)).cost O ≤
      G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paStepL1LinkP f a baseGens movers).cost O
      ≤ (stepsLinP (baseGens.length * movers.length + baseGens.length + 3)).cost O := by
        unfold paStepL1LinkP
        rw [Prog.cost_bind]
        simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

/-! ## Section 3: two-block generation -/

/-- Conjugating a block embedding by a product-form permutation: the result is the block embedding
of the conjugated component. -/
theorem blockEmb_conj_productForm {m : ℕ} (g : Perm (Fin 2 → Fin m)) (τ : Perm (Fin 2))
    (ρ : Fin 2 → Perm (Fin m)) (hgf : ∀ z i, g z (τ i) = ρ i (z i)) (σ : Perm (Fin m))
    (hc : τ 0 = 1) :
    g * blockEmb (0 : Fin 2) σ * g⁻¹ = blockEmb 1 (ρ 0 * σ * (ρ 0)⁻¹) := by
  show g * baseHom (Fin m) 2 (Function.update 1 (0 : Fin 2) σ) * g⁻¹ =
    baseHom (Fin m) 2 (Function.update 1 (1 : Fin 2) (ρ 0 * σ * (ρ 0)⁻¹))
  rw [baseHom_conj_productForm hgf]
  congr 1
  funext j
  by_cases hj : j = 1
  · subst hj
    rw [Function.update_self]
    have hpre : τ⁻¹ 1 = 0 := by
      rw [Perm.inv_eq_iff_eq]
      exact hc.symm
    rw [hpre, Function.update_self]
  · have hpre : τ⁻¹ j ≠ 0 := by
      intro hz
      have h0j : j = τ 0 := by
        rw [← hz]
        exact (Equiv.apply_symm_apply τ j).symm
      exact hj (by rw [hc] at h0j; exact h0j)
    rw [Function.update_of_ne hpre, Function.update_of_ne hj]
    simp

/-- **Two-block linking generation (`paStepL1LinkP_generate_two`)**: if the component generators of
`H` sit in block `0`, and the movers include a block-fixing element and a block-swapping element
with coefficients in `H`, then the transported two-block base group is contained in the group
generated by the movers together with the link output. -/
theorem paStepL1LinkP_generate_two {f : ℤ[X]} {a : List (ℚ × ℚ)} {m : ℕ}
    (e : Fin f.natDegree ≃ (Fin 2 → Fin m)) (H : Subgroup (Perm (Fin m)))
    (sGens : List (Perm (Fin m))) (hH : H = genGroup sGens)
    (baseGens movers : List (Perm (Fin f.natDegree)))
    (hbase : baseGens = sGens.map fun s =>
      (Equiv.permCongrHom e).symm (blockEmb (0 : Fin 2) s))
    (w0 w1 : Perm (Fin f.natDegree)) (hw0 : w0 ∈ movers) (hw1 : w1 ∈ movers)
    (τ0 τ1 : Perm (Fin 2)) (ρ0 ρ1 : Fin 2 → Perm (Fin m))
    (h0 : ∀ z i, (Equiv.permCongrHom e) w0 z (τ0 i) = ρ0 i (z i)) (hρ0 : ∀ i, ρ0 i ∈ H)
    (h1 : ∀ z i, (Equiv.permCongrHom e) w1 z (τ1 i) = ρ1 i (z i)) (hρ1 : ∀ i, ρ1 i ∈ H)
    (hτ0 : τ0 0 = 0) (hτ1 : τ1 0 = 1) :
    (baseGroup H 2).map (Equiv.permCongrHom e).symm.toMonoidHom ≤
      genGroup (movers ++ (baseGens ++
        movers.flatMap fun w => baseGens.map fun g => w * g * w⁻¹)) := by
  set ψ : Perm (Fin 2 → Fin m) ≃* Perm (Fin f.natDegree) := (Equiv.permCongrHom e).symm with hψ
  set emb0 : Perm (Fin m) →* Perm (Fin f.natDegree) := ψ.toMonoidHom.comp (blockEmb 0)
  set emb1 : Perm (Fin m) →* Perm (Fin f.natDegree) := ψ.toMonoidHom.comp (blockEmb 1)
  set out := movers ++ (baseGens ++
    movers.flatMap fun w => baseGens.map fun g => w * g * w⁻¹)
  have hbase_mem : ∀ s ∈ sGens, emb0 s ∈ genGroup out := fun s hs => by
    have hb : emb0 s ∈ baseGens := by
      rw [hbase]
      exact List.mem_map.2 ⟨s, hs, rfl⟩
    exact Subgroup.subset_closure (List.mem_append.2 (Or.inr (List.mem_append.2 (Or.inl hb))))
  have hmov_mem : ∀ w ∈ movers, w ∈ genGroup out := fun w hw =>
    Subgroup.subset_closure (List.mem_append.2 (Or.inl hw))
  have hconj : ∀ s : Perm (Fin m), w1 * emb0 s * w1⁻¹ = emb1 (ρ1 0 * s * (ρ1 0)⁻¹) := by
    intro s
    have h1' : ∀ z i, (ψ.symm w1 : Perm (Fin 2 → Fin m)) z (τ1 i) = ρ1 i (z i) := h1
    have hβ := blockEmb_conj_productForm (ψ.symm w1) τ1 ρ1 h1' s hτ1
    have hcongr := congrArg ψ hβ
    simpa [emb0, emb1, map_mul, map_inv] using hcongr
  have hmapH : H.map (MulAut.conj (ρ1 0)).toMonoidHom = H := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      change ρ1 0 * x * (ρ1 0)⁻¹ ∈ H
      exact H.mul_mem (H.mul_mem (hρ1 0) hx) (H.inv_mem (hρ1 0))
    · intro x hx
      refine ⟨(ρ1 0)⁻¹ * x * ((ρ1 0)⁻¹)⁻¹, ?_, ?_⟩
      · exact H.mul_mem (H.mul_mem (H.inv_mem (hρ1 0)) hx) (H.inv_mem (H.inv_mem (hρ1 0)))
      · change ρ1 0 * ((ρ1 0)⁻¹ * x * ((ρ1 0)⁻¹)⁻¹) * (ρ1 0)⁻¹ = x
        group
  have hgen : H = genGroup (sGens.map fun s => ρ1 0 * s * (ρ1 0)⁻¹) := by
    rw [← hmapH, hH, genGroup, MonoidHom.map_closure, genGroup]
    congr 1
    ext x
    simp [MulAut.conj_apply, List.mem_map]
  have h1gen : H.map emb1 ≤ genGroup out := by
    have hmap : H.map emb1 =
        genGroup ((sGens.map fun s => ρ1 0 * s * (ρ1 0)⁻¹).map emb1) := by
      rw [hgen, genGroup, MonoidHom.map_closure, genGroup]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
    rw [hmap, genGroup, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    rw [← hconj s]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmov_mem w1 hw1) (hbase_mem s hs))
      (Subgroup.inv_mem _ (hmov_mem w1 hw1))
  have h0gen : H.map emb0 ≤ genGroup out := by
    have hmap : H.map emb0 = genGroup (sGens.map emb0) := by
      rw [hH, genGroup, MonoidHom.map_closure, genGroup]
      congr 1
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, List.mem_map]
    rw [hmap, genGroup, Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    exact hbase_mem s hs
  have hbase_eq : (baseGroup H 2).map ψ.toMonoidHom = H.map emb0 ⊔ H.map emb1 := by
    rw [baseGroup_two_eq_sup, Subgroup.map_sup]
    congr 1 <;> rw [Subgroup.map_map] <;> rfl
  rw [hbase_eq]
  exact sup_le h0gen h1gen

end LinkProg

/-! ## Section 4: L2 normalizer lift -/

section NormalizerLift

variable {O : GOracle}

/-- **L2 normalizer lift (`paStepL2NormalizerLiftP`)**: emits the `M₀`-generators and every
conjugate `g * m * g⁻¹` of an `M₀`-generator by an ambient generator `g`.

Uncharged local steps: the double traversal of `gGens × mGens` (charged via `stepsLinP`). -/
def paStepL2NormalizerLiftP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (mGens gGens : List (Perm (Fin f.natDegree))) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  stepsLinP (mGens.length * gGens.length + mGens.length + 3)
  pure (some (mGens ++ gGens.flatMap fun g => mGens.map fun m => g * m * g⁻¹))

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paStepL2NormalizerLiftP

/-- Run equation of `paStepL2NormalizerLiftP`. -/
theorem paStepL2NormalizerLiftP_run (f : ℤ[X]) (a : List (ℚ × ℚ))
    (mGens gGens : List (Perm (Fin f.natDegree))) :
    (paStepL2NormalizerLiftP f a mGens gGens).run O =
      some (mGens ++ gGens.flatMap fun g => mGens.map fun m => g * m * g⁻¹) := by
  simp only [paStepL2NormalizerLiftP, Prog.run_bind, run_stepsLinP, Prog.run_pure']

/-- Soundness of the normalizer lift: the output generates no more than the input generators. -/
theorem paStepL2NormalizerLiftP_sound (f : ℤ[X]) (a : List (ℚ × ℚ))
    (mGens gGens : List (Perm (Fin f.natDegree))) {out : List (Perm (Fin f.natDegree))}
    (hrun : (paStepL2NormalizerLiftP f a mGens gGens).run O = some out) :
    genGroup out ≤ genGroup (mGens ++ gGens) := by
  rw [paStepL2NormalizerLiftP_run, Option.some.injEq] at hrun
  subst hrun
  rw [genGroup, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact Subgroup.subset_closure (List.mem_append.2 (Or.inl hx))
  · obtain ⟨g, hg, hgm⟩ := List.mem_flatMap.1 hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hgm
    have hG : g ∈ genGroup (mGens ++ gGens) :=
      Subgroup.subset_closure (List.mem_append.2 (Or.inr hg))
    have hM : m ∈ genGroup (mGens ++ gGens) :=
      Subgroup.subset_closure (List.mem_append.2 (Or.inl hm))
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hG hM) (Subgroup.inv_mem _ hG)

/-- The normalizer lift keeps the generated group inside a subgroup `M₀` stable under conjugation
by the ambient generators. -/
theorem paStepL2NormalizerLiftP_le_normal (f : ℤ[X]) (a : List (ℚ × ℚ))
    (mGens gGens : List (Perm (Fin f.natDegree))) {out : List (Perm (Fin f.natDegree))}
    (hrun : (paStepL2NormalizerLiftP f a mGens gGens).run O = some out)
    (M₀ : Subgroup (Perm (Fin f.natDegree))) (hM : ∀ m ∈ mGens, m ∈ M₀)
    (hN : ∀ g ∈ gGens, ∀ m ∈ M₀, g * m * g⁻¹ ∈ M₀) :
    genGroup out ≤ M₀ := by
  rw [paStepL2NormalizerLiftP_run, Option.some.injEq] at hrun
  subst hrun
  rw [genGroup, Subgroup.closure_le]
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  rw [List.mem_append] at hx
  rcases hx with hx | hx
  · exact hM x hx
  · obtain ⟨g, hg, hgm⟩ := List.mem_flatMap.1 hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hgm
    exact hN g hg m (hM m hm)

/-- Uniform `PolyB` cost bound for `paStepL2NormalizerLiftP`. -/
theorem paStepL2NormalizerLiftP_cost (hO : Level0Spec O) {B_m B_g : ℕ → ℕ} (hB_m : PolyB B_m)
    (hB_g : PolyB B_g) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (mGens gGens : List (Perm (Fin f.natDegree))),
      mGens.length ≤ B_m (inSize f a) → gGens.length ≤ B_g (inSize f a) →
      (paStepL2NormalizerLiftP f a mGens gGens).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K0, hK0⟩ := hO.cost
  let S : ℕ → ℕ := fun X => B_m X * B_g X + B_m X + 3
  let G : ℕ → ℕ := fun X => S X * (K0 * 3 ^ K0)
  obtain ⟨K, hK⟩ : PolyB G := by
    dsimp only [G]
    polyB_auto
  refine ⟨K, fun f a mGens gGens hm hg => ?_⟩
  have hk : mGens.length * gGens.length + mGens.length + 3 ≤ S (inSize f a) := by
    have h1 : mGens.length * gGens.length ≤ B_m (inSize f a) * B_g (inSize f a) :=
      Nat.mul_le_mul hm hg
    dsimp only [S]
    omega
  have hcost : (stepsLinP (mGens.length * gGens.length + mGens.length + 3)).cost O ≤
      G (inSize f a) :=
    (cost_stepsLinP (O := O) hK0 _).trans (Nat.mul_le_mul_right _ hk)
  calc (paStepL2NormalizerLiftP f a mGens gGens).cost O
      ≤ (stepsLinP (mGens.length * gGens.length + mGens.length + 3)).cost O := by
        unfold paStepL2NormalizerLiftP
        rw [Prog.cost_bind]
        simp
    _ ≤ G (inSize f a) := hcost
    _ ≤ K * (inSize f a + 2) ^ K := hK _

end NormalizerLift

/-! ## Section 5: the affine outer kernel identity -/

section OuterKernel

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]

/-- `ΓL(V)` sits inside `AΓL(V)` (zero translation). -/
theorem GammaL_le_AGammaL : GammaL K V ≤ AGammaL K V := by
  intro g hg
  exact ⟨g, hg, 0, fun x => (add_zero _).symm⟩

/-- The inclusion `ΓL(V) →* AΓL(V)` (zero translation). -/
def gammaLToAGammaL : GammaL K V →* AGammaL K V where
  toFun g := ⟨g, GammaL_le_AGammaL (K := K) (V := V) g.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The scalar subgroup inside `AΓL(V)`. -/
def paAffScalarSub : Subgroup (AGammaL K V) :=
  (scalarHom K V).range.map (gammaLToAGammaL (K := K) (V := V))

/-- The outer projection `AΓL(V) → PΓL(V)`: the projective action of the linear part. -/
noncomputable def paAffProjOutHom (hd : 2 ≤ Module.finrank K V) : AGammaL K V →* Perm (ℙ K V) :=
  (projHom K V).comp (linHom (K := K) (V := V))

/-- **The affine kernel identity (`stepL2_ker_piOut_eq_M0_mul_center`)**: the kernel of the outer
projection `AΓL(V) → PΓL(V)` is the join of the translation group `M₀ = T(V)` and the scalar
central subgroup `Z ≅ Kˣ`, i.e. `M₀` times the center of the linear part. -/
theorem stepL2_ker_piOut_eq_M0_mul_center (hd : 2 ≤ Module.finrank K V) :
    (paAffProjOutHom (K := K) (V := V) hd).ker =
      (paAffTransGroup V).subgroupOf (AGammaL K V) ⊔
        paAffScalarSub (K := K) (V := V) := by
  ext g
  constructor
  · intro hg
    have hgker : linHom (K := K) (V := V) g ∈ (projHom K V).ker := hg
    rw [gammaL_ker_projHom_eq_scalars hd] at hgker
    obtain ⟨c, hc⟩ := hgker
    have hc' : (scalarHom K V c : Perm V) = linPerm (g : Perm V) := congrArg Subtype.val hc
    have hglin := (mem_AGammaL_iff.1 g.2).2
    have hT_mem : (⟨Equiv.addRight ((g : Perm V) 0),
        paAffTransGroup_le_AGammaL K V ⟨(g : Perm V) 0, rfl⟩⟩ : AGammaL K V) ∈
        (paAffTransGroup V).subgroupOf (AGammaL K V) := by
      rw [Subgroup.mem_subgroupOf]
      exact ⟨_, rfl⟩
    have hZ_mem : gammaLToAGammaL (K := K) (V := V) (scalarHom K V c) ∈
        paAffScalarSub (K := K) (V := V) :=
      Subgroup.mem_map_of_mem _ ⟨c, rfl⟩
    have hdecomp : g = ⟨Equiv.addRight ((g : Perm V) 0),
        paAffTransGroup_le_AGammaL K V ⟨(g : Perm V) 0, rfl⟩⟩ *
        gammaLToAGammaL (K := K) (V := V) (scalarHom K V c) := by
      apply Subtype.ext
      show (g : Perm V) = Equiv.addRight ((g : Perm V) 0) * (scalarHom K V c : Perm V)
      ext x
      calc (g : Perm V) x = affPerm (linPerm (g : Perm V)) ((g : Perm V) 0) x :=
            congrArg (fun p : Perm V => p x) hglin
        _ = linPerm (g : Perm V) x + (g : Perm V) 0 := by rw [affPerm_apply]
        _ = (scalarHom K V c : Perm V) x + (g : Perm V) 0 := by rw [← hc']
        _ = (Equiv.addRight ((g : Perm V) 0) * (scalarHom K V c : Perm V)) x := by
              rw [Perm.mul_apply]
              rfl
    rw [hdecomp]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hT_mem) (Subgroup.mem_sup_right hZ_mem)
  · intro hg
    have hnormal : ((paAffTransGroup V).subgroupOf (AGammaL K V)).Normal :=
      paAffTransGroup_normal_AGammaL K V
    have hmem : (g : AGammaL K V) ∈
        ((paAffTransGroup V).subgroupOf (AGammaL K V) : Set (AGammaL K V)) *
          (paAffScalarSub (K := K) (V := V) : Set (AGammaL K V)) := by
      rw [← Subgroup.normal_mul ((paAffTransGroup V).subgroupOf (AGammaL K V))
        (paAffScalarSub (K := K) (V := V))]
      exact hg
    obtain ⟨t, ht, s, hs, hts⟩ := hmem
    have ht1 : linPerm (t : Perm V) = 1 := by
      have ht' : (t : Perm V) ∈ paAffTransGroup V := ht
      obtain ⟨v, hv⟩ := ht'
      rw [hv]
      ext x
      simp [linPerm_apply, Perm.mul_apply]
    obtain ⟨u, hu, hcu⟩ := Subgroup.mem_map.1 hs
    obtain ⟨c, rfl⟩ := hu
    have hs1 : linPerm (s : Perm V) = (scalarHom K V c : Perm V) := by
      have hs_eq : (s : Perm V) = (scalarHom K V c : Perm V) := by
        rw [← hcu]
        rfl
      rw [hs_eq]
      ext x
      have h0 : (scalarHom K V c : Perm V) 0 = 0 := GammaL_map_zero K V (scalarHom K V c).2
      simp [linPerm_apply, h0]
    show linHom (K := K) (V := V) g ∈ (projHom K V).ker
    rw [gammaL_ker_projHom_eq_scalars hd]
    have hgts : linPerm (g : Perm V) = linPerm (t : Perm V) * linPerm (s : Perm V) := by
      have hmul : linPerm ((t * s : AGammaL K V) : Perm V) =
          linPerm (t : Perm V) * linPerm (s : Perm V) :=
        congrArg Subtype.val (map_mul (linHom (K := K) (V := V)) t s)
      rw [← hts]
      exact hmul
    refine ⟨c, Subtype.ext ?_⟩
    show (scalarHom K V c : Perm V) = linPerm (g : Perm V)
    rw [hgts, ht1, hs1, one_mul]

end OuterKernel

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SoundDispatch
import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SocleCert
import GaloisGroups.E2E.Primitive.PaperCore.Dispatch.GraphOrientation
import GaloisGroups.E2E.Primitive.PaperCore.AffineKernels.AffineChar2AndTensor
import GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.CosetTransportAndBounds
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Module.Equiv.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Unconditional affine, tensor, and flag/antiflag socle certification

`GaloisGroups.E2E.Primitive.PaperCore.DeepProofs.AffineSocleSoundness`

This module formalizes the V6 unconditional soundness chain proving
`RecognitionTests_i(G) → S_i ≤ G ≤ A_i → DispatchReturnsG` without circular
reliance on completeness (`prop:rd-affine`) and without assuming linear
transitivity `H ∩ PGL_d(q)` in the flag/antiflag branches.

## Main results

### 1. Unconditional affine containment (`Accept_affine → G ≤ AGL(V) ∧ G_0 ≤ GL(V)`)

* `AGL`, `GLPerm`, `TranslationSubgroup`: the affine, linear, and translation subgroups
  of `Equiv.Perm V` over `𝔽_p = ZMod p`, with `GLPerm_eq_AGL_inf_stabilizer` and the
  sandwich lifting theorem `affine_sandwich_of_pointStabilizer_sandwich`.
* `linearEquivOfAdditivePerm`, `mem_AGL_of_shifted_additive`: any additive permutation of
  an `𝔽_p`-vector space is `𝔽_p`-linear.
* `mem_AGL_of_preservesE4`, `affine_containment_of_E4`, `affine_containment_of_E4_V2`:
  over `𝔽_2`, any subgroup of `Equiv.Perm V` preserving zero-sum 4-sets (`E_4`) lies
  literally in `AGL 2 V`, and its point stabilizer at `0` lies in `GLPerm 2 V`.
* `mem_AGL_of_preservesParallelograms`, `affine_containment_of_parallelograms`: over any
  prime `p` with `|V| ≥ 3`, preserving non-degenerate parallelograms
  `g (b + c - a) = g b + g c - g a` forces `G ≤ AGL p V` and `G_0 ≤ GLPerm p V`.

### 2. Unconditional tensor normalizer (`Accept_tensor → G_0 ≤ N_{ΓL(V)}(X ⊗ 1)`)

* `exists_unit_smul_eq_of_tmul_eq`: pure-tensor uniqueness up to scalar units over any
  field `F`.
* `GammaLPerm`: the semilinear automorphism group `ΓL_F(V)` as a subgroup of `Equiv.Perm V`.
* `tensorDecomp_of_preservesSlices`: for `dim_F A ≥ 2` and nontrivial `B`, any
  `σ`-semilinear automorphism of `A ⊗_F B` whose forward and inverse maps preserve column
  slices `{A ⊗ b}` and row slices `{a ⊗ B}` decomposes literally as `gA ⊗ gB` with
  `gA : A ≃ₛₗ[σ] A` and `gB : B ≃ₛₗ[σ] B`.
* `leftFactor_preserves_SA_of_preserves_orbitalRankOne`: invariance of an orbital rank-1
  set `S_0 = {a ⊗ b | a ∈ S_A, b ∈ W_B}` with scaled-closed nonzero `S_A` and ANY nonempty
  nonzero `W_B` (allowing a proper orbit `W_B ⊊ B \ {0}`) forces `gA '' S_A = S_A`.
* `tensorDecomp_conj_leftTensor`, `stabilizerSA`, `semilinearConj_mem_stabilizerSA`,
  `semilinearConj_mem_commutator_stabilizerSA`, `tensor_normalizer_containment`:
  literal containment `G_0 ≤ ΓL_F(A ⊗_F B) ⊓ N(X ⊗ 1)`.

### 3. Unconditional Goursat/perfectness tensor lifting (`X ⊗ 1 ≤ G_0`)

* `commutator_mul_central_eq`: commutators absorb central kernel factors.
* `goursat_perfect_tensor_lifting`: combining `Dispatch.goursat_lifting`, explicit
  projected containment `X_bar ≤ π_A(G_0)` (passed as a hypothesis, never an axiom),
  perfection `[X_emb, X_emb] = X_emb`, and absence of a subgroup of `PB` surjecting onto
  the simple group `X_bar` yields `X_emb ≤ G_0`.
* `goursat_perfect_tensor_lifting_of_no_nontrivial_hom` and
  `goursat_perfect_tensor_lifting_of_card_lt`: graph-homomorphism and cardinality variants.

### 4. Flag/antiflag semilinear socle certification (`H^+ ≤ PΓL_d(q)`, `[H : H^+] ≤ 2`)

* `card_le_two_mul_card_orientationPlus`, `lt_card_orientationPlus_of_two_mul_lt`:
  index-2 order transfer from `H` to `H^+ = Dispatch.OrientationPlus P`.
* `orientationPlus_isPretransitive_of_isPretransitive` and
  `orientationPlus_isPretransitive_of_partProduct_irreducible`: certifying `H^+`-transitivity
  on `P` directly from `H`-transitivity on `P ⊔ Pᶜ` or irreducibility of `R_P` over `K^+`,
  without ever assuming `H ∩ PGL_d(q)` is transitive.
* `flag_antiflag_semilinear_socle_cert`: direct semilinear certification `T ≤ H^+ ≤ H`
  under an explicit `GGP23` semilinear classification hypothesis.

### 5. End-to-end composition into `Dispatch.BranchProcedure` and `Dispatch.firstAccept_dispatch`

* `CertifyingBranchSpec`, `CertifyingBranchSpec.toBranchProcedure`,
  `CertifyingBranchSpec.sound`: lifting `RecognitionTests_i → S_i ≤ G ≤ A_i` + coset
  separation to `Dispatch.BranchProcedure.Sound`.
* `cosetSubgroup_eq_galois_of_sandwich`: minimal-polynomial coset recovery from
  `CosetTransportAndBounds.galois_eq_minpoly_rootSet`.
* `affineTensor_certifies_sandwich`, `affineTensorBranch_sound`,
  `flagAntiflagBranch_sound`, `certifying_firstAccept_dispatch`: complete end-to-end
  proof that `Dispatch.firstAccept` returns `some G`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.DeepProofs

open scoped TensorProduct commutatorElement

/-! ## 1. Unconditional affine containment (`Accept_affine → G ≤ AGL(V) ∧ G_0 ≤ GL(V)`) -/

section AffineContainment

/-- The affine general linear group `AGL(V)` as a subgroup of `Equiv.Perm V` over `𝔽_p`. -/
def AGL (p : ℕ) (V : Type*) [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V] :
    Subgroup (Equiv.Perm V) where
  carrier := {g | ∃ L : V ≃ₗ[ZMod p] V, ∀ v, g v = L v + g 0}
  one_mem' := ⟨LinearEquiv.refl (ZMod p) V, fun v => by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    refine ⟨L₂.trans L₁, fun v => ?_⟩
    rw [Equiv.Perm.mul_apply, h₂ v, h₁ (L₂ v + g₂ 0), map_add, add_assoc, ← h₁ (g₂ 0),
      ← Equiv.Perm.mul_apply]
    rfl
  inv_mem' := by
    rintro g ⟨L, hg⟩
    refine ⟨L.symm, fun v => ?_⟩
    apply g.injective
    rw [Equiv.Perm.inv_def, g.apply_symm_apply, hg, map_add, L.apply_symm_apply, add_assoc, ← hg,
      g.apply_symm_apply, add_zero]

/-- The general linear group `GL(V)` as a subgroup of `Equiv.Perm V` over `𝔽_p`. -/
def GLPerm (p : ℕ) (V : Type*) [Fact p.Prime] [AddCommGroup V] [Module (ZMod p) V] :
    Subgroup (Equiv.Perm V) where
  carrier := {g | ∃ L : V ≃ₗ[ZMod p] V, ∀ v, g v = L v}
  one_mem' := ⟨LinearEquiv.refl (ZMod p) V, fun _ => rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨L₁, h₁⟩ ⟨L₂, h₂⟩
    refine ⟨L₂.trans L₁, fun v => ?_⟩
    simp only [Equiv.Perm.mul_apply, LinearEquiv.trans_apply, h₁, h₂]
  inv_mem' := by
    rintro g ⟨L, hg⟩
    refine ⟨L.symm, fun v => ?_⟩
    apply g.injective
    rw [Equiv.Perm.inv_def, g.apply_symm_apply, hg, L.apply_symm_apply]

/-- The translation subgroup `T(V)` as a subgroup of `Equiv.Perm V`. -/
def TranslationSubgroup (V : Type*) [AddCommGroup V] : Subgroup (Equiv.Perm V) where
  carrier := {g | ∃ t : V, ∀ v, g v = v + t}
  one_mem' := ⟨0, fun v => by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
    exact ⟨t₂ + t₁, fun v => by simp only [Equiv.Perm.mul_apply, h₂, h₁, add_assoc]⟩
  inv_mem' := by
    rintro g ⟨t, ht⟩
    refine ⟨-t, fun v => ?_⟩
    apply g.injective
    rw [Equiv.Perm.inv_def, g.apply_symm_apply, ht, neg_add_cancel_right]

/-- The linear group `GL(V)` is the stabilizer of `0` inside `AGL(V)`. -/
theorem GLPerm_eq_AGL_inf_stabilizer (p : ℕ) (V : Type*) [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V] :
    GLPerm p V = AGL p V ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V) := by
  ext g
  simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
  constructor
  · rintro ⟨L, hL⟩
    have h0 : g 0 = 0 := by rw [hL, map_zero]
    exact ⟨⟨L, fun v => by rw [hL, h0, add_zero]⟩, h0⟩
  · rintro ⟨⟨L, hL⟩, h0⟩
    exact ⟨L, fun v => by rw [hL, h0, add_zero]⟩

/-- Every translation lies in `AGL(V)`. -/
theorem TranslationSubgroup_le_AGL (p : ℕ) (V : Type*) [Fact p.Prime]
    [AddCommGroup V] [Module (ZMod p) V] :
    TranslationSubgroup V ≤ AGL p V := by
  rintro g ⟨t, ht⟩
  refine ⟨LinearEquiv.refl (ZMod p) V, fun v => ?_⟩
  have h0 : g 0 = t := by rw [ht 0, zero_add]
  rw [ht v, h0]
  rfl

/-- **Affine sandwich bridge.** If `T(V) ≤ G` and the point stabilizer
`G_0 = G ⊓ Stab(0)` satisfies `S_0 ≤ G_0 ≤ A_0`, then `G` itself satisfies the literal
sandwich `T(V) ⊔ S_0 ≤ G ≤ T(V) ⊔ A_0` inside `Equiv.Perm V`. -/
theorem affine_sandwich_of_pointStabilizer_sandwich {V : Type*} [AddCommGroup V]
    {G S₀ A₀ : Subgroup (Equiv.Perm V)}
    (hTG : TranslationSubgroup V ≤ G)
    (hSG0 : S₀ ≤ G ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V))
    (hG0A : G ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V) ≤ A₀) :
    TranslationSubgroup V ⊔ S₀ ≤ G ∧ G ≤ TranslationSubgroup V ⊔ A₀ := by
  refine ⟨sup_le hTG (hSG0.trans inf_le_left), ?_⟩
  intro g hgG
  let t : Equiv.Perm V := Equiv.addRight (g 0)
  have htT : t ∈ TranslationSubgroup V := ⟨g 0, fun _ => rfl⟩
  have htG : t ∈ G := hTG htT
  let l : Equiv.Perm V := t⁻¹ * g
  have hlG : l ∈ G := G.mul_mem (G.inv_mem htG) hgG
  have hl0 : l 0 = 0 := by
    change t.symm (g 0) = 0
    apply t.injective
    rw [t.apply_symm_apply]
    exact (zero_add (g 0)).symm
  have hlG0 : l ∈ G ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V) :=
    ⟨hlG, hl0⟩
  have hlA : l ∈ A₀ := hG0A hlG0
  have hgl : g = t * l := (mul_inv_cancel_left t g).symm
  rw [hgl]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left htT) (Subgroup.mem_sup_right hlA)

/-- Any additive bijection of a `ZMod p`-module (`p` prime) is automatically `ZMod p`-linear. -/
def linearEquivOfAdditivePerm {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    (f : Equiv.Perm V) (hadd : ∀ x y : V, f (x + y) = f x + f y) :
    V ≃ₗ[ZMod p] V where
  toEquiv := f
  map_add' := hadd
  map_smul' c x := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    let fAdd : V →+ V := AddMonoidHom.mk' f hadd
    have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
    calc f (c • x) = f ((c.val : ZMod p) • x) := by rw [hc]
      _ = f (c.val • x) := by rw [Nat.cast_smul_eq_nsmul]
      _ = fAdd (c.val • x) := rfl
      _ = c.val • fAdd x := map_nsmul fAdd c.val x
      _ = (c.val : ZMod p) • f x := by rw [← Nat.cast_smul_eq_nsmul (ZMod p)]; rfl
      _ = c • f x := by rw [hc]

/-- If the shifted permutation `v ↦ g v - g 0` is additive on a `ZMod p`-module,
then `g ∈ AGL(V)`. -/
theorem mem_AGL_of_shifted_additive {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    {g : Equiv.Perm V}
    (hadd : ∀ x y : V, g (x + y) - g 0 = (g x - g 0) + (g y - g 0)) :
    g ∈ AGL p V := by
  let f : Equiv.Perm V := g.trans (Equiv.addRight (-g 0))
  have hf_apply : ∀ v : V, f v = g v - g 0 := fun v => by
    change g v + (-g 0) = g v - g 0
    rw [sub_eq_add_neg]
  have hf_add : ∀ x y : V, f (x + y) = f x + f y := by
    intro x y
    rw [hf_apply, hf_apply, hf_apply]
    exact hadd x y
  refine ⟨linearEquivOfAdditivePerm f hf_add, fun v => ?_⟩
  change g v = f v + g 0
  rw [hf_apply, sub_add_cancel]

/-- Predicate that a permutation preserves zero-sum 4-subsets (`E_4`) of a `ZMod 2`-module. -/
def PreservesE4 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    (g : Equiv.Perm V) : Prop :=
  ∀ B : Finset V, B.card = 4 → ∑ v ∈ B, v = 0 → ∑ v ∈ B.image g, v = 0

/-- **Unconditional affine containment over `𝔽_2` (`E_4` test).** Every permutation of a
`ZMod 2`-module that preserves zero-sum 4-subsets lies in `AGL(V)`. -/
theorem mem_AGL_of_preservesE4 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    {g : Equiv.Perm V} (hg : PreservesE4 g) :
    g ∈ AGL 2 V := by
  have hneg : ∀ v : V, -v = v := fun v =>
    (eq_neg_of_add_eq_zero_left (Dispatch.add_self_eq_zero v)).symm
  have h4 : ∀ v : V, (4 : ℕ) • v = 0 := fun v => by
    rw [show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, two_nsmul, Dispatch.add_self_eq_zero]
  refine mem_AGL_of_shifted_additive fun x y => ?_
  let f : V → V := fun v => g v + g 0
  have hsub : ∀ v : V, g v - g 0 = f v := fun v => by
    rw [sub_eq_add_neg, hneg]
  rw [hsub, hsub, hsub]
  have hf0 : f 0 = 0 := Dispatch.add_self_eq_zero (g 0)
  by_cases hx : x = 0
  · subst hx; rw [zero_add, hf0, zero_add]
  by_cases hy : y = 0
  · subst hy; rw [add_zero, hf0, add_zero]
  by_cases hxy : x = y
  · subst hxy
    rw [Dispatch.add_self_eq_zero x, hf0, Dispatch.add_self_eq_zero (f x)]
  -- Now `0, x, y, x + y` are pairwise distinct and form a zero-sum 4-subset.
  have hxy0 : x + y ≠ 0 := fun h => hxy (Dispatch.eq_of_add_eq_zero h)
  have hxy_x : x + y ≠ x := fun h => hy (add_left_cancel (by rw [h, add_zero]))
  have hxy_y : x + y ≠ y := fun h => hx (add_right_cancel (by rw [h, zero_add]))
  let B : Finset V := {0, x, y, x + y}
  have hcardB : B.card = 4 := by
    have h1 : (0 : V) ∉ ({x, y, x + y} : Finset V) := by
      simp [Ne.symm hx, Ne.symm hy, Ne.symm hxy0]
    have h2 : x ∉ ({y, x + y} : Finset V) := by
      simp [hxy, Ne.symm hxy_x]
    have h3 : y ∉ ({x + y} : Finset V) := by
      simp [Ne.symm hxy_y]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hsumB : ∑ v ∈ B, v = 0 := by
    have h1 : (0 : V) ∉ ({x, y, x + y} : Finset V) := by
      simp [Ne.symm hx, Ne.symm hy, Ne.symm hxy0]
    have h2 : x ∉ ({y, x + y} : Finset V) := by
      simp [hxy, Ne.symm hxy_x]
    have h3 : y ∉ ({x + y} : Finset V) := by
      simp [Ne.symm hxy_y]
    rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_singleton, zero_add]
    calc x + (y + (x + y)) = (x + x) + (y + y) := by abel
      _ = 0 + 0 := by rw [Dispatch.add_self_eq_zero, Dispatch.add_self_eq_zero]
      _ = 0 := add_zero 0
  have hsum_gB : ∑ v ∈ B, g v = 0 := by
    have h := hg B hcardB hsumB
    rwa [Finset.sum_image (fun a _ b _ hab => g.injective hab)] at h
  have hsum_fB : ∑ v ∈ B, f v = 0 := by
    calc ∑ v ∈ B, f v = (∑ v ∈ B, g v) + ∑ _v ∈ B, g 0 := Finset.sum_add_distrib
      _ = 0 + B.card • g 0 := by rw [hsum_gB, Finset.sum_const]
      _ = 0 := by rw [zero_add, hcardB, h4]
  have h1 : (0 : V) ∉ ({x, y, x + y} : Finset V) := by
    simp [Ne.symm hx, Ne.symm hy, Ne.symm hxy0]
  have h2 : x ∉ ({y, x + y} : Finset V) := by
    simp [hxy, Ne.symm hxy_x]
  have h3 : y ∉ ({x + y} : Finset V) := by
    simp [Ne.symm hxy_y]
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, hf0, zero_add] at hsum_fB
  have hsum_eq : f (x + y) + (f x + f y) = 0 := by
    calc f (x + y) + (f x + f y) = f x + (f y + f (x + y)) := by abel
      _ = 0 := hsum_fB
  exact Dispatch.eq_of_add_eq_zero hsum_eq

/-- **Unconditional affine containment (group form, `𝔽_2` `E_4`).** Any permutation group
preserving `E_4` satisfies `G ≤ AGL(V)` and `G_0 ≤ GL(V)`. -/
theorem affine_containment_of_E4 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V]
    {G : Subgroup (Equiv.Perm V)} (hG : ∀ g ∈ G, PreservesE4 g) :
    G ≤ AGL 2 V ∧ G ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V) ≤ GLPerm 2 V := by
  have hAGL : G ≤ AGL 2 V := fun g hg => mem_AGL_of_preservesE4 (hG g hg)
  refine ⟨hAGL, ?_⟩
  rw [GLPerm_eq_AGL_inf_stabilizer]
  exact inf_le_inf_right _ hAGL

/-- Direct specialization to `AffineKernels.V2 n` and `AffineKernels.E4 n`. -/
theorem affine_containment_of_E4_V2 (n : ℕ) {G : Subgroup (Equiv.Perm (AffineKernels.V2 n))}
    (hG : ∀ g ∈ G, ∀ B ∈ AffineKernels.E4 n, B.image g ∈ AffineKernels.E4 n) :
    G ≤ AGL 2 (AffineKernels.V2 n) ∧
      G ⊓ MulAction.stabilizer (Equiv.Perm (AffineKernels.V2 n)) (0 : AffineKernels.V2 n) ≤
        GLPerm 2 (AffineKernels.V2 n) :=
  affine_containment_of_E4 fun g hg B hcard hsum => (hG g hg B ⟨hcard, hsum⟩).2

/-- Predicate that a permutation preserves non-degenerate parallelograms
`a + d = b + c` (i.e. `d = b + c - a` for pairwise distinct `a, b, c`). -/
def PreservesParallelograms {V : Type*} [AddCommGroup V] (g : Equiv.Perm V) : Prop :=
  ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → g (b + c - a) = g b + g c - g a

/-- In any finite type of cardinality at least `3`, for every `x ≠ 0` there is a third
distinct element `w ∉ {0, x}`. -/
theorem exists_ne_zero_ne_of_three_le_card {V : Type*} [Zero V] [Fintype V]
    (hcard : 3 ≤ Fintype.card V) (x : V) :
    ∃ w : V, w ≠ 0 ∧ w ≠ x := by
  classical
  by_contra h
  push Not at h
  have hsub : (Finset.univ : Finset V) ⊆ {0, x} := by
    intro w _
    by_cases hw0 : w = 0
    · simp [hw0]
    · simp [h w hw0]
  have hle : Fintype.card V ≤ ({0, x} : Finset V).card := Finset.card_le_card hsub
  have hle2 : ({0, x} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

/-- **Unconditional affine containment over arbitrary prime `p` (parallelogram test).**
For any `𝔽_p`-vector space `V` with `|V| ≥ 3`, every permutation preserving non-degenerate
parallelograms lies in `AGL(V)`. -/
theorem mem_AGL_of_preservesParallelograms {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V]
    (hthird : ∀ x : V, x ≠ 0 → ∃ w : V, w ≠ 0 ∧ w ≠ x)
    {g : Equiv.Perm V} (hg : PreservesParallelograms g) :
    g ∈ AGL p V := by
  refine mem_AGL_of_shifted_additive fun x y => ?_
  let f : V → V := fun v => g v - g 0
  change f (x + y) = f x + f y
  have hf0 : f 0 = 0 := sub_self (g 0)
  have hf_para : ∀ a b c : V, a ≠ b → a ≠ c → b ≠ c → f (b + c - a) = f b + f c - f a := by
    intro a b c hab hac hbc
    dsimp only [f]
    rw [hg a b c hab hac hbc]
    abel
  by_cases hx : x = 0
  · subst hx; rw [zero_add, hf0, zero_add]
  by_cases hy : y = 0
  · subst hy; rw [add_zero, hf0, add_zero]
  by_cases hxy : x ≠ y
  · have h1 := hf_para 0 x y (Ne.symm hx) (Ne.symm hy) hxy
    simpa [hf0] using h1
  · push Not at hxy
    subst hxy
    obtain ⟨w, hw0, hwx⟩ := hthird x hx
    have h1 : f (x + w) = f x + f w := by
      have h := hf_para 0 x w (Ne.symm hx) (Ne.symm hw0) (Ne.symm hwx)
      simpa [hf0] using h
    have hwxw : w ≠ x + w := fun h => hx (add_right_cancel (by rw [← h, zero_add]))
    have hxwx : x + w ≠ x := fun h => hw0 (add_left_cancel (by rw [h, add_zero]))
    have h2 := hf_para w (x + w) x hwxw hwx hxwx
    have hlhs : x + w + x - w = x + x := by abel
    rw [hlhs, h1] at h2
    calc f (x + x) = f x + f w + f x - f w := h2
      _ = f x + f x := by abel

/-- **Unconditional affine containment (group form, arbitrary prime `p`).** Any permutation
group on a finite `𝔽_p`-vector space `V` with `|V| ≥ 3` preserving non-degenerate
parallelograms satisfies `G ≤ AGL(V)` and `G_0 ≤ GL(V)`. -/
theorem affine_containment_of_parallelograms {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V] (hcard : 3 ≤ Fintype.card V)
    {G : Subgroup (Equiv.Perm V)} (hG : ∀ g ∈ G, PreservesParallelograms g) :
    G ≤ AGL p V ∧ G ⊓ MulAction.stabilizer (Equiv.Perm V) (0 : V) ≤ GLPerm p V := by
  have hAGL : G ≤ AGL p V := fun g hg =>
    mem_AGL_of_preservesParallelograms (fun x _ => exists_ne_zero_ne_of_three_le_card hcard x)
      (hG g hg)
  refine ⟨hAGL, ?_⟩
  rw [GLPerm_eq_AGL_inf_stabilizer]
  exact inf_le_inf_right _ hAGL

end AffineContainment

/-! ## 2. Unconditional tensor normalizer (`Accept_tensor → G_0 ≤ N_{ΓL(V)}(X ⊗ 1)`) -/

section TensorNormalizer

variable {F A B : Type*} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

/-- Every nonzero vector in a vector space admits a linear functional taking value `1` on it. -/
theorem exists_linearFunctional_eq_one {V : Type*} [AddCommGroup V] [Module F V]
    {v : V} (hv : v ≠ 0) : ∃ φ : V →ₗ[F] F, φ v = 1 := by
  have hv_not : v ∉ (⊥ : Submodule F V) := by
    rw [Submodule.mem_bot]
    exact hv
  obtain ⟨φ, _, hφv⟩ := LinearMap.exists_extend_of_notMem (K := F) (V := V) (V' := F)
    (p := (⊥ : Submodule F V)) (v := v) (f := 0) hv_not (1 : F)
  exact ⟨φ, hφv⟩

/-- Contracting the right tensor factor with a linear functional `φ : B →ₗ[F] F`. -/
def contractRight (φ : B →ₗ[F] F) : A ⊗[F] B →ₗ[F] A :=
  (TensorProduct.rid F A).toLinearMap.comp (LinearMap.lTensor A φ)

@[simp]
theorem contractRight_tmul (φ : B →ₗ[F] F) (a : A) (b : B) :
    contractRight φ (a ⊗ₜ[F] b) = φ b • a := by
  simp [contractRight]

/-- Contracting the left tensor factor with a linear functional `ψ : A →ₗ[F] F`. -/
def contractLeft (ψ : A →ₗ[F] F) : A ⊗[F] B →ₗ[F] B :=
  (TensorProduct.lid F B).toLinearMap.comp (LinearMap.rTensor B ψ)

@[simp]
theorem contractLeft_tmul (ψ : A →ₗ[F] F) (a : A) (b : B) :
    contractLeft ψ (a ⊗ₜ[F] b) = ψ a • b := by
  simp [contractLeft]

/-- A pure tensor `a ⊗ b` with nonzero factors is nonzero. -/
theorem tmul_ne_zero_of_ne_zero {a : A} {b : B} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ⊗ₜ[F] b ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_linearFunctional_eq_one (F := F) hb
  intro h
  have h1 := congrArg (contractRight (A := A) φ) h
  simp only [contractRight_tmul, hφ, one_smul, map_zero] at h1
  exact ha h1

/-- Cancellation of a nonzero right factor in a pure tensor. -/
theorem tmul_left_injective {a a' : A} {b : B} (hb : b ≠ 0)
    (h : a ⊗ₜ[F] b = a' ⊗ₜ[F] b) : a = a' := by
  obtain ⟨φ, hφ⟩ := exists_linearFunctional_eq_one (F := F) hb
  have h1 := congrArg (contractRight (A := A) φ) h
  simpa only [contractRight_tmul, hφ, one_smul] using h1

/-- Cancellation of a nonzero left factor in a pure tensor. -/
theorem tmul_right_injective {a : A} {b b' : B} (ha : a ≠ 0)
    (h : a ⊗ₜ[F] b = a ⊗ₜ[F] b') : b = b' := by
  obtain ⟨ψ, hψ⟩ := exists_linearFunctional_eq_one (F := F) ha
  have h1 := congrArg (contractLeft (B := B) ψ) h
  simpa only [contractLeft_tmul, hψ, one_smul] using h1

/-- **Pure-tensor uniqueness up to scalar units.** Over any field `F`, an equality
`a ⊗ b = a' ⊗ b'` of nonzero pure tensors determines `a'` and `b'` up to inverse units
`c, c⁻¹ ∈ Fˣ`. -/
theorem exists_unit_smul_eq_of_tmul_eq {a a' : A} {b b' : B}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : a ⊗ₜ[F] b = a' ⊗ₜ[F] b') :
    ∃ c : Fˣ, a' = (c : F) • a ∧ b' = ((c⁻¹ : Fˣ) : F) • b := by
  obtain ⟨φ, hφ⟩ := exists_linearFunctional_eq_one (F := F) hb
  have hA : a = φ b' • a' := by
    have h1 := congrArg (contractRight (A := A) φ) h
    simpa only [contractRight_tmul, hφ, one_smul] using h1
  have hφb' : φ b' ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at hA
    exact ha hA
  let u : Fˣ := Units.mk0 (φ b') hφb'
  let c : Fˣ := u⁻¹
  have ha' : a' = (c : F) • a := by
    rw [hA, smul_smul]
    change a' = (((u⁻¹ : Fˣ) : F) * (u : F)) • a'
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  have h2 : a ⊗ₜ[F] b = a ⊗ₜ[F] ((c : F) • b') := by
    rw [h, ha', TensorProduct.smul_tmul]
  have hb_eq : b = (c : F) • b' := tmul_right_injective ha h2
  have hb' : b' = ((c⁻¹ : Fˣ) : F) • b := by
    rw [hb_eq, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  exact ⟨c, ha', hb'⟩

/-- A `σ`-semilinear automorphism of an `F`-vector space `V` for a field automorphism
`σ : F ≃+* F`. -/
structure SemilinearAut {F : Type*} [Field F] (σ : F ≃+* F) (V : Type*)
    [AddCommGroup V] [Module F V] where
  /-- The underlying bijection of `V`. -/
  toEquiv : Equiv.Perm V
  /-- Additivity. -/
  map_add' : ∀ x y : V, toEquiv (x + y) = toEquiv x + toEquiv y
  /-- `σ`-semilinearity. -/
  map_smul' : ∀ (r : F) (x : V), toEquiv (r • x) = σ r • toEquiv x

instance {F : Type*} [Field F] {σ : F ≃+* F} {V : Type*} [AddCommGroup V] [Module F V] :
    CoeFun (SemilinearAut σ V) (fun _ => V → V) :=
  ⟨fun L => L.toEquiv⟩

namespace SemilinearAut

variable {F' V : Type*} [Field F'] [AddCommGroup V] [Module F' V]

@[simp]
theorem coe_toEquiv {σ : F' ≃+* F'} (L : SemilinearAut σ V) (v : V) :
    L.toEquiv v = L v := rfl

@[simp]
theorem map_add {σ : F' ≃+* F'} (L : SemilinearAut σ V) (x y : V) :
    L (x + y) = L x + L y := L.map_add' x y

@[simp]
theorem map_smul {σ : F' ≃+* F'} (L : SemilinearAut σ V) (r : F') (x : V) :
    L (r • x) = σ r • L x := L.map_smul' r x

@[simp]
theorem map_zero {σ : F' ≃+* F'} (L : SemilinearAut σ V) : L 0 = 0 := by
  have h := L.map_smul 0 0
  simpa using h

theorem injective {σ : F' ≃+* F'} (L : SemilinearAut σ V) : Function.Injective L :=
  L.toEquiv.injective

/-- The identity semilinear automorphism. -/
def refl (F' V : Type*) [Field F'] [AddCommGroup V] [Module F' V] :
    SemilinearAut (RingEquiv.refl F') V where
  toEquiv := Equiv.refl V
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- View an `F'`-linear equivalence as a `RingEquiv.refl`-semilinear automorphism. -/
def ofLinearEquiv (e : V ≃ₗ[F'] V) : SemilinearAut (RingEquiv.refl F') V where
  toEquiv := e.toEquiv
  map_add' := e.map_add'
  map_smul' := e.map_smul'

/-- Inverse of a `σ`-semilinear automorphism is `σ.symm`-semilinear. -/
def symm {σ : F' ≃+* F'} (L : SemilinearAut σ V) : SemilinearAut σ.symm V where
  toEquiv := L.toEquiv.symm
  map_add' x y := by
    apply L.injective
    rw [coe_toEquiv, L.toEquiv.apply_symm_apply, map_add, coe_toEquiv, coe_toEquiv,
      L.toEquiv.apply_symm_apply, L.toEquiv.apply_symm_apply]
  map_smul' r x := by
    apply L.injective
    rw [coe_toEquiv, L.toEquiv.apply_symm_apply, map_smul, coe_toEquiv,
      L.toEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

@[simp]
theorem apply_symm_apply {σ : F' ≃+* F'} (L : SemilinearAut σ V) (v : V) :
    L (L.symm v) = v := L.toEquiv.apply_symm_apply v

@[simp]
theorem symm_apply_apply {σ : F' ≃+* F'} (L : SemilinearAut σ V) (v : V) :
    L.symm (L v) = v := L.toEquiv.symm_apply_apply v

/-- Composition `L₂` followed by `L₁` is `(σ₂.trans σ₁)`-semilinear. -/
def trans {σ₁ σ₂ : F' ≃+* F'} (L₂ : SemilinearAut σ₂ V) (L₁ : SemilinearAut σ₁ V) :
    SemilinearAut (σ₂.trans σ₁) V where
  toEquiv := L₂.toEquiv.trans L₁.toEquiv
  map_add' x y := by
    change L₁ (L₂ (x + y)) = L₁ (L₂ x) + L₁ (L₂ y)
    rw [L₂.map_add, L₁.map_add]
  map_smul' r x := by
    change L₁ (L₂ (r • x)) = σ₁ (σ₂ r) • L₁ (L₂ x)
    rw [L₂.map_smul, L₁.map_smul]

@[simp]
theorem trans_apply {σ₁ σ₂ : F' ≃+* F'} (L₂ : SemilinearAut σ₂ V) (L₁ : SemilinearAut σ₁ V)
    (v : V) : L₂.trans L₁ v = L₁ (L₂ v) := rfl

end SemilinearAut

/-- The semilinear automorphism group `ΓL_F(V)` as a subgroup of `Equiv.Perm V`. -/
def GammaLPerm (F V : Type*) [Field F] [AddCommGroup V] [Module F V] :
    Subgroup (Equiv.Perm V) where
  carrier := {g | ∃ (σ : F ≃+* F) (L : SemilinearAut σ V), ∀ v, g v = L v}
  one_mem' := ⟨RingEquiv.refl F, SemilinearAut.refl F V, fun _ => rfl⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨σ₁, L₁, h₁⟩ ⟨σ₂, L₂, h₂⟩
    refine ⟨σ₂.trans σ₁, L₂.trans L₁, fun v => ?_⟩
    simp only [Equiv.Perm.mul_apply, SemilinearAut.trans_apply, h₁, h₂]
  inv_mem' := by
    rintro g ⟨σ, L, hL⟩
    refine ⟨σ.symm, L.symm, fun v => ?_⟩
    apply g.injective
    rw [Equiv.Perm.inv_def, g.apply_symm_apply, hL, L.apply_symm_apply]

/-- Every `F`-semilinear permutation of a vector space over a prime-characteristic field `F`
lies in `GL_{𝔽_p}(V)`. -/
theorem GammaLPerm_le_GLPerm {p : ℕ} [Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module F V] [Module (ZMod p) V] :
    GammaLPerm F V ≤ GLPerm p V := by
  rintro g ⟨σ, L, hL⟩
  refine ⟨linearEquivOfAdditivePerm g (fun x y => by rw [hL, hL, hL, L.map_add]), fun _ => rfl⟩

/-- A permutation of `A ⊗_F B` preserves the family of column slices `{A ⊗ b | b ≠ 0}`. -/
def PreservesColSlices (g : Equiv.Perm (A ⊗[F] B)) : Prop :=
  ∀ b : B, b ≠ 0 → ∃ b' : B, b' ≠ 0 ∧ ∀ a : A, ∃ a' : A, g (a ⊗ₜ[F] b) = a' ⊗ₜ[F] b'

/-- A permutation of `A ⊗_F B` preserves the family of row slices `{a ⊗ B | a ≠ 0}`. -/
def PreservesRowSlices (g : Equiv.Perm (A ⊗[F] B)) : Prop :=
  ∀ a : A, a ≠ 0 → ∃ a' : A, a' ≠ 0 ∧ ∀ b : B, ∃ b' : B, g (a ⊗ₜ[F] b) = a' ⊗ₜ[F] b'

/-- In a vector space of finrank at least `2`, no nonzero vector spans the whole space. -/
theorem exists_not_smul_of_two_le_finrank (hdim : 2 ≤ Module.finrank F A) {a : A} (ha : a ≠ 0) :
    ∃ a' : A, ∀ c : F, a' ≠ c • a := by
  have hne : Submodule.span F ({a} : Set A) ≠ ⊤ := by
    intro htop
    have h1 : Module.finrank F A = 1 := by
      calc Module.finrank F A = Module.finrank F (⊤ : Submodule F A) := (finrank_top F A).symm
        _ = Module.finrank F (Submodule.span F ({a} : Set A)) := by rw [htop]
        _ = 1 := finrank_span_singleton ha
    omega
  have hex : ∃ a' : A, a' ∉ Submodule.span F ({a} : Set A) := by
    by_contra h
    push Not at h
    exact hne (eq_top_iff.mpr fun x _ => h x)
  obtain ⟨a', ha'⟩ := hex
  refine ⟨a', fun c hc => ha' ?_⟩
  rw [Submodule.mem_span_singleton]
  exact ⟨c, hc.symm⟩

/-- **Fundamental theorem of tensor slice geometry.** Let `dim_F A ≥ 2` and `B` be nontrivial.
If a `σ`-semilinear automorphism `L` of `A ⊗_F B` and its inverse both preserve the column
slice family `{A ⊗ b}` and the row slice family `{a ⊗ B}`, then `L` decomposes literally as
a tensor product `L (a ⊗ b) = gA a ⊗ gB b` of `σ`-semilinear automorphisms
`gA : SemilinearAut σ A` and `gB : SemilinearAut σ B`. -/
theorem tensorDecomp_of_preservesSlices {σ : F ≃+* F}
    (hdim : 2 ≤ Module.finrank F A) [Nontrivial B]
    (L : SemilinearAut σ (A ⊗[F] B))
    (hcol : PreservesColSlices (F := F) L.toEquiv)
    (hcol_inv : PreservesColSlices (F := F) L.symm.toEquiv)
    (hrow : PreservesRowSlices (F := F) L.toEquiv)
    (hrow_inv : PreservesRowSlices (F := F) L.symm.toEquiv) :
    ∃ (gA : SemilinearAut σ A) (gB : SemilinearAut σ B),
      ∀ (a : A) (b : B), L (a ⊗ₜ[F] b) = gA a ⊗ₜ[F] gB b := by
  have hA_exists_nz : ∃ a : A, a ≠ 0 := by
    by_contra h
    push Not at h
    have : Subsingleton A := ⟨fun x y => (h x).trans (h y).symm⟩
    have h0 : Module.finrank F A = 0 := Module.finrank_zero_of_subsingleton
    omega
  -- Step 1: Fix a nonzero `b₀ ∈ B` and define `gA : SemilinearAut σ A` from `A ⊗ b₀`.
  obtain ⟨b₀, hb₀⟩ := exists_ne (0 : B)
  obtain ⟨b₀', hb₀', hcol0⟩ := hcol b₀ hb₀
  obtain ⟨φ₀, hφ₀⟩ := exists_linearFunctional_eq_one (F := F) hb₀'
  let gA_fun : A → A := fun a => contractRight φ₀ (L (a ⊗ₜ[F] b₀))
  have hgA_tmul : ∀ a : A, L (a ⊗ₜ[F] b₀) = gA_fun a ⊗ₜ[F] b₀' := by
    intro a
    obtain ⟨a', ha'⟩ := hcol0 a
    have ha'' : L (a ⊗ₜ[F] b₀) = a' ⊗ₜ[F] b₀' := ha'
    have hval : gA_fun a = a' := by
      dsimp only [gA_fun]
      rw [ha'', contractRight_tmul, hφ₀, one_smul]
    rw [hval, ha'']
  have hgA_add : ∀ x y : A, gA_fun (x + y) = gA_fun x + gA_fun y := fun x y => by
    dsimp only [gA_fun]
    rw [TensorProduct.add_tmul, L.map_add, map_add]
  have hgA_smul : ∀ (r : F) (x : A), gA_fun (r • x) = σ r • gA_fun x := fun r x => by
    dsimp only [gA_fun]
    rw [← TensorProduct.smul_tmul', L.map_smul, map_smul]
  have hgA_inj : Function.Injective gA_fun := by
    intro x y hxy
    have h1 : L (x ⊗ₜ[F] b₀) = L (y ⊗ₜ[F] b₀) := by rw [hgA_tmul, hgA_tmul, hxy]
    exact tmul_left_injective hb₀ (L.injective h1)
  have hgA_surj : Function.Surjective gA_fun := by
    obtain ⟨a_nz, ha_nz⟩ := hA_exists_nz
    obtain ⟨b₁, hb₁, hcol_inv0⟩ := hcol_inv b₀' hb₀'
    obtain ⟨a₁, ha₁⟩ := hcol_inv0 (gA_fun a_nz)
    have ha₁' : L.symm (gA_fun a_nz ⊗ₜ[F] b₀') = a₁ ⊗ₜ[F] b₁ := ha₁
    have hinv_eq : a_nz ⊗ₜ[F] b₀ = a₁ ⊗ₜ[F] b₁ := by
      calc a_nz ⊗ₜ[F] b₀ = L.symm (L (a_nz ⊗ₜ[F] b₀)) := (L.symm_apply_apply _).symm
        _ = L.symm (gA_fun a_nz ⊗ₜ[F] b₀') := by rw [hgA_tmul]
        _ = a₁ ⊗ₜ[F] b₁ := ha₁'
    obtain ⟨c, _, hb₁_eq⟩ := exists_unit_smul_eq_of_tmul_eq ha_nz hb₀ hinv_eq
    intro y
    obtain ⟨x₁, hx₁⟩ := hcol_inv0 y
    have hx₁' : L.symm (y ⊗ₜ[F] b₀') = x₁ ⊗ₜ[F] b₁ := hx₁
    refine ⟨((c⁻¹ : Fˣ) : F) • x₁, ?_⟩
    have hLy : L ((((c⁻¹ : Fˣ) : F) • x₁) ⊗ₜ[F] b₀) = y ⊗ₜ[F] b₀' := by
      have harg : (((c⁻¹ : Fˣ) : F) • x₁) ⊗ₜ[F] b₀ = x₁ ⊗ₜ[F] b₁ := by
        rw [hb₁_eq, TensorProduct.smul_tmul]
      rw [harg, ← hx₁']
      exact L.apply_symm_apply (y ⊗ₜ[F] b₀')
    have h2 : gA_fun (((c⁻¹ : Fˣ) : F) • x₁) ⊗ₜ[F] b₀' = y ⊗ₜ[F] b₀' := by
      rw [← hgA_tmul, hLy]
    exact tmul_left_injective hb₀' h2
  let gA : SemilinearAut σ A :=
    { toEquiv := Equiv.ofBijective gA_fun ⟨hgA_inj, hgA_surj⟩
      map_add' := hgA_add
      map_smul' := hgA_smul }
  have hgA_coe : ∀ a : A, gA a = gA_fun a := fun _ => rfl
  -- Step 2: Every row slice `a ⊗ B` maps into `gA a ⊗ B`.
  have hrow_gA : ∀ a : A, ∀ b : B, ∃ b' : B, L (a ⊗ₜ[F] b) = gA a ⊗ₜ[F] b' := by
    intro a b
    by_cases ha : a = 0
    · subst ha; exact ⟨0, by simp [L.map_zero, gA.map_zero]⟩
    obtain ⟨a_r, ha_r, hrow_a⟩ := hrow a ha
    obtain ⟨y₀, hy₀⟩ := hrow_a b₀
    have hy₀' : L (a ⊗ₜ[F] b₀) = a_r ⊗ₜ[F] y₀ := hy₀
    have hgAa : gA a ≠ 0 := by
      intro h0
      exact ha (gA.injective (by rw [h0, gA.map_zero]))
    have heq : gA a ⊗ₜ[F] b₀' = a_r ⊗ₜ[F] y₀ := by
      rw [hgA_coe, ← hgA_tmul a, hy₀']
    obtain ⟨c, ha_r_eq, _⟩ := exists_unit_smul_eq_of_tmul_eq hgAa hb₀' heq
    obtain ⟨y, hy⟩ := hrow_a b
    have hy' : L (a ⊗ₜ[F] b) = a_r ⊗ₜ[F] y := hy
    refine ⟨(c : F) • y, ?_⟩
    rw [hy', ha_r_eq, TensorProduct.smul_tmul]
  -- Step 3: For each `b ≠ 0`, `L (a ⊗ b) = gA a ⊗ (λ(a, b) • b_c)` with `λ` independent of `a`.
  obtain ⟨a₀, ha₀⟩ := hA_exists_nz
  have hgAa₀ : gA a₀ ≠ 0 := fun h0 => ha₀ (gA.injective (by rw [h0, gA.map_zero]))
  obtain ⟨ψ₀, hψ₀⟩ := exists_linearFunctional_eq_one (F := F) hgAa₀
  let gB_fun : B → B := fun b => contractLeft ψ₀ (L (a₀ ⊗ₜ[F] b))
  have hgB_a₀ : ∀ b : B, L (a₀ ⊗ₜ[F] b) = gA a₀ ⊗ₜ[F] gB_fun b := by
    intro b
    obtain ⟨b', hb'⟩ := hrow_gA a₀ b
    have hval : gB_fun b = b' := by
      dsimp only [gB_fun]
      rw [hb', contractLeft_tmul, hψ₀, one_smul]
    rw [hval, hb']
  have hL_decomp : ∀ (a : A) (b : B), L (a ⊗ₜ[F] b) = gA a ⊗ₜ[F] gB_fun b := by
    intro a b
    by_cases ha : a = 0
    · subst ha; simp [L.map_zero, gA.map_zero]
    by_cases hb : b = 0
    · subst hb
      have h0 : gB_fun 0 = 0 := by simp [gB_fun, L.map_zero]
      simp [h0, L.map_zero]
    obtain ⟨b_c, hb_c, hcol_b⟩ := hcol b hb
    obtain ⟨φ_c, hφ_c⟩ := exists_linearFunctional_eq_one (F := F) hb_c
    -- For every `x ≠ 0`, `L (x ⊗ b) = gA x ⊗ (μ x • b_c)` for a scalar `μ x : F`.
    have hscalar : ∀ x : A, x ≠ 0 → ∃ μ : F, L (x ⊗ₜ[F] b) = gA x ⊗ₜ[F] (μ • b_c) := by
      intro x hx
      obtain ⟨y', hy'⟩ := hrow_gA x b
      obtain ⟨x', hx'⟩ := hcol_b x
      have hx'' : L (x ⊗ₜ[F] b) = x' ⊗ₜ[F] b_c := hx'
      have hx'ne : x' ≠ 0 := by
        intro h0
        rw [h0, TensorProduct.zero_tmul] at hx''
        exact tmul_ne_zero_of_ne_zero hx hb (L.injective (by rw [hx'', L.map_zero]))
      have hsame : x' ⊗ₜ[F] b_c = gA x ⊗ₜ[F] y' := hx''.symm.trans hy'
      obtain ⟨c, _, hy'_eq⟩ := exists_unit_smul_eq_of_tmul_eq hx'ne hb_c hsame
      exact ⟨((c⁻¹ : Fˣ) : F), by rw [hy', hy'_eq]⟩
    -- Scalar equality for linearly independent nonzero pairs `x₁, x₂`.
    have hscalar_indep : ∀ (x₁ x₂ : A) (μ₁ μ₂ : F),
        x₁ ≠ 0 → x₂ ≠ 0 → (∀ c : F, x₂ ≠ c • x₁) →
        L (x₁ ⊗ₜ[F] b) = gA x₁ ⊗ₜ[F] (μ₁ • b_c) →
        L (x₂ ⊗ₜ[F] b) = gA x₂ ⊗ₜ[F] (μ₂ • b_c) →
        μ₁ = μ₂ := by
      intro x₁ x₂ μ₁ μ₂ hx₁ hx₂ hind h1 h2
      have hx12 : x₁ + x₂ ≠ 0 := by
        intro h0
        have hneg : x₂ = (-1 : F) • x₁ := by
          rw [neg_one_smul]
          exact eq_neg_of_add_eq_zero_right h0
        exact hind (-1) hneg
      obtain ⟨μ12, h12⟩ := hscalar (x₁ + x₂) hx12
      have hsum : gA (x₁ + x₂) ⊗ₜ[F] (μ12 • b_c) =
          gA x₁ ⊗ₜ[F] (μ₁ • b_c) + gA x₂ ⊗ₜ[F] (μ₂ • b_c) := by
        rw [← h12, TensorProduct.add_tmul, L.map_add, h1, h2]
      have hvec : μ12 • (gA x₁ + gA x₂) = μ₁ • gA x₁ + μ₂ • gA x₂ := by
        have hc := congrArg (contractRight (A := A) φ_c) hsum
        simp only [map_add, contractRight_tmul, map_smul, hφ_c, smul_eq_mul, mul_one,
          gA.map_add] at hc
        exact hc
      have hlin : (μ12 - μ₁) • gA x₁ + (μ12 - μ₂) • gA x₂ = 0 := by
        rw [smul_add] at hvec
        rw [sub_smul, sub_smul]
        calc μ12 • gA x₁ - μ₁ • gA x₁ + (μ12 • gA x₂ - μ₂ • gA x₂)
            = (μ12 • gA x₁ + μ12 • gA x₂) - (μ₁ • gA x₁ + μ₂ • gA x₂) := by abel
          _ = 0 := sub_eq_zero.mpr hvec
      have hμ2 : μ12 - μ₂ = 0 := by
        by_contra hne
        have hgx2 : gA x₂ = (-((μ12 - μ₂)⁻¹ * (μ12 - μ₁))) • gA x₁ := by
          have hstep : (μ12 - μ₂) • gA x₂ = (-(μ12 - μ₁)) • gA x₁ := by
            rw [neg_smul]
            exact eq_neg_of_add_eq_zero_right hlin
          have hinv := congrArg (fun v : A => (μ12 - μ₂)⁻¹ • v) hstep
          simp only [smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv
          rw [hinv, mul_neg]
        have hx2_eq : x₂ = σ.symm (-((μ12 - μ₂)⁻¹ * (μ12 - μ₁))) • x₁ := by
          apply gA.injective
          rw [gA.map_smul, RingEquiv.apply_symm_apply]
          exact hgx2
        exact hind _ hx2_eq
      have hμ1 : μ12 - μ₁ = 0 := by
        rw [hμ2, zero_smul, add_zero] at hlin
        rcases smul_eq_zero.mp hlin with h0 | hgx1
        · exact h0
        · exfalso
          exact hx₁ (gA.injective (by rw [hgx1, gA.map_zero]))
      have e1 : μ12 = μ₁ := sub_eq_zero.mp hμ1
      have e2 : μ12 = μ₂ := sub_eq_zero.mp hμ2
      exact e1.symm.trans e2
    obtain ⟨μ₀, hμ₀⟩ := hscalar a₀ ha₀
    obtain ⟨μa, hμa⟩ := hscalar a ha
    have hμ_eq : μa = μ₀ := by
      by_cases hind : ∀ c : F, a ≠ c • a₀
      · exact (hscalar_indep a₀ a μ₀ μa ha₀ ha hind hμ₀ hμa).symm
      · push Not at hind
        obtain ⟨c, hc⟩ := hind
        obtain ⟨a₃, ha₃_ind⟩ := exists_not_smul_of_two_le_finrank hdim ha₀
        have ha₃0 : a₃ ≠ 0 := fun h0 => ha₃_ind 0 (by rw [h0, zero_smul])
        have ha₃_ind_a : ∀ d : F, a₃ ≠ d • a := fun d hd => by
          rw [hc, smul_smul] at hd
          exact ha₃_ind (d * c) hd
        obtain ⟨μ₃, hμ₃⟩ := hscalar a₃ ha₃0
        have e1 : μ₀ = μ₃ := hscalar_indep a₀ a₃ μ₀ μ₃ ha₀ ha₃0 ha₃_ind hμ₀ hμ₃
        have e2 : μa = μ₃ := hscalar_indep a a₃ μa μ₃ ha ha₃0 ha₃_ind_a hμa hμ₃
        exact e2.trans e1.symm
    have hgB_val : gB_fun b = μ₀ • b_c := by
      have h1 : gA a₀ ⊗ₜ[F] gB_fun b = gA a₀ ⊗ₜ[F] (μ₀ • b_c) := (hgB_a₀ b).symm.trans hμ₀
      exact tmul_right_injective hgAa₀ h1
    rw [hμa, hμ_eq, hgB_val]
  -- Step 4: `gB_fun` is a `σ`-semilinear automorphism `SemilinearAut σ B`.
  have hgB_add : ∀ x y : B, gB_fun (x + y) = gB_fun x + gB_fun y := fun x y => by
    dsimp only [gB_fun]
    rw [TensorProduct.tmul_add, L.map_add, map_add]
  have hgB_smul : ∀ (r : F) (x : B), gB_fun (r • x) = σ r • gB_fun x := fun r x => by
    dsimp only [gB_fun]
    rw [TensorProduct.tmul_smul, L.map_smul, map_smul]
  have hgB_inj : Function.Injective gB_fun := by
    intro x y hxy
    have h1 : L (a₀ ⊗ₜ[F] x) = L (a₀ ⊗ₜ[F] y) := by rw [hgB_a₀, hgB_a₀, hxy]
    exact tmul_right_injective ha₀ (L.injective h1)
  have hgB_surj : Function.Surjective gB_fun := by
    obtain ⟨a₁, ha₁, hrow_inv0⟩ := hrow_inv (gA a₀) hgAa₀
    obtain ⟨b₁, hb₁⟩ := hrow_inv0 (gB_fun b₀)
    have hb₁' : L.symm (gA a₀ ⊗ₜ[F] gB_fun b₀) = a₁ ⊗ₜ[F] b₁ := hb₁
    have hinv_eq : a₀ ⊗ₜ[F] b₀ = a₁ ⊗ₜ[F] b₁ := by
      calc a₀ ⊗ₜ[F] b₀ = L.symm (L (a₀ ⊗ₜ[F] b₀)) := (L.symm_apply_apply _).symm
        _ = L.symm (gA a₀ ⊗ₜ[F] gB_fun b₀) := by rw [hL_decomp]
        _ = a₁ ⊗ₜ[F] b₁ := hb₁'
    obtain ⟨c, ha₁_eq, _⟩ := exists_unit_smul_eq_of_tmul_eq ha₀ hb₀ hinv_eq
    intro y
    obtain ⟨x₁, hx₁⟩ := hrow_inv0 y
    have hx₁' : L.symm (gA a₀ ⊗ₜ[F] y) = a₁ ⊗ₜ[F] x₁ := hx₁
    refine ⟨(c : F) • x₁, ?_⟩
    have hLy : L (a₀ ⊗ₜ[F] ((c : F) • x₁)) = gA a₀ ⊗ₜ[F] y := by
      have harg : a₀ ⊗ₜ[F] ((c : F) • x₁) = a₁ ⊗ₜ[F] x₁ := by
        rw [ha₁_eq, TensorProduct.smul_tmul]
      rw [harg, ← hx₁']
      exact L.apply_symm_apply (gA a₀ ⊗ₜ[F] y)
    have h2 : gA a₀ ⊗ₜ[F] gB_fun ((c : F) • x₁) = gA a₀ ⊗ₜ[F] y := by
      rw [← hgB_a₀, hLy]
    exact tmul_right_injective hgAa₀ h2
  let gB : SemilinearAut σ B :=
    { toEquiv := Equiv.ofBijective gB_fun ⟨hgB_inj, hgB_surj⟩
      map_add' := hgB_add
      map_smul' := hgB_smul }
  exact ⟨gA, gB, hL_decomp⟩

/-- The orbital rank-1 tensor set `S_0 = ι(S_A ⊗ W_B) = {a ⊗ b | a ∈ S_A, b ∈ W_B}`.
Notice that `W_B` is allowed to be ANY nonempty subset of `B \ {0}` (including a proper
orbit `W_B ⊊ B \ {0}`). -/
def orbitalRankOneSet (S_A : Set A) (W_B : Set B) : Set (A ⊗[F] B) :=
  {v | ∃ a ∈ S_A, ∃ b ∈ W_B, v = a ⊗ₜ[F] b}

/-- **Preservation of `S_A` from an orbital rank-1 set `S_0 = S_A ⊗ W_B` (even when
`W_B ⊊ B \ {0}` is a proper orbit).** If `S_A` is `Fˣ`-scaled-closed and avoids `0`,
`W_B` is nonempty and avoids `0`, and `g = gA ⊗ gB` preserves `S_0`, then `gA` preserves
`S_A` in both directions (`gA a ∈ S_A ↔ a ∈ S_A`). -/
theorem leftFactor_preserves_SA_of_preserves_orbitalRankOne {σ : F ≃+* F}
    {S_A : Set A} {W_B : Set B}
    (hSA_nz : (0 : A) ∉ S_A)
    (hSA_scale : ∀ (c : Fˣ) {a : A}, a ∈ S_A → (c : F) • a ∈ S_A)
    (hWB_ne : W_B.Nonempty) (hWB_nz : (0 : B) ∉ W_B)
    {g : Equiv.Perm (A ⊗[F] B)}
    {gA : SemilinearAut σ A} {gB : SemilinearAut σ B}
    (hg_decomp : ∀ (a : A) (b : B), g (a ⊗ₜ[F] b) = gA a ⊗ₜ[F] gB b)
    (hg_S0 : ∀ v, g v ∈ orbitalRankOneSet (F := F) S_A W_B ↔
      v ∈ orbitalRankOneSet (F := F) S_A W_B) :
    ∀ a : A, gA a ∈ S_A ↔ a ∈ S_A := by
  obtain ⟨b₀, hb₀W⟩ := hWB_ne
  have hfwd : ∀ a ∈ S_A, gA a ∈ S_A := by
    intro a haS
    have hmem : g (a ⊗ₜ[F] b₀) ∈ orbitalRankOneSet (F := F) S_A W_B :=
      (hg_S0 _).mpr ⟨a, haS, b₀, hb₀W, rfl⟩
    obtain ⟨a', ha'S, b', hb'W, hveq⟩ := hmem
    rw [hg_decomp] at hveq
    have ha' : a' ≠ 0 := fun h => hSA_nz (h ▸ ha'S)
    have hb' : b' ≠ 0 := fun h => hWB_nz (h ▸ hb'W)
    obtain ⟨c, hc, _⟩ := exists_unit_smul_eq_of_tmul_eq ha' hb' hveq.symm
    rw [hc]
    exact hSA_scale c ha'S
  have hbwd : ∀ a : A, gA a ∈ S_A → a ∈ S_A := by
    intro a hgaS
    have hinv_decomp : ∀ (x : A) (y : B), g.symm (x ⊗ₜ[F] y) = gA.symm x ⊗ₜ[F] gB.symm y := by
      intro x y
      apply g.injective
      rw [g.apply_symm_apply, hg_decomp, gA.apply_symm_apply, gB.apply_symm_apply]
    have hpre : g.symm (gA a ⊗ₜ[F] b₀) ∈ orbitalRankOneSet (F := F) S_A W_B := by
      have h1 : g (g.symm (gA a ⊗ₜ[F] b₀)) ∈ orbitalRankOneSet (F := F) S_A W_B := by
        rw [g.apply_symm_apply]
        exact ⟨gA a, hgaS, b₀, hb₀W, rfl⟩
      exact (hg_S0 _).mp h1
    rw [hinv_decomp, gA.symm_apply_apply] at hpre
    obtain ⟨a', ha'S, b', hb'W, hveq⟩ := hpre
    have ha' : a' ≠ 0 := fun h => hSA_nz (h ▸ ha'S)
    have hb' : b' ≠ 0 := fun h => hWB_nz (h ▸ hb'W)
    obtain ⟨c, hc, _⟩ := exists_unit_smul_eq_of_tmul_eq ha' hb' hveq.symm
    rw [hc]
    exact hSA_scale c ha'S
  intro a
  exact ⟨hbwd a, hfwd a⟩

/-- The embedding `x ↦ x ⊗ 1` of `GL_F(A)` into `Equiv.Perm (A ⊗_F B)`. -/
def leftTensorPerm : (A ≃ₗ[F] A) →* Equiv.Perm (A ⊗[F] B) where
  toFun x := (TensorProduct.congr x (LinearEquiv.refl F B)).toEquiv
  map_one' := by
    ext v
    change (TensorProduct.congr (LinearEquiv.refl F A) (LinearEquiv.refl F B)) v = v
    induction v using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => rw [map_add, hx, hy]
  map_mul' x y := by
    ext v
    change (TensorProduct.congr (x * y) (LinearEquiv.refl F B)) v =
      (TensorProduct.congr x (LinearEquiv.refl F B))
        ((TensorProduct.congr y (LinearEquiv.refl F B)) v)
    induction v using TensorProduct.inductionOn with
    | tmul a b => rfl
    | add u w hu hw => rw [map_add, map_add, map_add, hu, hw]

@[simp]
theorem leftTensorPerm_tmul (x : A ≃ₗ[F] A) (a : A) (b : B) :
    leftTensorPerm (F := F) (B := B) x (a ⊗ₜ[F] b) = x a ⊗ₜ[F] b :=
  rfl

/-- `x ↦ x ⊗ 1` is injective whenever `B` is nontrivial. -/
theorem leftTensorPerm_injective [Nontrivial B] :
    Function.Injective (leftTensorPerm (F := F) (A := A) (B := B)) := by
  obtain ⟨b₀, hb₀⟩ := exists_ne (0 : B)
  intro x y hxy
  ext a
  have h1 := congrArg (fun e : Equiv.Perm (A ⊗[F] B) => e (a ⊗ₜ[F] b₀)) hxy
  exact tmul_left_injective hb₀ h1

/-- The embedded left tensor subgroup `X ⊗ 1 ≤ Equiv.Perm (A ⊗_F B)`. -/
def leftTensorSubgroup (X : Subgroup (A ≃ₗ[F] A)) : Subgroup (Equiv.Perm (A ⊗[F] B)) :=
  X.map (leftTensorPerm (F := F) (A := A) (B := B))

/-- The semilinear tensor normalizer `N_{ΓL(A ⊗_F B)}(X ⊗ 1)`. -/
abbrev tensorNormalizer (F A B : Type*) [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] (X : Subgroup (A ≃ₗ[F] A)) :
    Subgroup (Equiv.Perm (A ⊗[F] B)) :=
  GammaLPerm F (A ⊗[F] B) ⊓
    Subgroup.normalizer (leftTensorSubgroup (F := F) (B := B) X : Set (Equiv.Perm (A ⊗[F] B)))

/-- `X ⊗ 1` lies inside `ΓL_F(A ⊗_F B)`. -/
theorem leftTensorSubgroup_le_GammaLPerm (X : Subgroup (A ≃ₗ[F] A)) :
    leftTensorSubgroup (F := F) (B := B) X ≤ GammaLPerm F (A ⊗[F] B) := by
  rintro _ ⟨x, -, rfl⟩
  exact ⟨RingEquiv.refl F,
    SemilinearAut.ofLinearEquiv (TensorProduct.congr x (LinearEquiv.refl F B)),
    fun _ => rfl⟩

/-- Semilinear conjugation `gA ∘ x ∘ gA⁻¹` of an `F`-linear equivalence `x : A ≃ₗ[F] A`
by a `σ`-semilinear automorphism `gA : SemilinearAut σ A`; the result is again `F`-linear. -/
def semilinearConj {σ : F ≃+* F} (gA : SemilinearAut σ A) (x : A ≃ₗ[F] A) : A ≃ₗ[F] A where
  toFun a := gA (x (gA.symm a))
  invFun a := gA (x.symm (gA.symm a))
  left_inv a := by simp
  right_inv a := by simp
  map_add' a₁ a₂ := by simp
  map_smul' r a := by
    simp only [gA.symm.map_smul, LinearEquiv.map_smul, gA.map_smul, RingEquiv.apply_symm_apply]
    rfl

@[simp]
theorem semilinearConj_apply {σ : F ≃+* F} (gA : SemilinearAut σ A) (x : A ≃ₗ[F] A) (a : A) :
    semilinearConj gA x a = gA (x (gA.symm a)) :=
  rfl

/-- Semilinear conjugation is a group automorphism of `GL_F(A)`. -/
def semilinearConjAut {σ : F ≃+* F} (gA : SemilinearAut σ A) :
    (A ≃ₗ[F] A) ≃* (A ≃ₗ[F] A) where
  toFun := semilinearConj gA
  invFun := semilinearConj gA.symm
  left_inv x := by
    ext a
    simp only [semilinearConj_apply]
    change gA.symm (gA (x (gA.symm (gA a)))) = x a
    rw [gA.symm_apply_apply, gA.symm_apply_apply]
  right_inv x := by
    ext a
    simp only [semilinearConj_apply]
    change gA (gA.symm (x (gA (gA.symm a)))) = x a
    rw [gA.apply_symm_apply, gA.apply_symm_apply]
  map_mul' x y := by
    ext a
    change gA (x (y (gA.symm a))) = gA (x (gA.symm (gA (y (gA.symm a)))))
    rw [gA.symm_apply_apply]

/-- Conjugating `x ⊗ 1` by a tensor-decomposable `σ`-semilinear map `g = gA ⊗ gB` gives
`(gA ∘ x ∘ gA⁻¹) ⊗ 1`. -/
theorem tensorDecomp_conj_leftTensor {σ : F ≃+* F}
    {g : Equiv.Perm (A ⊗[F] B)} {L : SemilinearAut σ (A ⊗[F] B)}
    (hgL : ∀ v, g v = L v)
    {gA : SemilinearAut σ A} {gB : SemilinearAut σ B}
    (hg_decomp : ∀ (a : A) (b : B), L (a ⊗ₜ[F] b) = gA a ⊗ₜ[F] gB b)
    (x : A ≃ₗ[F] A) :
    g * leftTensorPerm (F := F) (B := B) x * g⁻¹ =
      leftTensorPerm (F := F) (B := B) (semilinearConj gA x) := by
  have hcomm : ∀ v : A ⊗[F] B,
      g (leftTensorPerm (F := F) (B := B) x v) =
        leftTensorPerm (F := F) (B := B) (semilinearConj gA x) (g v) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | tmul a b =>
      rw [leftTensorPerm_tmul, hgL, hgL, hg_decomp, hg_decomp, leftTensorPerm_tmul,
        semilinearConj_apply, gA.symm_apply_apply]
    | add u w hu hw =>
      have hadd_lt : ∀ (e : A ≃ₗ[F] A) (p q : A ⊗[F] B),
          leftTensorPerm (F := F) (B := B) e (p + q) =
            leftTensorPerm (F := F) (B := B) e p + leftTensorPerm (F := F) (B := B) e q :=
        fun e p q => map_add (TensorProduct.congr e (LinearEquiv.refl F B)) p q
      have hadd_g : ∀ p q : A ⊗[F] B, g (p + q) = g p + g q := fun p q => by
        rw [hgL, hgL, hgL, L.map_add]
      rw [hadd_lt, hadd_g, hu, hw, ← hadd_lt, ← hadd_g]
  ext w
  calc (g * leftTensorPerm (F := F) (B := B) x * g⁻¹) w
      = g (leftTensorPerm (F := F) (B := B) x (g⁻¹ w)) := rfl
    _ = leftTensorPerm (F := F) (B := B) (semilinearConj gA x) (g (g⁻¹ w)) := hcomm (g⁻¹ w)
    _ = leftTensorPerm (F := F) (B := B) (semilinearConj gA x) w := by
        rw [Equiv.Perm.inv_def, g.apply_symm_apply]

/-- The linear stabilizer `Stab_{GL(A)}(S_A)` of a set `S_A ⊆ A`. -/
def stabilizerSA (S_A : Set A) : Subgroup (A ≃ₗ[F] A) where
  carrier := {x | ∀ a : A, x a ∈ S_A ↔ a ∈ S_A}
  one_mem' _ := Iff.rfl
  mul_mem' := by
    intro x y hx hy a
    change x (y a) ∈ S_A ↔ a ∈ S_A
    exact (hx (y a)).trans (hy a)
  inv_mem' := by
    intro x hx a
    have h := hx (x.symm a)
    change x (x.symm a) ∈ S_A ↔ x.symm a ∈ S_A at h
    rw [x.apply_symm_apply] at h
    exact h.symm

/-- Every `S_A`-preserving semilinear automorphism normalizes `Stab_{GL(A)}(S_A)`. -/
theorem semilinearConj_mem_stabilizerSA {σ : F ≃+* F} {S_A : Set A}
    {gA : SemilinearAut σ A} (hgA : ∀ a : A, gA a ∈ S_A ↔ a ∈ S_A)
    {x : A ≃ₗ[F] A} (hx : x ∈ stabilizerSA (F := F) S_A) :
    semilinearConj gA x ∈ stabilizerSA (F := F) S_A := by
  intro a
  rw [semilinearConj_apply, hgA, hx]
  have hsymm : gA.symm a ∈ S_A ↔ a ∈ S_A := by
    have h := hgA (gA.symm a)
    rw [gA.apply_symm_apply] at h
    exact h.symm
  exact hsymm

/-- Every `S_A`-preserving semilinear automorphism also normalizes the derived subgroup
`[Stab_{GL(A)}(S_A), Stab_{GL(A)}(S_A)]` (capturing both classical groups `SL, Sp, SU, Ω`
and alternating groups `A_c` on a coordinate frame). -/
theorem semilinearConj_mem_commutator_stabilizerSA {σ : F ≃+* F} {S_A : Set A}
    {gA : SemilinearAut σ A} (hgA : ∀ a : A, gA a ∈ S_A ↔ a ∈ S_A) :
    ∀ x ∈ ⁅stabilizerSA (F := F) S_A, stabilizerSA (F := F) S_A⁆,
      semilinearConj gA x ∈ ⁅stabilizerSA (F := F) S_A, stabilizerSA (F := F) S_A⁆ := by
  let S := stabilizerSA (F := F) S_A
  let φ := (semilinearConjAut gA).toMonoidHom
  have hle : ⁅S, S⁆ ≤ ⁅S, S⁆.comap φ := by
    rw [Subgroup.commutator_le]
    intro x hx y hy
    change φ ⁅x, y⁆ ∈ ⁅S, S⁆
    have hcomm : φ ⁅x, y⁆ = ⁅φ x, φ y⁆ := by
      simp [commutatorElement_def, map_mul, map_inv]
    rw [hcomm]
    exact Subgroup.commutator_mem_commutator
      (semilinearConj_mem_stabilizerSA hgA hx)
      (semilinearConj_mem_stabilizerSA hgA hy)
  exact fun x hx => hle hx

/-- **Unconditional tensor normalizer theorem (`Accept_tensor → G_0 ≤ N_{ΓL(V)}(X ⊗ 1)`).**
Let `dim_F A ≥ 2`, `B` nontrivial, `S_A ⊆ A \ {0}` scaled-closed, and `W_B ⊆ B \ {0}` ANY
nonempty subset (possibly a proper orbit `W_B ⊊ B \ {0}`). Suppose `X ≤ GL_F(A)` is
preserved under conjugation by all `S_A`-preserving semilinear automorphisms (for instance
`X = Stab_{GL(A)}(S_A)` or its derived subgroup/socle). Then any subgroup
`G_0 ≤ ΓL_F(A ⊗_F B)` preserving column slices, row slices, and the orbital rank-1 set
`S_0 = ι(S_A ⊗ W_B)` satisfies literally
`G_0 ≤ ΓL_F(A ⊗_F B) ⊓ N(X ⊗ 1)`. -/
theorem tensor_normalizer_containment
    (hdim : 2 ≤ Module.finrank F A) [Nontrivial B]
    {S_A : Set A} {W_B : Set B}
    (hSA_nz : (0 : A) ∉ S_A)
    (hSA_scale : ∀ (c : Fˣ) {a : A}, a ∈ S_A → (c : F) • a ∈ S_A)
    (hWB_ne : W_B.Nonempty) (hWB_nz : (0 : B) ∉ W_B)
    {X : Subgroup (A ≃ₗ[F] A)}
    (hX_norm : ∀ (σ : F ≃+* F) (gA : SemilinearAut σ A),
      (∀ a : A, gA a ∈ S_A ↔ a ∈ S_A) → ∀ x ∈ X, semilinearConj gA x ∈ X)
    {G₀ : Subgroup (Equiv.Perm (A ⊗[F] B))}
    (hG₀_gamma : G₀ ≤ GammaLPerm F (A ⊗[F] B))
    (hG₀_col : ∀ g ∈ G₀, PreservesColSlices (F := F) g)
    (hG₀_row : ∀ g ∈ G₀, PreservesRowSlices (F := F) g)
    (hG₀_S0 : ∀ g ∈ G₀, ∀ v, g v ∈ orbitalRankOneSet (F := F) S_A W_B ↔
      v ∈ orbitalRankOneSet (F := F) S_A W_B) :
    G₀ ≤ tensorNormalizer F A B X := by
  refine le_inf hG₀_gamma ?_
  intro g hgG₀
  rw [Subgroup.mem_normalizer_iff]
  obtain ⟨σ, L, hL⟩ := hG₀_gamma hgG₀
  have hLeq : L.toEquiv = g := Equiv.ext fun v => (hL v).symm
  have hLinveq : L.symm.toEquiv = g⁻¹ := by
    ext v
    apply g.injective
    rw [Equiv.Perm.inv_def, g.apply_symm_apply, hL]
    exact L.apply_symm_apply v
  have hcol_L : PreservesColSlices (F := F) L.toEquiv := hLeq.symm ▸ hG₀_col g hgG₀
  have hcol_Linv : PreservesColSlices (F := F) L.symm.toEquiv :=
    hLinveq.symm ▸ hG₀_col g⁻¹ (G₀.inv_mem hgG₀)
  have hrow_L : PreservesRowSlices (F := F) L.toEquiv := hLeq.symm ▸ hG₀_row g hgG₀
  have hrow_Linv : PreservesRowSlices (F := F) L.symm.toEquiv :=
    hLinveq.symm ▸ hG₀_row g⁻¹ (G₀.inv_mem hgG₀)
  obtain ⟨gA, gB, hdecomp⟩ :=
    tensorDecomp_of_preservesSlices hdim L hcol_L hcol_Linv hrow_L hrow_Linv
  have hg_decomp : ∀ (a : A) (b : B), g (a ⊗ₜ[F] b) = gA a ⊗ₜ[F] gB b :=
    fun a b => (hL _).trans (hdecomp a b)
  have hgA_SA : ∀ a : A, gA a ∈ S_A ↔ a ∈ S_A :=
    leftFactor_preserves_SA_of_preserves_orbitalRankOne hSA_nz hSA_scale hWB_ne hWB_nz
      hg_decomp (hG₀_S0 g hgG₀)
  have hgAsymm_SA : ∀ a : A, gA.symm a ∈ S_A ↔ a ∈ S_A := by
    intro a
    have h := hgA_SA (gA.symm a)
    rw [gA.apply_symm_apply] at h
    exact h.symm
  intro h
  constructor
  · rintro ⟨x, hxX, rfl⟩
    rw [tensorDecomp_conj_leftTensor hL hdecomp x]
    exact ⟨semilinearConj gA x, hX_norm σ gA hgA_SA x hxX, rfl⟩
  · rintro ⟨y, hyX, hy_eq⟩
    have hginv_L : ∀ v, g⁻¹ v = L.symm v := fun v => by
      change g⁻¹ v = L.symm.toEquiv v
      rw [hLinveq]
    have hginv_decomp : ∀ (a : A) (b : B), L.symm (a ⊗ₜ[F] b) = gA.symm a ⊗ₜ[F] gB.symm b := by
      intro a b
      apply L.injective
      rw [L.apply_symm_apply, hdecomp, gA.apply_symm_apply, gB.apply_symm_apply]
    have hh_eq : h = g⁻¹ * leftTensorPerm (F := F) (B := B) y * (g⁻¹)⁻¹ := by
      rw [hy_eq]
      group
    rw [hh_eq, tensorDecomp_conj_leftTensor hginv_L hginv_decomp y]
    exact ⟨semilinearConj gA.symm y, hX_norm σ.symm gA.symm hgAsymm_SA y hyX, rfl⟩

end TensorNormalizer

/-! ## 3. Unconditional Goursat/perfectness tensor lifting (`X ⊗ 1 ≤ G_0`) -/

section GoursatPerfectLifting

variable {N PA PB : Type*} [Group N] [Group PA] [Group PB]

/-- Commutators absorb central factors: if `z₁, z₂` commute with `x₁, x₂` and with each
other, then `⁅x₁ * z₁, x₂ * z₂⁆ = ⁅x₁, x₂⁆`. -/
theorem commutator_mul_central_eq {G : Type*} [Group G]
    {x₁ x₂ z₁ z₂ : G}
    (h12 : x₁ * z₂ = z₂ * x₁) (h21 : x₂ * z₁ = z₁ * x₂)
    (h11 : x₁ * z₁ = z₁ * x₁)
    (hz12 : z₁ * z₂ = z₂ * z₁) :
    ⁅x₁ * z₁, x₂ * z₂⁆ = ⁅x₁, x₂⁆ := by
  have hz1_x1i : z₁ * x₁⁻¹ = x₁⁻¹ * z₁ := by
    calc z₁ * x₁⁻¹ = x₁⁻¹ * (x₁ * z₁) * x₁⁻¹ := by group
      _ = x₁⁻¹ * (z₁ * x₁) * x₁⁻¹ := by rw [h11]
      _ = x₁⁻¹ * z₁ := by group
  have hz2_x1i : z₂ * x₁⁻¹ = x₁⁻¹ * z₂ := by
    calc z₂ * x₁⁻¹ = x₁⁻¹ * (x₁ * z₂) * x₁⁻¹ := by group
      _ = x₁⁻¹ * (z₂ * x₁) * x₁⁻¹ := by rw [h12]
      _ = x₁⁻¹ * z₂ := by group
  have hz1i_x2 : z₁⁻¹ * x₂ = x₂ * z₁⁻¹ := by
    calc z₁⁻¹ * x₂ = z₁⁻¹ * (x₂ * z₁) * z₁⁻¹ := by group
      _ = z₁⁻¹ * (z₁ * x₂) * z₁⁻¹ := by rw [h21]
      _ = x₂ * z₁⁻¹ := by group
  have hz2i_x1i : z₂⁻¹ * x₁⁻¹ = x₁⁻¹ * z₂⁻¹ := by
    calc z₂⁻¹ * x₁⁻¹ = (x₁ * z₂)⁻¹ := by rw [mul_inv_rev]
      _ = (z₂ * x₁)⁻¹ := by rw [h12]
      _ = x₁⁻¹ * z₂⁻¹ := by rw [mul_inv_rev]
  have hz1i_x1i : z₁⁻¹ * x₁⁻¹ = x₁⁻¹ * z₁⁻¹ := by
    calc z₁⁻¹ * x₁⁻¹ = (x₁ * z₁)⁻¹ := by rw [mul_inv_rev]
      _ = (z₁ * x₁)⁻¹ := by rw [h11]
      _ = x₁⁻¹ * z₁⁻¹ := by rw [mul_inv_rev]
  have hz2_z1i : z₂ * z₁⁻¹ = z₁⁻¹ * z₂ := by
    calc z₂ * z₁⁻¹ = z₁⁻¹ * (z₁ * z₂) * z₁⁻¹ := by group
      _ = z₁⁻¹ * (z₂ * z₁) * z₁⁻¹ := by rw [hz12]
      _ = z₁⁻¹ * z₂ := by group
  simp only [commutatorElement_def, mul_inv_rev]
  calc x₁ * z₁ * (x₂ * z₂) * (z₁⁻¹ * x₁⁻¹) * (z₂⁻¹ * x₂⁻¹)
      = x₁ * (z₁ * x₂) * z₂ * (z₁⁻¹ * x₁⁻¹) * (z₂⁻¹ * x₂⁻¹) := by group
    _ = x₁ * (x₂ * z₁) * z₂ * (z₁⁻¹ * x₁⁻¹) * (z₂⁻¹ * x₂⁻¹) := by rw [h21]
    _ = x₁ * x₂ * z₁ * (z₂ * z₁⁻¹) * x₁⁻¹ * (z₂⁻¹ * x₂⁻¹) := by group
    _ = x₁ * x₂ * z₁ * (z₁⁻¹ * z₂) * x₁⁻¹ * (z₂⁻¹ * x₂⁻¹) := by rw [hz2_z1i]
    _ = x₁ * x₂ * (z₂ * x₁⁻¹) * (z₂⁻¹ * x₂⁻¹) := by group
    _ = x₁ * x₂ * (x₁⁻¹ * z₂) * (z₂⁻¹ * x₂⁻¹) := by rw [hz2_x1i]
    _ = x₁ * x₂ * x₁⁻¹ * x₂⁻¹ := by group

/-- **Unconditional Goursat/perfectness tensor lifting (`X ⊗ 1 ≤ G_0`).**
Inside an ambient normalizer `N` with projective factor maps `π_A : N →* PA` and
`π_B : N →* PB`:
- `X_emb` (modelling `X ⊗ 1`) lies in `ker π_B`, is perfect (`[X_emb, X_emb] = X_emb`),
  and has simple image `X_bar = π_A(X_emb)`;
- the joint kernel `Z = ker π_A ⊓ ker π_B` (scalars) is abelian and centralizes `X_emb`;
- `G_0` satisfies the explicit projected containment `X_bar ≤ π_A(G_0)`;
- no subgroup of `PB` surjects onto `X_bar` (representation-degree / order obstruction).

Then `X_emb ≤ G_0` unconditionally. -/
theorem goursat_perfect_tensor_lifting
    (G₀ X_emb : Subgroup N) (π_A : N →* PA) (π_B : N →* PB)
    (hX_kerB : X_emb ≤ π_B.ker)
    (hZ_cent : ∀ z ∈ π_A.ker ⊓ π_B.ker, ∀ x ∈ X_emb, x * z = z * x)
    (hZ_comm : ∀ z₁ ∈ π_A.ker ⊓ π_B.ker, ∀ z₂ ∈ π_A.ker ⊓ π_B.ker, z₁ * z₂ = z₂ * z₁)
    [IsSimpleGroup (X_emb.map π_A)]
    (hperf : ⁅X_emb, X_emb⁆ = X_emb)
    (hproj : X_emb.map π_A ≤ G₀.map π_A)
    (hno_quot : ¬ ∃ (K : Subgroup PB) (f : K →* X_emb.map π_A), Function.Surjective f) :
    X_emb ≤ G₀ := by
  let Xbar := X_emb.map π_A
  -- The projective pairing subgroup `L ≤ Xbar × PB` induced by `G₀ ⊓ π_A⁻¹(Xbar)`.
  let L : Subgroup (Xbar × PB) :=
    { carrier := {p | ∃ g ∈ G₀, (p.1 : PA) = π_A g ∧ p.2 = π_B g}
      one_mem' := ⟨1, G₀.one_mem, by simp, by simp⟩
      mul_mem' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨g₁, hg₁, ha₁, hb₁⟩ ⟨g₂, hg₂, ha₂, hb₂⟩
        dsimp only at ha₁ hb₁ ha₂ hb₂
        refine ⟨g₁ * g₂, G₀.mul_mem hg₁ hg₂, ?_, ?_⟩
        · change (a₁ : PA) * (a₂ : PA) = π_A (g₁ * g₂)
          rw [ha₁, ha₂, map_mul]
        · change b₁ * b₂ = π_B (g₁ * g₂)
          rw [hb₁, hb₂, map_mul]
      inv_mem' := by
        rintro ⟨a, b⟩ ⟨g, hg, ha, hb⟩
        dsimp only at ha hb
        refine ⟨g⁻¹, G₀.inv_mem hg, ?_, ?_⟩
        · change (a : PA)⁻¹ = π_A g⁻¹
          rw [ha, map_inv]
        · change b⁻¹ = π_B g⁻¹
          rw [hb, map_inv] }
  -- `L` surjects onto `Xbar` by the explicit projected containment `hproj`.
  have hL_top : L.map (MonoidHom.fst Xbar PB) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    have hyG : y ∈ G₀.map π_A := hproj hy
    rcases Subgroup.mem_map.mp hyG with ⟨g, hgG₀, hgy⟩
    exact Subgroup.mem_map.mpr ⟨(⟨y, hy⟩, π_B g), ⟨g, hgG₀, hgy.symm, rfl⟩, rfl⟩
  -- Apply `Dispatch.goursat_lifting`; rule out the second branch via `hno_quot`.
  have htop_bot : Subgroup.prod (⊤ : Subgroup Xbar) (⊥ : Subgroup PB) ≤ L := by
    rcases Dispatch.goursat_lifting L hL_top with h1 | ⟨f, hfsurj, hsnd_inj⟩
    · exact h1
    · exfalso
      let ψ : L →* PB := (MonoidHom.snd Xbar PB).comp L.subtype
      have hψ_inj : Function.Injective ψ := hsnd_inj
      let e : L ≃* ψ.range :=
        MulEquiv.ofBijective ψ.rangeRestrict
          ⟨fun u v huv => hψ_inj (congrArg Subtype.val huv), ψ.rangeRestrict_surjective⟩
      refine hno_quot ⟨ψ.range, f.comp e.symm.toMonoidHom, ?_⟩
      exact hfsurj.comp e.symm.surjective
  -- Every `x ∈ X_emb` lifts to `g ∈ G₀` modulo the central kernel `Z = ker π_A ⊓ ker π_B`.
  have hlift : ∀ x ∈ X_emb, ∃ g ∈ G₀, ∃ z ∈ π_A.ker ⊓ π_B.ker, g = x * z := by
    intro x hx
    have hxbar : π_A x ∈ Xbar := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    have hmem : (⟨π_A x, hxbar⟩, (1 : PB)) ∈ L :=
      htop_bot (Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl⟩)
    rcases hmem with ⟨g, hgG₀, hga, hgb⟩
    have hpiA : π_A g = π_A x := hga.symm
    have hpiB : π_B g = 1 := hgb.symm
    have hxB : π_B x = 1 := hX_kerB hx
    refine ⟨g, hgG₀, x⁻¹ * g, ⟨?_, ?_⟩, by group⟩
    · change π_A (x⁻¹ * g) = 1
      rw [map_mul, map_inv, hpiA, inv_mul_cancel]
    · change π_B (x⁻¹ * g) = 1
      rw [map_mul, map_inv, hxB, hpiB, inv_one, mul_one]
  -- Perfection `[X_emb, X_emb] = X_emb` eliminates the central kernel factors `z`.
  rw [← hperf, Subgroup.commutator_le]
  intro x₁ hx₁ x₂ hx₂
  obtain ⟨g₁, hg₁, z₁, hz₁, rfl⟩ := hlift x₁ hx₁
  obtain ⟨g₂, hg₂, z₂, hz₂, rfl⟩ := hlift x₂ hx₂
  have hcomm : ⁅x₁ * z₁, x₂ * z₂⁆ = ⁅x₁, x₂⁆ :=
    commutator_mul_central_eq
      (hZ_cent z₂ hz₂ x₁ hx₁) (hZ_cent z₁ hz₁ x₂ hx₂)
      (hZ_cent z₁ hz₁ x₁ hx₁)
      (hZ_comm z₁ hz₁ z₂ hz₂)
  rw [← hcomm, commutatorElement_def]
  exact G₀.mul_mem (G₀.mul_mem (G₀.mul_mem hg₁ hg₂) (G₀.inv_mem hg₁)) (G₀.inv_mem hg₂)

/-- **Graph-homomorphism variant of Goursat/perfectness tensor lifting.** When `G_0` has
trivial intersection with the second coordinate kernel (`G_0 ⊓ ker π_A ≤ ker π_B`), the
absence of any nontrivial homomorphism `X_bar →* PB` suffices to prove `X_emb ≤ G_0`. -/
theorem goursat_perfect_tensor_lifting_of_no_nontrivial_hom
    (G₀ X_emb : Subgroup N) (π_A : N →* PA) (π_B : N →* PB)
    (hX_kerB : X_emb ≤ π_B.ker)
    (hZ_cent : ∀ z ∈ π_A.ker ⊓ π_B.ker, ∀ x ∈ X_emb, x * z = z * x)
    (hZ_comm : ∀ z₁ ∈ π_A.ker ⊓ π_B.ker, ∀ z₂ ∈ π_A.ker ⊓ π_B.ker, z₁ * z₂ = z₂ * z₁)
    [IsSimpleGroup (X_emb.map π_A)]
    (hperf : ⁅X_emb, X_emb⁆ = X_emb)
    (hproj : X_emb.map π_A ≤ G₀.map π_A)
    (hker_triv : G₀ ⊓ π_A.ker ≤ π_B.ker)
    (hno_hom : ∀ φ : X_emb.map π_A →* PB, φ = 1) :
    X_emb ≤ G₀ := by
  let Xbar := X_emb.map π_A
  let L : Subgroup (Xbar × PB) :=
    { carrier := {p | ∃ g ∈ G₀, (p.1 : PA) = π_A g ∧ p.2 = π_B g}
      one_mem' := ⟨1, G₀.one_mem, by simp, by simp⟩
      mul_mem' := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨g₁, hg₁, ha₁, hb₁⟩ ⟨g₂, hg₂, ha₂, hb₂⟩
        dsimp only at ha₁ hb₁ ha₂ hb₂
        refine ⟨g₁ * g₂, G₀.mul_mem hg₁ hg₂, ?_, ?_⟩
        · change (a₁ : PA) * (a₂ : PA) = π_A (g₁ * g₂)
          rw [ha₁, ha₂, map_mul]
        · change b₁ * b₂ = π_B (g₁ * g₂)
          rw [hb₁, hb₂, map_mul]
      inv_mem' := by
        rintro ⟨a, b⟩ ⟨g, hg, ha, hb⟩
        dsimp only at ha hb
        refine ⟨g⁻¹, G₀.inv_mem hg, ?_, ?_⟩
        · change (a : PA)⁻¹ = π_A g⁻¹
          rw [ha, map_inv]
        · change b⁻¹ = π_B g⁻¹
          rw [hb, map_inv] }
  have hL_top : L.map (MonoidHom.fst Xbar PB) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    rcases Subgroup.mem_map.mp (hproj hy) with ⟨g, hgG₀, hgy⟩
    exact Subgroup.mem_map.mpr ⟨(⟨y, hy⟩, π_B g), ⟨g, hgG₀, hgy.symm, rfl⟩, rfl⟩
  have hL_ker2 : L ⊓ Subgroup.prod (⊥ : Subgroup Xbar) (⊤ : Subgroup PB) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨a, b⟩ ⟨⟨g, hgG₀, ha, hb⟩, hprod⟩
    have ha1 : a = 1 := Subgroup.mem_bot.mp (Subgroup.mem_prod.mp hprod).1
    have hgA : g ∈ π_A.ker := by
      change π_A g = 1
      rw [← ha, ha1]; rfl
    have hgB : π_B g = 1 := hker_triv ⟨hgG₀, hgA⟩
    have hb1 : b = 1 := hb.trans hgB
    exact Subgroup.mem_bot.mpr (Prod.ext ha1 hb1)
  have htop_bot : Subgroup.prod (⊤ : Subgroup Xbar) (⊥ : Subgroup PB) ≤ L := by
    rcases Dispatch.pointKernel_eq_bot_or_top L hL_top with hbot | htop
    · exfalso
      obtain ⟨φ, hφ_inj, _⟩ := Dispatch.goursat_graph L hL_top hbot hL_ker2
      have hφ1 : φ = 1 := hno_hom φ
      obtain ⟨s, hs⟩ := exists_ne (1 : Xbar)
      have heq : φ s = φ 1 := by rw [hφ1]; rfl
      exact hs (hφ_inj heq)
    · exact Dispatch.prod_top_bot_le_of_pointKernel_eq_top L htop
  -- Lift modulo `Z` and eliminate via perfection.
  rw [← hperf, Subgroup.commutator_le]
  intro x₁ hx₁ x₂ hx₂
  have hlift : ∀ x ∈ X_emb, ∃ g ∈ G₀, ∃ z ∈ π_A.ker ⊓ π_B.ker, g = x * z := by
    intro x hx
    have hxbar : π_A x ∈ Xbar := Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    have hmem : (⟨π_A x, hxbar⟩, (1 : PB)) ∈ L :=
      htop_bot (Subgroup.mem_prod.mpr ⟨Subgroup.mem_top _, Subgroup.mem_bot.mpr rfl⟩)
    rcases hmem with ⟨g, hgG₀, hga, hgb⟩
    refine ⟨g, hgG₀, x⁻¹ * g, ⟨?_, ?_⟩, by group⟩
    · change π_A (x⁻¹ * g) = 1
      rw [map_mul, map_inv, ← hga, inv_mul_cancel]
    · change π_B (x⁻¹ * g) = 1
      rw [map_mul, map_inv, hX_kerB hx, ← hgb, inv_one, mul_one]
  obtain ⟨g₁, hg₁, z₁, hz₁, rfl⟩ := hlift x₁ hx₁
  obtain ⟨g₂, hg₂, z₂, hz₂, rfl⟩ := hlift x₂ hx₂
  have hcomm : ⁅x₁ * z₁, x₂ * z₂⁆ = ⁅x₁, x₂⁆ :=
    commutator_mul_central_eq
      (hZ_cent z₂ hz₂ x₁ hx₁) (hZ_cent z₁ hz₁ x₂ hx₂)
      (hZ_cent z₁ hz₁ x₁ hx₁)
      (hZ_comm z₁ hz₁ z₂ hz₂)
  rw [← hcomm, commutatorElement_def]
  exact G₀.mul_mem (G₀.mul_mem (G₀.mul_mem hg₁ hg₂) (G₀.inv_mem hg₁)) (G₀.inv_mem hg₂)

/-- **Order obstruction:** if `|PB| < |X_bar|`, no subgroup of `PB` can surject onto `X_bar`. -/
theorem no_surjection_of_card_lt {S B : Type*} [Group S] [Group B] [Finite B]
    (hcard : Nat.card B < Nat.card S) :
    ¬ ∃ (K : Subgroup B) (f : K →* S), Function.Surjective f := by
  rintro ⟨K, f, hfsurj⟩
  have h1 : Nat.card S ≤ Nat.card K := Nat.card_le_card_of_surjective f hfsurj
  have h2 : Nat.card K ≤ Nat.card B := Nat.card_le_card_of_injective K.subtype Subtype.val_injective
  omega

/-- Direct cardinality corollary of `goursat_perfect_tensor_lifting`: when `|PB| < |X_bar|`
(for instance when `a' > 6 b` in `Dispatch.six_mul_lt_of_sq_add_sq_add_two_lt_seven_mul`),
the quotient obstruction holds automatically and `X_emb ≤ G_0`. -/
theorem goursat_perfect_tensor_lifting_of_card_lt
    (G₀ X_emb : Subgroup N) (π_A : N →* PA) (π_B : N →* PB) [Finite PB]
    (hX_kerB : X_emb ≤ π_B.ker)
    (hZ_cent : ∀ z ∈ π_A.ker ⊓ π_B.ker, ∀ x ∈ X_emb, x * z = z * x)
    (hZ_comm : ∀ z₁ ∈ π_A.ker ⊓ π_B.ker, ∀ z₂ ∈ π_A.ker ⊓ π_B.ker, z₁ * z₂ = z₂ * z₁)
    [IsSimpleGroup (X_emb.map π_A)]
    (hperf : ⁅X_emb, X_emb⁆ = X_emb)
    (hproj : X_emb.map π_A ≤ G₀.map π_A)
    (hcard : Nat.card PB < Nat.card (X_emb.map π_A)) :
    X_emb ≤ G₀ :=
  goursat_perfect_tensor_lifting G₀ X_emb π_A π_B hX_kerB hZ_cent hZ_comm hperf hproj
    (no_surjection_of_card_lt hcard)

end GoursatPerfectLifting

/-! ## 4. Flag/antiflag semilinear socle certification (`H^+ ≤ PΓL_d(q)`, `[H : H^+] ≤ 2`) -/

section FlagAntiflagSemilinear

/-- Action of the orientation-preserving subgroup `H^+ = Dispatch.OrientationPlus P`
on the point part `{x : X // x ∈ P}`. -/
@[instance_reducible]
def orientationPlusPartAction {H X : Type*} [Group H] [MulAction H X] [Fintype X] [DecidableEq X]
    (P : Finset X) :
    MulAction (Dispatch.OrientationPlus (G := H) P) {x : X // x ∈ P} where
  smul g x :=
    ⟨g.1 • x.1,
      (Dispatch.mem_iff_smul_mem_of_smulFinset_eq (Dispatch.mem_OrientationPlus.mp g.2)).mp x.2⟩
  one_smul x := Subtype.ext (one_smul H x.1)
  mul_smul g₁ g₂ x := Subtype.ext (mul_smul g₁.1 g₂.1 x.1)

/-- **Index-2 order bound for `H^+`.** For any group `H` acting on a finite set `X` preserving
the partition `{P, Pᶜ}`, `|H| ≤ 2 · |H^+|`. -/
theorem card_le_two_mul_card_orientationPlus {H X : Type*} [Group H] [MulAction H X]
    [Fintype X] [DecidableEq X] {P : Finset X}
    (hP : ∀ g : H, Dispatch.smulFinset g P = P ∨ Dispatch.smulFinset g P = Pᶜ) :
    Nat.card H ≤ 2 * Nat.card (Dispatch.OrientationPlus (G := H) P) := by
  have hidx : (Dispatch.OrientationPlus (G := H) P).index ≤ 2 :=
    Dispatch.OrientationPlus.index_le_two hP
  have hmul : Nat.card (Dispatch.OrientationPlus (G := H) P) *
      (Dispatch.OrientationPlus (G := H) P).index = Nat.card H :=
    Subgroup.card_mul_index (Dispatch.OrientationPlus (G := H) P)
  calc Nat.card H
      = Nat.card (Dispatch.OrientationPlus (G := H) P) *
          (Dispatch.OrientationPlus (G := H) P).index := hmul.symm
    _ ≤ Nat.card (Dispatch.OrientationPlus (G := H) P) * 2 :=
        Nat.mul_le_mul_left _ hidx
    _ = 2 * Nat.card (Dispatch.OrientationPlus (G := H) P) := Nat.mul_comm _ _

/-- **Index-2 strict order transfer.** If `2 * B < |H|`, then `B < |H^+|` directly on the
semilinear subgroup `H^+` (no passage to `H ∩ PGL_d(q)` is needed). -/
theorem lt_card_orientationPlus_of_two_mul_lt {H X : Type*} [Group H] [MulAction H X]
    [Fintype X] [DecidableEq X] {P : Finset X}
    (hP : ∀ g : H, Dispatch.smulFinset g P = P ∨ Dispatch.smulFinset g P = Pᶜ)
    {B : ℕ} (hB : 2 * B < Nat.card H) :
    B < Nat.card (Dispatch.OrientationPlus (G := H) P) := by
  have hle := card_le_two_mul_card_orientationPlus hP
  omega

/-- **Transitivity transfer from `H` on `X = P ⊔ Pᶜ` to `H^+` on `P`.** Any element of `H`
mapping a point of `P` into `P` cannot swap `P` with `Pᶜ`, so it lies in `H^+`. Thus
transitivity of `H` on `X` implies transitivity of `H^+` on `P` unconditionally. -/
theorem orientationPlus_isPretransitive_of_isPretransitive {H X : Type*} [Group H]
    [MulAction H X] [Fintype X] [DecidableEq X] {P : Finset X}
    (hP : ∀ g : H, Dispatch.smulFinset g P = P ∨ Dispatch.smulFinset g P = Pᶜ)
    (htrans : MulAction.IsPretransitive H X) :
    ∀ x ∈ P, ∀ y ∈ P, ∃ g ∈ Dispatch.OrientationPlus (G := H) P, g • x = y := by
  intro x hx y hy
  obtain ⟨g, hg⟩ := htrans.exists_smul_eq x y
  refine ⟨g, ?_, hg⟩
  rw [Dispatch.mem_OrientationPlus]
  refine (hP g).resolve_right fun hcompl => ?_
  have hy_in : y ∈ Dispatch.smulFinset g P := by
    rw [← hg]
    exact Dispatch.smul_mem_smulFinset.mpr hx
  rw [hcompl, Finset.mem_compl] at hy_in
  exact hy_in hy

/-- **Irreducibility of `R_P` over `K^+ = L^{H^+}` certifies `H^+`-transitivity on `P`.**
If `R_P(Y) = ∏_{x ∈ P} (Y - y x)` is the lift of an irreducible polynomial `r_P ∈ K^+[Y]`
for an `H`-equivariant `y : X → L`, then `H^+` acts transitively on `P` (directly on the
semilinear subgroup `H^+`, without ever assuming `H ∩ PGL_d(q)` is transitive). -/
theorem orientationPlus_isPretransitive_of_partProduct_irreducible
    {H X K L : Type*} [Group H] [Fintype H] [MulAction H X] [Fintype X] [DecidableEq X]
    [Field K] [Field L] [Algebra K L]
    (ρ : H →* (L ≃ₐ[K] L)) {P : Finset X} {y : X → L}
    (hy : Dispatch.IsEquivariant ρ y)
    {rP : Polynomial (IntermediateField.fixedField ((Dispatch.OrientationPlus (G := H) P).map ρ))}
    (hrP_map : rP.map
      (IntermediateField.fixedField ((Dispatch.OrientationPlus (G := H) P).map ρ)).val =
      Dispatch.partProduct P y)
    (hrP_irr : Irreducible rP) :
    ∀ x ∈ P, ∀ x' ∈ P, ∃ g ∈ Dispatch.OrientationPlus (G := H) P, g • x = x' := by
  classical
  let Kplus := IntermediateField.fixedField ((Dispatch.OrientationPlus (G := H) P).map ρ)
  let ι : Kplus →+* L := Kplus.val
  have hι_inj : Function.Injective ι := Subtype.val_injective
  intro x₀ hx₀
  -- Define the `H^+`-orbit `O ⊆ P` of `x₀`.
  let O : Finset X := Finset.univ.image (fun g : Dispatch.OrientationPlus (G := H) P => g.1 • x₀)
  have hO_sub : O ⊆ P := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨g, -, rfl⟩
    exact (Dispatch.mem_iff_smul_mem_of_smulFinset_eq (Dispatch.mem_OrientationPlus.mp g.2)).mp hx₀
  have hx₀O : x₀ ∈ O :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ _, one_smul H x₀⟩
  have hO_inv : ∀ g ∈ Dispatch.OrientationPlus (G := H) P, Dispatch.smulFinset g O = O := by
    intro g hg
    ext z
    rw [Dispatch.mem_smulFinset]
    simp only [O, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨⟨g, hg⟩ * h, ?_⟩
      change (g * h.1) • x₀ = z
      rw [mul_smul, hh, smul_inv_smul]
    · rintro ⟨h, hh⟩
      refine ⟨⟨g, hg⟩⁻¹ * h, ?_⟩
      change (g⁻¹ * h.1) • x₀ = g⁻¹ • z
      rw [mul_smul, hh]
  have hQ_coeff : ∀ (S : Finset X),
      (∀ g ∈ Dispatch.OrientationPlus (G := H) P, Dispatch.smulFinset g S = S) →
      ∀ n : ℕ, (Dispatch.partProduct S y).coeff n ∈ Kplus := by
    intro S hS n
    rw [IntermediateField.mem_fixedField_iff]
    rintro f hf
    rcases hf with ⟨g, hg, rfl⟩
    have hmap : (Dispatch.partProduct S y).map (ρ g : L →+* L) = Dispatch.partProduct S y := by
      have hprod : ∏ x ∈ S, (Polynomial.X - Polynomial.C ((ρ g : L →+* L) (y x))) =
          ∏ x ∈ S, (Polynomial.X - Polynomial.C (y x)) := by
        refine Finset.prod_bijective (fun x => g • x)
          ⟨MulAction.injective g, MulAction.surjective g⟩
          (fun x => Dispatch.mem_iff_smul_mem_of_smulFinset_eq (hS g hg))
          (fun x _ => by rw [hy g x])
      rw [Dispatch.partProduct, Polynomial.map_prod]
      simpa only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] using hprod
    have hcoeff : (ρ g : L →+* L) ((Dispatch.partProduct S y).coeff n) =
        (Dispatch.partProduct S y).coeff n := by
      rw [← Polynomial.coeff_map, hmap]
    exact hcoeff
  have hPO_inv : ∀ g ∈ Dispatch.OrientationPlus (G := H) P,
      Dispatch.smulFinset g (P \ O) = P \ O := by
    intro g hg
    ext z
    rw [Dispatch.mem_smulFinset, Finset.mem_sdiff, Finset.mem_sdiff]
    have hgP := Dispatch.mem_OrientationPlus.mp (inv_mem hg)
    have hgO := hO_inv g⁻¹ (inv_mem hg)
    constructor
    · rintro ⟨hzP, hzO⟩
      refine ⟨?_, fun h => hzO ?_⟩
      · have h1 := (Dispatch.mem_iff_smul_mem_of_smulFinset_eq hgP (x := z)).mpr hzP
        exact h1
      · exact (Dispatch.mem_iff_smul_mem_of_smulFinset_eq hgO (x := z)).mp h
    · rintro ⟨hzP, hzO⟩
      refine ⟨?_, fun h => hzO ?_⟩
      · exact (Dispatch.mem_iff_smul_mem_of_smulFinset_eq hgP (x := z)).mp hzP
      · exact (Dispatch.mem_iff_smul_mem_of_smulFinset_eq hgO (x := z)).mpr h
  -- Descend `partProduct O y` and `partProduct (P \ O) y` to `K^+[Y]`.
  let descend : ∀ (S : Finset X),
      (∀ n : ℕ, (Dispatch.partProduct S y).coeff n ∈ Kplus) →
      {q : Polynomial Kplus // q.map ι = Dispatch.partProduct S y} := fun S hS =>
    ⟨∑ n ∈ (Dispatch.partProduct S y).support,
        Polynomial.monomial n ⟨(Dispatch.partProduct S y).coeff n, hS n⟩, by
      ext m
      rw [Polynomial.coeff_map]
      have hsum_coeff :
          (∑ n ∈ (Dispatch.partProduct S y).support,
            Polynomial.monomial n (⟨(Dispatch.partProduct S y).coeff n, hS n⟩ : Kplus)).coeff m =
          ∑ n ∈ (Dispatch.partProduct S y).support,
            (Polynomial.monomial n (⟨(Dispatch.partProduct S y).coeff n, hS n⟩ : Kplus)).coeff m :=
        map_sum (Polynomial.lcoeff Kplus m) _ _
      rw [hsum_coeff]
      simp only [Polynomial.coeff_monomial]
      by_cases hm : m ∈ (Dispatch.partProduct S y).support
      · rw [Finset.sum_eq_single m]
        · simp [ι]
        · intro b _ hbm; simp [hbm]
        · intro h; exact absurd hm h
      · rw [Finset.sum_eq_zero (fun b hb => by
          have hbm : b ≠ m := fun h => hm (h ▸ hb)
          simp [hbm])]
        rw [map_zero]
        exact (Polynomial.notMem_support_iff.mp hm).symm⟩
  obtain ⟨qO, hqO⟩ := descend O (hQ_coeff O hO_inv)
  obtain ⟨qC, hqC⟩ := descend (P \ O) (hQ_coeff (P \ O) hPO_inv)
  -- `rP = qO * qC` in `K^+[Y]`.
  have hprod_L : Dispatch.partProduct O y * Dispatch.partProduct (P \ O) y =
      Dispatch.partProduct P y := by
    unfold Dispatch.partProduct
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hO_sub]
  have hrP_eq : rP = qO * qC := by
    apply Polynomial.map_injective ι hι_inj
    rw [Polynomial.map_mul, hqO, hqC, hprod_L, hrP_map]
  -- Degrees: `natDegree qO = O.card ≥ 1`, so `qO` is not a unit.
  have hdeg_map : ∀ (S : Finset X) (q : Polynomial Kplus),
      q.map ι = Dispatch.partProduct S y → q.natDegree = S.card := by
    intro S q hq
    have hdeg1 : (q.map ι).natDegree = q.natDegree := Polynomial.natDegree_map_eq_of_injective hι_inj _
    have hdeg2 : (Dispatch.partProduct S y).natDegree = S.card := by
      unfold Dispatch.partProduct
      have h := Polynomial.natDegree_prod_of_monic (s := S)
        (f := fun x => Polynomial.X - Polynomial.C (y x))
        (fun x _ => Polynomial.monic_X_sub_C _)
      simp [h]
    rw [← hdeg1, hq, hdeg2]
  have hdeg_qO : qO.natDegree = O.card := hdeg_map O qO hqO
  have hdeg_qC : qC.natDegree = (P \ O).card := hdeg_map (P \ O) qC hqC
  have hqO_not_unit : ¬ IsUnit qO := by
    intro hu
    have h0 : qO.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    have hpos : 0 < O.card := Finset.card_pos.mpr ⟨x₀, hx₀O⟩
    omega
  have hqC_unit : IsUnit qC := (hrP_irr.isUnit_or_isUnit hrP_eq).resolve_left hqO_not_unit
  have hPO_empty : (P \ O).card = 0 := by
    rw [← hdeg_qC]
    exact Polynomial.natDegree_eq_zero_of_isUnit hqC_unit
  have hP_eq_O : P = O := by
    have hsdiff : P \ O = ∅ := Finset.card_eq_zero.mp hPO_empty
    exact Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff) hO_sub
  intro x' hx'
  rw [hP_eq_O] at hx'
  rcases Finset.mem_image.mp hx' with ⟨g, -, rfl⟩
  exact ⟨g.1, g.2, rfl⟩

/-- **Flag/antiflag semilinear socle certification.** Let `H ≤ A` act on `X = P ⊔ Pᶜ`
preserving `{P, Pᶜ}`, with orientation-preserving subgroup `H^+ = H ∩ Stab(P) ≤ PΓL`
(of index `≤ 2` in `H`). Given:
- `H^+`-transitivity on `P` (certified either by `orientationPlus_isPretransitive_of_isPretransitive`
  or by `orientationPlus_isPretransitive_of_partProduct_irreducible`),
- order bound `2 * B < |H|`, and
- the explicit `GGP23` semilinear classification hypothesis on `PΓL` (passed as a hypothesis,
  never an axiom),

then the socle `T` lies directly in `H^+ ≤ H` without ever assuming `H ∩ PGL` is transitive. -/
theorem flag_antiflag_semilinear_socle_cert
    {A X : Type*} [Group A] [MulAction A X] [Fintype X] [DecidableEq X]
    {P : Finset X} {H PΓL T : Subgroup A}
    (hP : ∀ g : H, Dispatch.smulFinset g P = P ∨ Dispatch.smulFinset g P = Pᶜ)
    (hHplus_le : (Dispatch.OrientationPlus (G := H) P).map H.subtype ≤ PΓL)
    (hHplus_trans : ∀ x ∈ P, ∀ y ∈ P, ∃ g ∈ Dispatch.OrientationPlus (G := H) P, g • x = y)
    {B : ℕ} (hcard : 2 * B < Nat.card H)
    (hGGP : ∀ K : Subgroup A, K ≤ PΓL →
      (∀ x ∈ P, ∀ y ∈ P, ∃ k ∈ K, k • x = y) → B < Nat.card K → T ≤ K) :
    T ≤ (Dispatch.OrientationPlus (G := H) P).map H.subtype ∧ T ≤ H := by
  let Hplus : Subgroup A := (Dispatch.OrientationPlus (G := H) P).map H.subtype
  have htransA : ∀ x ∈ P, ∀ y ∈ P, ∃ k ∈ Hplus, k • x = y := by
    intro x hx y hy
    obtain ⟨g, hg, hgx⟩ := hHplus_trans x hx y hy
    exact ⟨g.1, Subgroup.mem_map.mpr ⟨g, hg, rfl⟩, hgx⟩
  have hcard_eq : Nat.card Hplus = Nat.card (Dispatch.OrientationPlus (G := H) P) := by
    let e : Dispatch.OrientationPlus (G := H) P ≃ Hplus :=
      Equiv.ofBijective
        (fun g => ⟨g.1.1, Subgroup.mem_map.mpr ⟨g.1, g.2, rfl⟩⟩)
        ⟨fun u v huv => by
          apply Subtype.ext
          apply Subtype.ext
          exact congrArg (fun p : Hplus => p.1) huv,
         by
          rintro ⟨a, ha⟩
          rcases Subgroup.mem_map.mp ha with ⟨g, hg, rfl⟩
          exact ⟨⟨g, hg⟩, rfl⟩⟩
    exact (Nat.card_congr e).symm
  have hB_Hplus : B < Nat.card Hplus := by
    rw [hcard_eq]
    exact lt_card_orientationPlus_of_two_mul_lt hP hcard
  have hT_Hplus : T ≤ Hplus := hGGP Hplus hHplus_le htransA hB_Hplus
  have hHplus_H : Hplus ≤ H := by
    rintro _ ⟨g, -, rfl⟩
    exact g.2
  exact ⟨hT_Hplus, hT_Hplus.trans hHplus_H⟩

end FlagAntiflagSemilinear

/-! ## 5. End-to-end composition into `Dispatch.BranchProcedure` & `Dispatch.firstAccept_dispatch` -/

section EndToEndDispatch

/-- A certifying branch specification for a target group `G ≤ A`: acceptance unconditionally
certifies a sandwich `socle ≤ G ≤ overgroup`, and the coset test recovers `G` exactly from
that sandwich. -/
structure CertifyingBranchSpec (Input A : Type*) [Group A] (G : Subgroup A) where
  /-- Decidable recognition tests `RecognitionTests_i`. -/
  accepts : Input → Bool
  /-- Subgroup returned by the outer coset separation step. -/
  output : Input → Subgroup A
  /-- Certified lower bound `S_i`. -/
  socle : Subgroup A
  /-- Certified upper bound `A_i`. -/
  overgroup : Subgroup A
  /-- Unconditional recognition soundness: `RecognitionTests_i → S_i ≤ G ≤ A_i`. -/
  recognition_certifies_sandwich : ∀ x : Input, accepts x = true → socle ≤ G ∧ G ≤ overgroup
  /-- Coset-test exactness: `S_i ≤ G ≤ A_i → output x = G`. -/
  coset_recovers_G : ∀ x : Input, accepts x = true → socle ≤ G → G ≤ overgroup → output x = G

/-- View a `CertifyingBranchSpec` as a `Dispatch.BranchProcedure`. -/
def CertifyingBranchSpec.toBranchProcedure {Input A : Type*} [Group A] {G : Subgroup A}
    (spec : CertifyingBranchSpec Input A G) : Dispatch.BranchProcedure Input A where
  accepts := spec.accepts
  output := spec.output

/-- Every `CertifyingBranchSpec` satisfies `Dispatch.BranchProcedure.Sound` unconditionally. -/
theorem CertifyingBranchSpec.sound {Input A : Type*} [Group A] {G : Subgroup A}
    (spec : CertifyingBranchSpec Input A G) :
    spec.toBranchProcedure.Sound G := by
  intro x hacc
  obtain ⟨hS, hA⟩ := spec.recognition_certifies_sandwich x hacc
  exact spec.coset_recovers_G x hacc hS hA

/-- **Outer coset recovery from a certified sandwich `S ≤ G ≤ A`.**
Composes directly with `CosetTransportAndBounds.galois_eq_minpoly_rootSet`: if `Θ` separates
`A / S` at `α`, then the subset `{a ∈ A | minpoly K (Θ(α)) (Θ^a(α)) = 0}` is identically
the Galois subgroup `G = actG.range`. -/
theorem cosetRootSet_eq_galois_of_sandwich
    {K L Ω : Type*} [Field K] [Field L] [Algebra K L] [Normal K L]
    (actG : (L ≃ₐ[K] L) →* Equiv.Perm Ω) (α : Ω → L)
    (hact : ∀ (σ : L ≃ₐ[K] L) (i : Ω), σ (α i) = α (actG σ i))
    (A S : Subgroup (Equiv.Perm Ω))
    (hSG : S ≤ actG.range) (hGA : actG.range ≤ A)
    (Θ : MvPolynomial Ω K) (halg : IsAlgebraic K (MvPolynomial.aeval α Θ))
    (hsep : ∀ a ∈ A, ∀ b ∈ A,
      MvPolynomial.aeval α (MvPolynomial.rename a Θ) =
        MvPolynomial.aeval α (MvPolynomial.rename b Θ) →
      b⁻¹ * a ∈ S) :
    {a : Equiv.Perm Ω | a ∈ A ∧
      Polynomial.aeval (MvPolynomial.aeval α (MvPolynomial.rename a Θ))
        (minpoly K (MvPolynomial.aeval α Θ)) = 0} =
      (actG.range : Set (Equiv.Perm Ω)) := by
  ext a
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe]
  constructor
  · rintro ⟨haA, hroot⟩
    exact (galois_eq_minpoly_rootSet actG α hact A S hSG hGA Θ halg hsep a haA).mp hroot
  · intro haG
    have haA : a ∈ A := hGA haG
    exact ⟨haA, (galois_eq_minpoly_rootSet actG α hact A S hSG hGA Θ halg hsep a haA).mpr haG⟩

/-- **Complete unconditional affine-tensor recognition sandwich (`Parts 1 + 2 + 3`).**
Combines:
1. Unconditional affine containment (`E_4` or parallelogram preservation → `G ≤ AGL(V)`),
2. Unconditional tensor normalizer (`S_0 = ι(S_A ⊗ W_B)` + slice preservation → `G_0 ≤ N_{ΓL}(X ⊗ 1)`),
3. Unconditional Goursat/perfectness tensor lifting (`X ⊗ 1 ≤ G_0`), and
4. The affine sandwich bridge (`T(V) ≤ G`),

to prove the literal sandwich
`T(V) ⊔ (X ⊗ 1) ≤ G ≤ T(V) ⊔ (ΓL(V) ⊓ N(X ⊗ 1))` inside `Equiv.Perm (A ⊗_F B)`. -/
theorem affineTensor_certifies_sandwich
    {p : ℕ} [Fact p.Prime] {F A B : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [Module (ZMod p) (A ⊗[F] B)]
    (hdim : 2 ≤ Module.finrank F A) [Nontrivial B]
    {S_A : Set A} {W_B : Set B}
    (hSA_nz : (0 : A) ∉ S_A)
    (hSA_scale : ∀ (c : Fˣ) {a : A}, a ∈ S_A → (c : F) • a ∈ S_A)
    (hWB_ne : W_B.Nonempty) (hWB_nz : (0 : B) ∉ W_B)
    {X : Subgroup (A ≃ₗ[F] A)}
    (hX_norm : ∀ (σ : F ≃+* F) (gA : SemilinearAut σ A),
      (∀ a : A, gA a ∈ S_A ↔ a ∈ S_A) → ∀ x ∈ X, semilinearConj gA x ∈ X)
    {G : Subgroup (Equiv.Perm (A ⊗[F] B))}
    -- Step (A): translations + affine containment (certified by `affine_containment_of_E4`
    -- or `affine_containment_of_parallelograms`)
    (hTG : TranslationSubgroup (A ⊗[F] B) ≤ G)
    (hGAGL : G ≤ AGL p (A ⊗[F] B))
    -- Step (B): tensor slices + orbital rank-1 set on `G_0 = G ⊓ Stab(0)`
    (hG0_gamma : G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B) ≤
      GammaLPerm F (A ⊗[F] B))
    (hG0_col : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      PreservesColSlices (F := F) g)
    (hG0_row : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      PreservesRowSlices (F := F) g)
    (hG0_S0 : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      ∀ v, g v ∈ orbitalRankOneSet (F := F) S_A W_B ↔
        v ∈ orbitalRankOneSet (F := F) S_A W_B)
    -- Steps (C)–(D): projective factor maps on `N = ΓL ⊓ N(X ⊗ 1)`, perfection, and Goursat lifting
    {PA PB : Type*} [Group PA] [Group PB]
    (π_A : ↥(tensorNormalizer F A B X) →* PA)
    (π_B : ↥(tensorNormalizer F A B X) →* PB)
    (hX_sub_N : leftTensorSubgroup (F := F) (B := B) X ≤ tensorNormalizer F A B X)
    (hX_kerB : (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X) ≤
      π_B.ker)
    (hZ_cent : ∀ z ∈ π_A.ker ⊓ π_B.ker,
      ∀ x ∈ (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X),
        x * z = z * x)
    (hZ_comm : ∀ z₁ ∈ π_A.ker ⊓ π_B.ker, ∀ z₂ ∈ π_A.ker ⊓ π_B.ker, z₁ * z₂ = z₂ * z₁)
    [IsSimpleGroup
      (((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A)]
    (hperf :
      ⁅(leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X),
        (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)⁆ =
        (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X))
    (hproj :
      ((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A ≤
      ((G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B)).subgroupOf
        (tensorNormalizer F A B X)).map π_A)
    (hno_quot : ¬ ∃ (K : Subgroup PB)
      (f : K →*
        ((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A),
      Function.Surjective f) :
    G ≤ AGL p (A ⊗[F] B) ∧
      TranslationSubgroup (A ⊗[F] B) ⊔ leftTensorSubgroup (F := F) (B := B) X ≤ G ∧
      G ≤ TranslationSubgroup (A ⊗[F] B) ⊔ tensorNormalizer F A B X := by
  let N := tensorNormalizer F A B X
  let G₀ := G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B)
  -- Step (B): `G_0 ≤ N`
  have hG0N : G₀ ≤ N :=
    tensor_normalizer_containment hdim hSA_nz hSA_scale hWB_ne hWB_nz hX_norm
      hG0_gamma hG0_col hG0_row hG0_S0
  -- Step (C)+(D): `X ⊗ 1 ≤ G_0` via Goursat/perfectness lifting inside `N`
  have hX_le_G0_in_N :
      (leftTensorSubgroup (F := F) (B := B) X).subgroupOf N ≤ G₀.subgroupOf N :=
    goursat_perfect_tensor_lifting (G₀.subgroupOf N)
      ((leftTensorSubgroup (F := F) (B := B) X).subgroupOf N)
      π_A π_B hX_kerB hZ_cent hZ_comm hperf hproj hno_quot
  have hX_le_G0 : leftTensorSubgroup (F := F) (B := B) X ≤ G₀ := by
    intro g hgX
    have hgN : g ∈ N := hX_sub_N hgX
    exact hX_le_G0_in_N (show (⟨g, hgN⟩ : N) ∈ (leftTensorSubgroup (F := F) (B := B) X).subgroupOf N
      from hgX)
  -- Combine via the affine sandwich bridge.
  exact ⟨hGAGL, affine_sandwich_of_pointStabilizer_sandwich hTG hX_le_G0 hG0N⟩

/-- **Characteristic-2 (`E_4`) specialization of `affineTensor_certifies_sandwich`**:
wires `PreservesE4` directly through `affine_containment_of_E4` into the full sandwich. -/
theorem affineTensor_certifies_sandwich_of_E4
    {F A B : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [Module (ZMod 2) (A ⊗[F] B)] [DecidableEq (A ⊗[F] B)]
    (hdim : 2 ≤ Module.finrank F A) [Nontrivial B]
    {S_A : Set A} {W_B : Set B}
    (hSA_nz : (0 : A) ∉ S_A)
    (hSA_scale : ∀ (c : Fˣ) {a : A}, a ∈ S_A → (c : F) • a ∈ S_A)
    (hWB_ne : W_B.Nonempty) (hWB_nz : (0 : B) ∉ W_B)
    {X : Subgroup (A ≃ₗ[F] A)}
    (hX_norm : ∀ (σ : F ≃+* F) (gA : SemilinearAut σ A),
      (∀ a : A, gA a ∈ S_A ↔ a ∈ S_A) → ∀ x ∈ X, semilinearConj gA x ∈ X)
    {G : Subgroup (Equiv.Perm (A ⊗[F] B))}
    (hTG : TranslationSubgroup (A ⊗[F] B) ≤ G)
    (hE4 : ∀ g ∈ G, PreservesE4 g)
    (hG0_gamma : G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B) ≤
      GammaLPerm F (A ⊗[F] B))
    (hG0_col : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      PreservesColSlices (F := F) g)
    (hG0_row : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      PreservesRowSlices (F := F) g)
    (hG0_S0 : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      ∀ v, g v ∈ orbitalRankOneSet (F := F) S_A W_B ↔
        v ∈ orbitalRankOneSet (F := F) S_A W_B)
    {PA PB : Type*} [Group PA] [Group PB]
    (π_A : ↥(tensorNormalizer F A B X) →* PA)
    (π_B : ↥(tensorNormalizer F A B X) →* PB)
    (hX_sub_N : leftTensorSubgroup (F := F) (B := B) X ≤ tensorNormalizer F A B X)
    (hX_kerB : (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X) ≤
      π_B.ker)
    (hZ_cent : ∀ z ∈ π_A.ker ⊓ π_B.ker,
      ∀ x ∈ (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X),
        x * z = z * x)
    (hZ_comm : ∀ z₁ ∈ π_A.ker ⊓ π_B.ker, ∀ z₂ ∈ π_A.ker ⊓ π_B.ker, z₁ * z₂ = z₂ * z₁)
    [IsSimpleGroup
      (((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A)]
    (hperf :
      ⁅(leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X),
        (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)⁆ =
        (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X))
    (hproj :
      ((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A ≤
      ((G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B)).subgroupOf
        (tensorNormalizer F A B X)).map π_A)
    (hno_quot : ¬ ∃ (K : Subgroup PB)
      (f : K →*
        ((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A),
      Function.Surjective f) :
    G ≤ AGL 2 (A ⊗[F] B) ∧
      TranslationSubgroup (A ⊗[F] B) ⊔ leftTensorSubgroup (F := F) (B := B) X ≤ G ∧
      G ≤ TranslationSubgroup (A ⊗[F] B) ⊔ tensorNormalizer F A B X :=
  affineTensor_certifies_sandwich hdim hSA_nz hSA_scale hWB_ne hWB_nz hX_norm
    hTG (affine_containment_of_E4 hE4).1 hG0_gamma hG0_col hG0_row hG0_S0
    π_A π_B hX_sub_N hX_kerB hZ_cent hZ_comm hperf hproj hno_quot

/-- **Arbitrary-prime (`PreservesParallelograms`) specialization of
`affineTensor_certifies_sandwich`**: wires `PreservesParallelograms` directly through
`affine_containment_of_parallelograms` into the full sandwich. -/
theorem affineTensor_certifies_sandwich_of_parallelograms
    {p : ℕ} [Fact p.Prime] {F A B : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    [Module (ZMod p) (A ⊗[F] B)] [Fintype (A ⊗[F] B)]
    (hcard : 3 ≤ Fintype.card (A ⊗[F] B))
    (hdim : 2 ≤ Module.finrank F A) [Nontrivial B]
    {S_A : Set A} {W_B : Set B}
    (hSA_nz : (0 : A) ∉ S_A)
    (hSA_scale : ∀ (c : Fˣ) {a : A}, a ∈ S_A → (c : F) • a ∈ S_A)
    (hWB_ne : W_B.Nonempty) (hWB_nz : (0 : B) ∉ W_B)
    {X : Subgroup (A ≃ₗ[F] A)}
    (hX_norm : ∀ (σ : F ≃+* F) (gA : SemilinearAut σ A),
      (∀ a : A, gA a ∈ S_A ↔ a ∈ S_A) → ∀ x ∈ X, semilinearConj gA x ∈ X)
    {G : Subgroup (Equiv.Perm (A ⊗[F] B))}
    (hTG : TranslationSubgroup (A ⊗[F] B) ≤ G)
    (hpara : ∀ g ∈ G, PreservesParallelograms g)
    (hG0_gamma : G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B) ≤
      GammaLPerm F (A ⊗[F] B))
    (hG0_col : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      PreservesColSlices (F := F) g)
    (hG0_row : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      PreservesRowSlices (F := F) g)
    (hG0_S0 : ∀ g ∈ G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B),
      ∀ v, g v ∈ orbitalRankOneSet (F := F) S_A W_B ↔
        v ∈ orbitalRankOneSet (F := F) S_A W_B)
    {PA PB : Type*} [Group PA] [Group PB]
    (π_A : ↥(tensorNormalizer F A B X) →* PA)
    (π_B : ↥(tensorNormalizer F A B X) →* PB)
    (hX_sub_N : leftTensorSubgroup (F := F) (B := B) X ≤ tensorNormalizer F A B X)
    (hX_kerB : (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X) ≤
      π_B.ker)
    (hZ_cent : ∀ z ∈ π_A.ker ⊓ π_B.ker,
      ∀ x ∈ (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X),
        x * z = z * x)
    (hZ_comm : ∀ z₁ ∈ π_A.ker ⊓ π_B.ker, ∀ z₂ ∈ π_A.ker ⊓ π_B.ker, z₁ * z₂ = z₂ * z₁)
    [IsSimpleGroup
      (((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A)]
    (hperf :
      ⁅(leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X),
        (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)⁆ =
        (leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X))
    (hproj :
      ((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A ≤
      ((G ⊓ MulAction.stabilizer (Equiv.Perm (A ⊗[F] B)) (0 : A ⊗[F] B)).subgroupOf
        (tensorNormalizer F A B X)).map π_A)
    (hno_quot : ¬ ∃ (K : Subgroup PB)
      (f : K →*
        ((leftTensorSubgroup (F := F) (B := B) X).subgroupOf (tensorNormalizer F A B X)).map π_A),
      Function.Surjective f) :
    G ≤ AGL p (A ⊗[F] B) ∧
      TranslationSubgroup (A ⊗[F] B) ⊔ leftTensorSubgroup (F := F) (B := B) X ≤ G ∧
      G ≤ TranslationSubgroup (A ⊗[F] B) ⊔ tensorNormalizer F A B X :=
  affineTensor_certifies_sandwich hdim hSA_nz hSA_scale hWB_ne hWB_nz hX_norm
    hTG (affine_containment_of_parallelograms hcard hpara).1 hG0_gamma hG0_col hG0_row hG0_S0
    π_A π_B hX_sub_N hX_kerB hZ_cent hZ_comm hperf hproj hno_quot

/-- **Soundness of an affine-tensor certifying branch.** Any branch whose acceptance test
triggers `affineTensor_certifies_sandwich` and whose output recovers `G` from the sandwich
is a sound `Dispatch.BranchProcedure` for `G`. -/
theorem affineTensorBranch_sound
    {Input : Type*} {F A B : Type*}
    [Field F] [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
    {X : Subgroup (A ≃ₗ[F] A)} {G : Subgroup (Equiv.Perm (A ⊗[F] B))}
    (accepts : Input → Bool)
    (output : Input → Subgroup (Equiv.Perm (A ⊗[F] B)))
    (hrec : ∀ x : Input, accepts x = true →
      TranslationSubgroup (A ⊗[F] B) ⊔ leftTensorSubgroup (F := F) (B := B) X ≤ G ∧
        G ≤ TranslationSubgroup (A ⊗[F] B) ⊔ tensorNormalizer F A B X)
    (hcoset : ∀ x : Input, accepts x = true →
      TranslationSubgroup (A ⊗[F] B) ⊔ leftTensorSubgroup (F := F) (B := B) X ≤ G →
      G ≤ TranslationSubgroup (A ⊗[F] B) ⊔ tensorNormalizer F A B X →
      output x = G) :
    (CertifyingBranchSpec.mk accepts output
      (TranslationSubgroup (A ⊗[F] B) ⊔ leftTensorSubgroup (F := F) (B := B) X)
      (TranslationSubgroup (A ⊗[F] B) ⊔ tensorNormalizer F A B X)
      hrec hcoset).toBranchProcedure.Sound G :=
  CertifyingBranchSpec.sound _

/-- **Soundness of a flag/antiflag semilinear certifying branch.** Acceptance witnesses
orientation preservation, `H^+`-transitivity on `P` (via `R_P` irreducibility or
`H`-transitivity, never assuming `H ∩ PGL` transitivity), `2 * B < |H|`, and the explicit
`GGP23` semilinear classification hypothesis; outer coset separation then returns `H`. -/
theorem flagAntiflagBranch_sound
    {Input A X : Type*} [Group A] [MulAction A X] [Fintype X] [DecidableEq X]
    {P : Finset X} {H PΓL T : Subgroup A} {B : ℕ}
    (accepts : Input → Bool)
    (output : Input → Subgroup A)
    (hrec : ∀ x : Input, accepts x = true →
      (∀ g : H, Dispatch.smulFinset g P = P ∨ Dispatch.smulFinset g P = Pᶜ) ∧
      ((Dispatch.OrientationPlus (G := H) P).map H.subtype ≤ PΓL) ∧
      (∀ u ∈ P, ∀ v ∈ P, ∃ g ∈ Dispatch.OrientationPlus (G := H) P, g • u = v) ∧
      2 * B < Nat.card H)
    (hGGP : ∀ K : Subgroup A, K ≤ PΓL →
      (∀ u ∈ P, ∀ v ∈ P, ∃ k ∈ K, k • u = v) → B < Nat.card K → T ≤ K)
    (hcoset : ∀ x : Input, accepts x = true → T ≤ H → H ≤ ⊤ → output x = H) :
    (CertifyingBranchSpec.mk accepts output T ⊤
      (fun x hx => by
        obtain ⟨hP, hHplus_le, htrans, hcard⟩ := hrec x hx
        exact ⟨(flag_antiflag_semilinear_socle_cert hP hHplus_le htrans hcard hGGP).2, le_top⟩)
      hcoset).toBranchProcedure.Sound H :=
  CertifyingBranchSpec.sound _

/-- **Flag/antiflag semilinear branch soundness directly from `R_P`-irreducibility over `K^+`.**
Wires `orientationPlus_isPretransitive_of_partProduct_irreducible` directly into
`flag_antiflag_semilinear_socle_cert` and `CertifyingBranchSpec.sound`, without assuming
`H ∩ PGL_d(q)` is transitive. -/
theorem flagAntiflagBranch_sound_of_partProduct_irreducible
    {Input A X K L : Type*} [Group A] [MulAction A X] [Fintype X] [DecidableEq X]
    [Field K] [Field L] [Algebra K L]
    {P : Finset X} {H PΓL T : Subgroup A} [Fintype H] {B : ℕ}
    (ρ : H →* (L ≃ₐ[K] L)) {y : X → L} (hy : Dispatch.IsEquivariant ρ y)
    (accepts : Input → Bool)
    (output : Input → Subgroup A)
    (hrec : ∀ x : Input, accepts x = true →
      (∀ g : H, Dispatch.smulFinset g P = P ∨ Dispatch.smulFinset g P = Pᶜ) ∧
      ((Dispatch.OrientationPlus (G := H) P).map H.subtype ≤ PΓL) ∧
      (∃ rP : Polynomial
        (IntermediateField.fixedField ((Dispatch.OrientationPlus (G := H) P).map ρ)),
        rP.map (IntermediateField.fixedField
          ((Dispatch.OrientationPlus (G := H) P).map ρ)).val = Dispatch.partProduct P y ∧
        Irreducible rP) ∧
      2 * B < Nat.card H)
    (hGGP : ∀ K' : Subgroup A, K' ≤ PΓL →
      (∀ u ∈ P, ∀ v ∈ P, ∃ k ∈ K', k • u = v) → B < Nat.card K' → T ≤ K')
    (hcoset : ∀ x : Input, accepts x = true → T ≤ H → H ≤ ⊤ → output x = H) :
    (CertifyingBranchSpec.mk accepts output T ⊤
      (fun x hx => by
        obtain ⟨hP, hHplus_le, ⟨rP, hrP_map, hrP_irr⟩, hcard⟩ := hrec x hx
        have htrans := orientationPlus_isPretransitive_of_partProduct_irreducible
          ρ hy hrP_map hrP_irr
        exact ⟨(flag_antiflag_semilinear_socle_cert hP hHplus_le htrans hcard hGGP).2, le_top⟩)
      hcoset).toBranchProcedure.Sound H :=
  CertifyingBranchSpec.sound _

/-- **End-to-end certifying dispatch theorem (`RecognitionTests_i → S_i ≤ G ≤ A_i → DispatchReturnsG`).**
Given any list of `CertifyingBranchSpec`s whose recognition tests cover the input `x`,
`Dispatch.firstAccept` returns `some G` unconditionally and independently of branch order. -/
theorem certifying_firstAccept_dispatch {Input A : Type*} [Group A] {G : Subgroup A}
    (specs : List (CertifyingBranchSpec Input A G))
    {x : Input} (hcover : ∃ s ∈ specs, s.accepts x = true) :
    Dispatch.firstAccept (specs.map CertifyingBranchSpec.toBranchProcedure) x = some G := by
  refine Dispatch.firstAccept_dispatch ?_ ?_
  · intro b hb
    rcases List.mem_map.mp hb with ⟨s, -, rfl⟩
    exact s.sound
  · obtain ⟨s, hs, hacc⟩ := hcover
    exact ⟨s.toBranchProcedure, List.mem_map.mpr ⟨s, hs, rfl⟩, hacc⟩

end EndToEndDispatch

end GaloisGroups.E2E.Primitive.PaperCore.DeepProofs

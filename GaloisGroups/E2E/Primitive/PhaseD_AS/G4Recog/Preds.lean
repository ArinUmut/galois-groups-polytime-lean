import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.ClassicalCertPart4
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.DispatchAlpha0

/-!
# Family `G4` Predicates and Classical Subspace Actions
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Preds`)

Defines:
1. `G4Kind` (`.sp | .su | .orth`) and `G4ActionKind` (`.sing | .ts | .nondeg`).
2. Projective subspace actions (`SubspaceK`, `subspaceActHom`, `restrictPermSub`) for `PΓSp`,
   `PΓU`, and `PΓO` on singular/isotropic points `S`, totally singular `k`-subspaces `TS_k`, and
   non-degenerate `k`-subspaces `N_k`.
3. Top-level family predicates `IsG4Instance`, `IsF2P_G4`, `IsF2P_G4_QRHFree`, and
   `IsF2P_G4_ComplexPoly` (matching `PhaseD_AS/G4Outer` and `PhaseB_PA_Classical`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

/-! ## 1. `G4Kind` and `G4ActionKind` -/

/-- Classical polar family type in `G4`. -/
inductive G4Kind : Type
  | sp
  | su
  | orth
  deriving DecidableEq, Repr

/-- Action type on projective polar geometry in `G4`. -/
inductive G4ActionKind : Type
  | sing
  | ts
  | nondeg
  deriving DecidableEq, Repr

/-- Polynomial Landau order cutoff for `G4` recognition (`(6 * n) ^ 16`). -/
def g4Cutoff (n : ℕ) : ℕ := (6 * n) ^ 16

#assert_computable g4Cutoff

/-! ## 2. Projective Subspace Actions (`PGammaL` on `k`-subspaces and invariant subsets) -/

noncomputable section G4SubspaceActions

/-- `k`-dimensional `K`-subspaces of `V`. -/
abbrev SubspaceK (K V : Type*) [Field K] [AddCommGroup V] [Module K V] (k : ℕ) : Type _ :=
  {W : Submodule K V // Module.finrank K W = k}

/-- Image of a `K`-subspace under a semilinear bijection `g ∈ ΓL(K, V)`. -/
def gammaMapSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : GammaL K V) (W : Submodule K V) : Submodule K V where
  carrier := (g : Perm V) '' (W : Set V)
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, W.add_mem hu hv, GammaL_map_add g u v⟩
  zero_mem' := ⟨0, W.zero_mem, GammaL_map_zero K V g.2⟩
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨(gammaSigma K V g).symm c • u, W.smul_mem _ hu, ?_⟩
    rw [gammaSigma_spec, RingEquiv.apply_symm_apply]

theorem mem_gammaMapSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (g : GammaL K V) (W : Submodule K V) (v : V) :
    v ∈ gammaMapSubspace g W ↔ (g : Perm V)⁻¹ v ∈ W := by
  change v ∈ (g : Perm V) '' (W : Set V) ↔ (g : Perm V)⁻¹ v ∈ W
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro hv; exact ⟨(g : Perm V)⁻¹ v, hv, (g : Perm V).apply_symm_apply v⟩

theorem gammaMapSubspace_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (W : Submodule K V) : gammaMapSubspace (1 : GammaL K V) W = W := by
  ext v; simp [mem_gammaMapSubspace]

theorem gammaMapSubspace_mul {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Nontrivial V]
    (g₁ g₂ : GammaL K V) (W : Submodule K V) :
    gammaMapSubspace (g₁ * g₂) W = gammaMapSubspace g₁ (gammaMapSubspace g₂ W) := by
  ext v
  simp only [mem_gammaMapSubspace, Subgroup.coe_mul, mul_inv_rev, Perm.mul_apply]

theorem finrank_gammaMapSubspace {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (g : GammaL K V) (W : Submodule K V) :
    Module.finrank K (gammaMapSubspace g W) = Module.finrank K W := by
  classical
  let σ : K ≃+* K := gammaSigma K V g
  let b : Module.Basis (Fin (Module.finrank K W)) K W := Module.finBasis K W
  let f : Fin (Module.finrank K W) → gammaMapSubspace g W := fun i =>
    ⟨(g : Perm V) (b i).1, ⟨(b i).1, (b i).2, rfl⟩⟩
  have hsum_map : ∀ (s : Finset (Fin (Module.finrank K W))) (c : Fin (Module.finrank K W) → K),
      (g : Perm V) (∑ i ∈ s, σ.symm (c i) • (b i).1) =
        ∑ i ∈ s, c i • (g : Perm V) (b i).1 := fun s c => by
    induction s using Finset.induction_on with
    | empty => simp [GammaL_map_zero K V g.2]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, GammaL_map_add g, gammaSigma_spec,
        RingEquiv.apply_symm_apply, ih]
  have hli : LinearIndependent K f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hv : ∑ j, c j • (g : Perm V) (b j).1 = 0 := by
      have := congrArg Subtype.val hc
      simpa [f] using this
    rw [← hsum_map Finset.univ c] at hv
    have hv0 : ∑ j, σ.symm (c j) • (b j).1 = 0 :=
      (g : Perm V).injective (hv.trans (GammaL_map_zero K V g.2).symm)
    have hbw : ∑ j, σ.symm (c j) • b j = 0 := Subtype.ext (by simpa using hv0)
    have hci : σ.symm (c i) = 0 := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hbw i
    exact σ.symm.injective (hci.trans (map_zero σ.symm).symm)
  have hsp : ⊤ ≤ Submodule.span K (Set.range f) := by
    rintro ⟨y, ⟨u, hu, rfl⟩⟩ _
    let uW : W := ⟨u, hu⟩
    have hu_eq : ∑ i, (b.repr uW i) • (b i).1 = u := by
      have h1 := congrArg W.subtype (b.sum_repr uW)
      rw [map_sum] at h1
      simpa [map_smul] using h1
    have hy_eq : (⟨(g : Perm V) u, ⟨u, hu, rfl⟩⟩ : gammaMapSubspace g W) =
        ∑ i, σ (b.repr uW i) • f i := by
      apply Subtype.ext
      have h1 := hsum_map Finset.univ (fun i => σ (b.repr uW i))
      simp only [RingEquiv.symm_apply_apply] at h1
      rw [hu_eq] at h1
      simpa [f] using h1
    rw [hy_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin (Module.finrank K W)) K (gammaMapSubspace g W) :=
    Module.Basis.mk hli hsp
  rw [Module.finrank_eq_card_basis b', Fintype.card_fin]

/-- Two lifts `g₁, g₂ ∈ ΓL(K, V)` of the same projective permutation induce the same map on
`K`-subspaces (when `2 ≤ dim V`). -/
theorem gammaMapSubspace_eq_of_projHom_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (h2 : 2 ≤ Module.finrank K V)
    {g₁ g₂ : GammaL K V} (heq : projHom K V g₁ = projHom K V g₂) (W : Submodule K V) :
    gammaMapSubspace g₁ W = gammaMapSubspace g₂ W := by
  have hker : g₂⁻¹ * g₁ ∈ (projHom K V).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
  rw [gammaL_ker_projHom_eq_scalars h2] at hker
  obtain ⟨c, hc⟩ := hker
  have hg1 : g₁ = g₂ * scalarHom K V c := by rw [hc]; group
  rw [hg1, gammaMapSubspace_mul]
  congr 1
  ext v
  rw [mem_gammaMapSubspace]
  have hsc_apply : ∀ x : V, ((scalarHom K V c : GammaL K V) : Perm V) x = (c : K) • x :=
    fun _ => rfl
  have hinv : ((scalarHom K V c : GammaL K V) : Perm V)⁻¹ v = (c : K)⁻¹ • v := by
    apply ((scalarHom K V c : GammaL K V) : Perm V).injective
    rw [perm_apply_inv_self, hsc_apply, smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul]
  rw [hinv]
  exact ⟨fun h => by
    have := W.smul_mem (c : K) h
    rwa [smul_smul, mul_inv_cancel₀ c.ne_zero, one_smul] at this,
    fun h => W.smul_mem (c : K)⁻¹ h⟩

/-- Induced action of `PΓL(K, V)` on `k`-dimensional subspaces of `V` (`2 ≤ dim V`). -/
def subspaceActHom (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (h2 : 2 ≤ Module.finrank K V) (k : ℕ) :
    PGammaL K V →* Perm (SubspaceK K V k) :=
  let liftOf : PGammaL K V → GammaL K V := fun π =>
    Classical.choose ((@PGammaL_eq_range K V _ _ _ _ ▸ π.2 : π.1 ∈ (projHom K V).range))
  have hlift : ∀ π : PGammaL K V, projHom K V (liftOf π) = π.1 := fun π =>
    Classical.choose_spec ((@PGammaL_eq_range K V _ _ _ _ ▸ π.2 : π.1 ∈ (projHom K V).range))
  { toFun := fun π =>
      { toFun := fun W => ⟨gammaMapSubspace (liftOf π) W.1,
          (finrank_gammaMapSubspace _ _).trans W.2⟩
        invFun := fun W => ⟨gammaMapSubspace (liftOf π⁻¹) W.1,
          (finrank_gammaMapSubspace _ _).trans W.2⟩
        left_inv := fun W => Subtype.ext <| by
          dsimp only
          rw [← gammaMapSubspace_mul]
          have h1 : projHom K V (liftOf π⁻¹ * liftOf π) = projHom K V 1 := by
            rw [map_mul, hlift, hlift, map_one]; simp
          rw [gammaMapSubspace_eq_of_projHom_eq h2 h1, gammaMapSubspace_one]
        right_inv := fun W => Subtype.ext <| by
          dsimp only
          rw [← gammaMapSubspace_mul]
          have h1 : projHom K V (liftOf π * liftOf π⁻¹) = projHom K V 1 := by
            rw [map_mul, hlift, hlift, map_one]; simp
          rw [gammaMapSubspace_eq_of_projHom_eq h2 h1, gammaMapSubspace_one] }
    map_one' := by
      ext W : 1
      apply Subtype.ext
      change gammaMapSubspace (liftOf 1) W.1 = W.1
      have h1 : projHom K V (liftOf 1) = projHom K V 1 := by rw [hlift, map_one]; rfl
      rw [gammaMapSubspace_eq_of_projHom_eq h2 h1, gammaMapSubspace_one]
    map_mul' := fun π₁ π₂ => by
      ext W : 1
      apply Subtype.ext
      change gammaMapSubspace (liftOf (π₁ * π₂)) W.1 =
        gammaMapSubspace (liftOf π₁) (gammaMapSubspace (liftOf π₂) W.1)
      rw [← gammaMapSubspace_mul]
      have h1 : projHom K V (liftOf (π₁ * π₂)) = projHom K V (liftOf π₁ * liftOf π₂) := by
        rw [map_mul, hlift, hlift, hlift]; rfl
      exact gammaMapSubspace_eq_of_projHom_eq h2 h1 W.1 }

theorem subspaceActHom_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (h2 : 2 ≤ Module.finrank K V) (k : ℕ)
    (g : GammaL K V) (W : SubspaceK K V k) :
    (subspaceActHom K V h2 k ⟨projHom K V g, @PGammaL_eq_range K V _ _ _ _ ▸ ⟨g, rfl⟩⟩ W).1 =
      gammaMapSubspace g W.1 := by
  dsimp only [subspaceActHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk]
  have hspec := Classical.choose_spec
    ((@PGammaL_eq_range K V _ _ _ _ ▸ (@PGammaL_eq_range K V _ _ _ _ ▸ ⟨g, rfl⟩ : (projHom K V g) ∈ PGammaL K V)))
  exact gammaMapSubspace_eq_of_projHom_eq h2 hspec W.1

/-- Restriction of a permutation group action on `α` to an invariant subtype `{x : α // x ∈ S}`. -/
def restrictPermSub {α : Type*} {H : Subgroup (Perm α)} (S : Set α)
    (hS : ∀ π ∈ H, ∀ x, x ∈ S ↔ π x ∈ S) : H →* Perm {x : α // x ∈ S} where
  toFun π :=
    { toFun := fun x => ⟨π.1 x.1, (hS π.1 π.2 x.1).1 x.2⟩
      invFun := fun x => ⟨π.1⁻¹ x.1, by
        have := (hS π.1 π.2 (π.1⁻¹ x.1)).2
        rw [perm_apply_inv_self] at this
        exact this x.2⟩
      left_inv := fun x => Subtype.ext (π.1.symm_apply_apply x.1)
      right_inv := fun x => Subtype.ext (π.1.apply_symm_apply x.1) }
  map_one' := Equiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Equiv.ext fun _ => Subtype.ext rfl

@[simp] theorem restrictPermSub_apply {α : Type*} {H : Subgroup (Perm α)} {S : Set α}
    (hS : ∀ π ∈ H, ∀ x, x ∈ S ↔ π x ∈ S) (π : H) (x : {x : α // x ∈ S}) :
    (restrictPermSub S hS π x).1 = π.1 x.1 := rfl

/-- Ambient inclusions `PΓSp, PΓU, PΓO ≤ PΓL`. -/
theorem PGammaSp_le_PGammaL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) : PGammaSp K V B ≤ PGammaL K V := by
  rintro π ⟨g, hg, h⟩; exact ⟨g, GammaSp_le_GammaL B hg, h⟩

theorem PGammaU_le_PGammaL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) : PGammaU K V B ≤ PGammaL K V := by
  rintro π ⟨g, hg, h⟩; exact ⟨g, hg.1, h⟩

theorem PGammaO_le_PGammaL {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) : PGammaO K V Q ≤ PGammaL K V := by
  rintro π ⟨g, hg, h⟩; exact ⟨g, hg.1, h⟩

/-- Singular / isotropic projective point sets. -/
def SingPtsU {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (B : V → V → K) :
    Set (ℙ K V) := {P | B P.rep P.rep = 0}

def SingPtsO {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (Q : QuadraticForm K V) :
    Set (ℙ K V) := {P | Q P.rep = 0}

/-- Totally singular / totally isotropic `k`-subspaces. -/
def TSAlt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ) : Set (SubspaceK K V k) :=
  {W | ∀ u ∈ W.1, ∀ v ∈ W.1, B u v = 0}

def TSHerm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) (k : ℕ) : Set (SubspaceK K V k) :=
  {W | ∀ u ∈ W.1, ∀ v ∈ W.1, B u v = 0}

def TSQuad {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (k : ℕ) : Set (SubspaceK K V k) :=
  {W | ∀ u ∈ W.1, Q u = 0}

/-- Non-degenerate `k`-subspaces (uniformly valid in both odd and even characteristic: for `Q`,
`rad(Q|_W) = {u ∈ W : Q u = 0 ∧ ∀ v ∈ W, polarBilin Q u v = 0} = 0`). -/
def NondegAlt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (k : ℕ) : Set (SubspaceK K V k) :=
  {W | ∀ u ∈ W.1, (∀ v ∈ W.1, B u v = 0) → u = 0}

def NondegHerm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : V → V → K) (k : ℕ) : Set (SubspaceK K V k) :=
  {W | ∀ u ∈ W.1, (∀ v ∈ W.1, B u v = 0) → u = 0}

def NondegQuad {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (k : ℕ) : Set (SubspaceK K V k) :=
  {W | ∀ u ∈ W.1, (∀ v ∈ W.1, QuadraticMap.polarBilin Q u v = 0) → Q u = 0 → u = 0}

/-! ## 3. Top-Level `G4` Family Predicates (`IsF2P_G4`, `IsF2P_G4_QRHFree`, `IsF2P_G4_ComplexPoly`) -/

/-- A subgroup `H ≤ PΓL(K, V)` acts faithfully on a `G4` polar subspace set `Ω_sub` as a
permutation group permutation-isomorphic to `G ≤ Perm (Fin n)`. -/
def MatchesSubspaceAction {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Nontrivial V] (h2 : 2 ≤ Module.finrank K V)
    (H : Subgroup (Perm (ℙ K V))) (hH_PG : H ≤ PGammaL K V)
    (k : ℕ) (Ω_sub : Set (SubspaceK K V k)) {n : ℕ} (G : Subgroup (Perm (Fin n))) : Prop :=
  let Hsub : Subgroup (Perm (SubspaceK K V k)) :=
    (H.subgroupOf (PGammaL K V)).map (subspaceActHom K V h2 k)
  ∃ (hinv : ∀ σ ∈ Hsub, ∀ W, W ∈ Ω_sub ↔ σ W ∈ Ω_sub)
    (e : Fin n ≃ {W : SubspaceK K V k // W ∈ Ω_sub}),
    G.map (Equiv.permCongrHom e).toMonoidHom =
      (restrictPermSub (H := Hsub) Ω_sub hinv).range ∧
    Function.Injective (fun π : H =>
      restrictPermSub (H := Hsub) Ω_sub hinv
        ⟨subspaceActHom K V h2 k ⟨π.1, hH_PG π.2⟩,
          Subgroup.mem_map_of_mem _ (Subgroup.mem_subgroupOf.2 π.2)⟩)

/-- Exact `G4` polar-space / classical subspace-action predicate for a specific
`(kind, act, p, e, d, k)` with `G ≤ Perm (Fin n)` primitive. -/
def IsG4Instance (kind : G4Kind) (act : G4ActionKind) (p e d k n : ℕ) [Fact p.Prime]
    (G : Subgroup (Perm (Fin n))) : Prop :=
  IsPreprimitive G (Fin n) ∧ 1 ≤ e ∧ ∃ hd4 : 4 ≤ d,
    let K := GaloisField p e
    let V := Fin d → K
    haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
    have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
    match kind with
    | .sp =>
      Even d ∧ ∃ B : LinearMap.BilinForm K V, B.IsAlt ∧ B.Nondegenerate ∧
        ∃ H : Subgroup (Perm (ℙ K V)), PSp K V B ≤ H ∧ ∃ hH_le : H ≤ PGammaSp K V B,
          match act with
          | .sing => k = 1 ∧ ∃ ι : Fin n ≃ ℙ K V, G.map (Equiv.permCongrHom ι).toMonoidHom = H
          | .ts => 2 ≤ k ∧ 2 * k ≤ d ∧
              MatchesSubspaceAction h2 H (hH_le.trans (PGammaSp_le_PGammaL B)) k (TSAlt B k) G
          | .nondeg => Even k ∧ 2 ≤ k ∧ 2 * k < d ∧
              ∃ Ω_sub : Set (SubspaceK K V k), Ω_sub ⊆ NondegAlt B k ∧
                MatchesSubspaceAction h2 H (hH_le.trans (PGammaSp_le_PGammaL B)) k Ω_sub G
    | .su =>
      ∃ f : ℕ, e = 2 * f ∧ 1 ≤ f ∧
        ∃ (σ : K ≃+* K) (B : V → V → K),
          σ.symm = σ ∧ σ ≠ RingEquiv.refl K ∧ IsHermitianForm σ B ∧
          ∃ H : Subgroup (Perm (ℙ K V)), PSU K V B ≤ H ∧ ∃ hH_le : H ≤ PGammaU K V B,
            match act with
            | .sing => k = 1 ∧
                ∃ (hinv : ∀ π ∈ H, ∀ P, P ∈ SingPtsU B ↔ π P ∈ SingPtsU B)
                  (ι : Fin n ≃ {P : ℙ K V // P ∈ SingPtsU B}),
                  G.map (Equiv.permCongrHom ι).toMonoidHom = (restrictPermSub (SingPtsU B) hinv).range ∧
                  Function.Injective (restrictPermSub (H := H) (SingPtsU B) hinv)
            | .ts => 2 ≤ k ∧ 2 * k ≤ d ∧
                MatchesSubspaceAction h2 H (hH_le.trans (PGammaU_le_PGammaL B)) k (TSHerm B k) G
            | .nondeg => 1 ≤ k ∧ 2 * k < d ∧
                ∃ Ω_sub : Set (SubspaceK K V k), Ω_sub ⊆ NondegHerm B k ∧
                  MatchesSubspaceAction h2 H (hH_le.trans (PGammaU_le_PGammaL B)) k Ω_sub G
    | .orth =>
      5 ≤ d ∧ ∃ Q : QuadraticForm K V, (QuadraticMap.polarBilin Q).Nondegenerate ∧
        ∃ H : Subgroup (Perm (ℙ K V)), POmega K V Q ≤ H ∧ ∃ hH_le : H ≤ PGammaO K V Q,
          match act with
          | .sing => k = 1 ∧
              ∃ (hinv : ∀ π ∈ H, ∀ P, P ∈ SingPtsO Q ↔ π P ∈ SingPtsO Q)
                (ι : Fin n ≃ {P : ℙ K V // P ∈ SingPtsO Q}),
                G.map (Equiv.permCongrHom ι).toMonoidHom = (restrictPermSub (SingPtsO Q) hinv).range ∧
                Function.Injective (restrictPermSub (H := H) (SingPtsO Q) hinv)
          | .ts => 2 ≤ k ∧ 2 * k ≤ d ∧
              ∃ Ω_sub : Set (SubspaceK K V k), Ω_sub ⊆ TSQuad Q k ∧
                MatchesSubspaceAction h2 H (hH_le.trans (PGammaO_le_PGammaL Q)) k Ω_sub G
          | .nondeg => 1 ≤ k ∧ 2 * k < d ∧
              ∃ Ω_sub : Set (SubspaceK K V k), Ω_sub ⊆ NondegQuad Q k ∧
                MatchesSubspaceAction h2 H (hH_le.trans (PGammaO_le_PGammaL Q)) k Ω_sub G

/-- **Full Family `G4` (`F2.P`) predicate**: primitive almost-simple classical polar group
(`PSp`, `PSU`, or `PΩ`) acting on `S`, `TS_k`, or an orbit of `N_k`. -/
def IsF2P_G4 (n : ℕ) (G : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (kind : G4Kind) (act : G4ActionKind) (p : ℕ) (_ : Fact p.Prime) (e d k : ℕ),
    IsG4Instance kind act p e d k n G

/-- **QRH-free Family `G4` predicate**: all `PSp` (odd and even `q`), all `PΩ` (odd and even `q`),
and `PSU` when either `|G| ≤ g4Cutoff n` or `|S|^{m*(gcd(d, q₀ + 1))} ≤ (2 * n) ^ 2`. -/
def IsF2P_G4_QRHFree (n : ℕ) (G : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (kind : G4Kind) (act : G4ActionKind) (p : ℕ) (_ : Fact p.Prime) (e d k : ℕ),
    IsG4Instance kind act p e d k n G ∧
    (Nat.card G ≤ g4Cutoff n ∨ kind ≠ .su ∨
      let q0 := p ^ (e / 2)
      let mStar := ComplexA4Bridge.MaxPrimePowDiv (Nat.gcd d (q0 + 1))
      (q0 ^ (2 * d - 2)) ^ mStar ≤ (2 * n) ^ 2)

/-- **Complex-label polynomial-time Family `G4` predicate**: `IsF2P_G4_QRHFree` together with
normal `PSU_d(q₀)` instances (`H ⊴ PΓU_d(q₀)`). -/
def IsF2P_G4_ComplexPoly (n : ℕ) (G : Subgroup (Perm (Fin n))) : Prop :=
  IsF2P_G4_QRHFree n G ∨
  ∃ (act : G4ActionKind) (p : ℕ) (_ : Fact p.Prime) (f d k : ℕ),
    1 ≤ f ∧ IsPreprimitive G (Fin n) ∧ ∃ hd4 : 4 ≤ d,
      let K := GaloisField p (2 * f)
      let V := Fin d → K
      haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
      have h2 : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; omega
      ∃ (σ : K ≃+* K) (B : V → V → K),
        σ.symm = σ ∧ σ ≠ RingEquiv.refl K ∧ IsHermitianForm σ B ∧
        ∃ H : Subgroup (Perm (ℙ K V)),
          PSU K V B ≤ H ∧ ∃ hH_le : H ≤ PGammaU K V B,
          (H.subgroupOf (PGammaU K V B)).Normal ∧
          match act with
          | .sing => k = 1 ∧
              ∃ (hinv : ∀ π ∈ H, ∀ P, P ∈ SingPtsU B ↔ π P ∈ SingPtsU B)
                (ι : Fin n ≃ {P : ℙ K V // P ∈ SingPtsU B}),
                G.map (Equiv.permCongrHom ι).toMonoidHom = (restrictPermSub (SingPtsU B) hinv).range ∧
                Function.Injective (restrictPermSub (H := H) (SingPtsU B) hinv)
          | .ts => 2 ≤ k ∧ 2 * k ≤ d ∧
              MatchesSubspaceAction h2 H (hH_le.trans (PGammaU_le_PGammaL B)) k (TSHerm B k) G
          | .nondeg => 1 ≤ k ∧ 2 * k < d ∧
              ∃ Ω_sub : Set (SubspaceK K V k), Ω_sub ⊆ NondegHerm B k ∧
                MatchesSubspaceAction h2 H (hH_le.trans (PGammaU_le_PGammaL B)) k Ω_sub G

theorem isF2P_G4_of_qrhFree {n : ℕ} {G : Subgroup (Perm (Fin n))}
    (h : IsF2P_G4_QRHFree n G) : IsF2P_G4 n G := by
  rcases h with ⟨kind, act, p, hp, e, d, k, hinst, -⟩
  exact ⟨kind, act, p, hp, e, d, k, hinst⟩

theorem isF2P_G4_of_complexPoly {n : ℕ} {G : Subgroup (Perm (Fin n))}
    (h : IsF2P_G4_ComplexPoly n G) : IsF2P_G4 n G := by
  rcases h with hq | ⟨act, p, hp, f, d, k, hf, hprim, hd4, σ, B, hσ, hne, hB, H, hPSU, hPGU, -, hact⟩
  · exact isF2P_G4_of_qrhFree hq
  · refine ⟨.su, act, p, hp, 2 * f, d, k, hprim, by omega, hd4, f, rfl, hf,
      σ, B, hσ, hne, hB, H, hPSU, hPGU, ?_⟩
    cases act <;> exact hact

end G4SubspaceActions

end GaloisGroups.E2E.Primitive

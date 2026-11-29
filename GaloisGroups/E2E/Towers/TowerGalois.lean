import GaloisGroups.E2E.Towers.Wreath
import GaloisGroups.MultiQuadratic

/-!
# The Galois group of a quadratic tower lies in `W_r` (setting of Section 6)

* `isTreeAut_of_prefix`: a permutation `g` of the leaves such that `g` and `g⁻¹` map leaves with the
  same coordinates below level `i` to leaves with the same coordinates below level `i`, for every
  `i ≤ r`, is a tree automorphism; hence it lies in `W_r` (`mem_wreathW_of_prefix`).
* `perm_mem_wreathW_of_levels`: let a group act on a set `Ω` with a bijection `λ : Ω ≃ 𝔽₂^r`, and
  let `ρ i : Ω → Ω_i` be maps such that `λ ω` and `λ ω'` agree below level `i` iff
  `ρ i ω = ρ i ω'`, and the action preserves the fibres of every `ρ i`. Then every element acts on
  the leaves through an element of `W_r`.
* `galois_mem_wreathW`: the case of a tower `K_0 ⊆ ⋯ ⊆ K_r ⊆ L`, `L/F` normal: `Gal(L/F)` acts on the
  embeddings `K_r →ₐ[F] L` by composition, `ρ i` is the restriction to `K_i`, and the action
  commutes with restriction. For a labelling of the embeddings by leaves in which the coordinates
  below level `i` record the restriction to `K_i`, every element of `Gal(L/F)` acts through `W_r`.
-/

namespace GaloisGroups

variable {r : ℕ}

/-- Two leaves agree below level `i` (`i ≤ r` a natural number). -/
def AgreeBelow (i : ℕ) (x x' : Fin r → ZMod 2) : Prop := ∀ l : Fin r, (l : ℕ) < i → x l = x' l

/-- `g` preserves agreement below every level `i ≤ r`. -/
def PreservesPrefixes (g : Equiv.Perm (Fin r → ZMod 2)) : Prop :=
  ∀ i : ℕ, i ≤ r → ∀ x x', AgreeBelow i x x' → AgreeBelow i (g x) (g x')

theorem zmod2_add_eq_add_of_ne {a b c d : ZMod 2} (hab : a ≠ b) (hcd : c ≠ d) : c - a = d - b := by
  revert a b c d; decide

/-- **Prefix-preserving permutations are tree automorphisms.** -/
theorem isTreeAut_of_prefix {g : Equiv.Perm (Fin r → ZMod 2)} (hg : PreservesPrefixes g)
    (hg' : PreservesPrefixes g⁻¹) : IsTreeAut g := by
  intro i
  refine ⟨fun y => coordData g i y, fun x => ?_⟩
  -- `x` and the canonical leaf `x' = extBelow i (below i x)` agree below `i`
  set x' := extBelow i (below i x) with hx'
  have hagree : AgreeBelow (i : ℕ) x x' := by
    intro l hl
    have hli : l < i := Fin.lt_def.mpr hl
    simp [hx', extBelow, hli, below]
  have hcd : coordData g i (below i x) = g x' i - x' i := rfl
  show g x i = x i + coordData g i (below i x)
  rw [hcd]
  by_cases hxi : x i = x' i
  · -- same child: agreement below `i + 1`
    have h1 : AgreeBelow ((i : ℕ) + 1) x x' := by
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
      · exact hagree l h
      · have : l = i := Fin.ext h
        rw [this]; exact hxi
    have := hg _ (by omega) x x' h1 i (Nat.lt_succ_self _)
    rw [this, hxi]
    ring
  · -- different children of the same node map to different children
    have hgi : g x i ≠ g x' i := by
      intro heq
      have h2 : AgreeBelow ((i : ℕ) + 1) (g x) (g x') := by
        intro l hl
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
        · exact hg _ (by omega) x x' hagree l h
        · have : l = i := Fin.ext h
          rw [this]; exact heq
      have h3 := hg' _ (by omega) (g x) (g x') h2 i (Nat.lt_succ_self _)
      rw [show g⁻¹ (g x) = x from Equiv.symm_apply_apply g x,
        show g⁻¹ (g x') = x' from Equiv.symm_apply_apply g x'] at h3
      exact hxi h3
    have := zmod2_add_eq_add_of_ne hxi hgi
    linear_combination this

theorem mem_wreathW_of_prefix {g : Equiv.Perm (Fin r → ZMod 2)} (hg : PreservesPrefixes g)
    (hg' : PreservesPrefixes g⁻¹) : g ∈ wreathW r :=
  mem_wreathW_of_isTreeAut (isTreeAut_of_prefix hg hg')

/-- **The action on a set labelled by leaves, compatible with the levels, lies in `W_r`.** -/
theorem perm_mem_wreathW_of_levels {G Ω : Type*} [Group G] [MulAction G Ω]
    (lab : Ω ≃ (Fin r → ZMod 2)) {Ωl : Fin (r + 1) → Type*} (ρ : ∀ i, Ω → Ωl i)
    (hlab : ∀ (i : Fin (r + 1)) ω ω', AgreeBelow i (lab ω) (lab ω') ↔ ρ i ω = ρ i ω')
    (hρ : ∀ (g : G) i ω ω', ρ i ω = ρ i ω' → ρ i (g • ω) = ρ i (g • ω')) (g : G) :
    (lab.symm.trans ((MulAction.toPerm g : Equiv.Perm Ω).trans lab) : Equiv.Perm (Fin r → ZMod 2)) ∈
      wreathW r := by
  have hpres : ∀ g : G, PreservesPrefixes
      (lab.symm.trans ((MulAction.toPerm g : Equiv.Perm Ω).trans lab)) := by
    intro g i hi x x' hxx
    simp only [Equiv.trans_apply, MulAction.toPerm_apply]
    have hl := hlab ⟨i, by omega⟩
    simp only at hl
    rw [hl]
    apply hρ
    rw [← hl, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hxx
  apply mem_wreathW_of_prefix (hpres g)
  have : (lab.symm.trans ((MulAction.toPerm g : Equiv.Perm Ω).trans lab))⁻¹ =
      lab.symm.trans ((MulAction.toPerm g⁻¹ : Equiv.Perm Ω).trans lab) := by
    ext x
    simp only [Equiv.Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.trans_apply,
      MulAction.toPerm_apply]
    rfl
  rw [this]
  exact hpres g⁻¹
section Galois

variable {F L : Type*} [Field F] [Field L] [Algebra F L]

/-- `Gal(L/F)` acts on the embeddings `K →ₐ[F] L` by composition. -/
instance embeddingAction (K : IntermediateField F L) : MulAction (L ≃ₐ[F] L) (K →ₐ[F] L) where
  smul g τ := (g : L →ₐ[F] L).comp τ
  one_smul τ := by ext; rfl
  mul_smul g h τ := by ext; rfl

theorem embeddingAction_smul_apply (K : IntermediateField F L) (g : L ≃ₐ[F] L) (τ : K →ₐ[F] L)
    (x : K) : (g • τ) x = g (τ x) := rfl

/-- **The Galois group of a quadratic tower lies in `W_r`** (plan item G.1, `tower_gal_le_W`). Let
`K i ≤ K r` (`i ≤ r`) be the fields of the tower inside `L`, and let `lab` label the embeddings of
`K r` by the leaves so that two embeddings agree below level `i` exactly when they have the same
restriction to `K i`. Then every `g ∈ Gal(L/F)` acts on the leaves through an element of `W_r`. -/
theorem tower_gal_le_W (K : Fin (r + 1) → IntermediateField F L)
    (hK : ∀ i, K i ≤ K (Fin.last r)) (lab : (K (Fin.last r) →ₐ[F] L) ≃ (Fin r → ZMod 2))
    (hlab : ∀ (i : Fin (r + 1)) (τ τ' : K (Fin.last r) →ₐ[F] L), AgreeBelow i (lab τ) (lab τ') ↔
      τ.comp (IntermediateField.inclusion (hK i)) = τ'.comp (IntermediateField.inclusion (hK i)))
    (g : L ≃ₐ[F] L) :
    (lab.symm.trans ((MulAction.toPerm g : Equiv.Perm (K (Fin.last r) →ₐ[F] L)).trans lab) :
      Equiv.Perm (Fin r → ZMod 2)) ∈ wreathW r := by
  refine perm_mem_wreathW_of_levels lab (fun i τ => τ.comp (IntermediateField.inclusion (hK i)))
    hlab (fun g i τ τ' h => ?_) g
  ext x
  have := DFunLike.congr_fun h x
  simp only [AlgHom.comp_apply] at this ⊢
  show g (τ _) = g (τ' _)
  rw [this]
end Galois

/-- **The order formula of a level** (plan item G.2, `tower_order`): if `L_j = L_{j-1}(s_x : x)` with
`s_x ^ 2 = δ_x` for the conjugates `δ_x ∈ L_{j-1}` of `δ_{j-1}` indexed by the `2 ^ m` leaves
(`m = j - 1`), then `[L_j : F] = [L_{j-1} : F] · 2 ^ (2 ^ m - dim R_j)`; for Galois `L_j` this is
`|G_j| = |G_{j-1}| 2 ^ (2 ^ {j-1} - dim R_j)`. -/
theorem tower_order {F K E : Type*} [Field F] [Field K] [Field E] [Algebra F K] [Algebra K E]
    [Algebra F E] [IsScalarTower F K E] {m : ℕ} (δ : (Fin m → ZMod 2) → K) (hδ : ∀ x, δ x ≠ 0)
    (s : (Fin m → ZMod 2) → E) (hs : ∀ x, s x ^ 2 = algebraMap K E (δ x)) (h2 : (2 : E) ≠ 0) :
    Module.finrank F (IntermediateField.adjoin K (Set.range s)) =
      Module.finrank F K * 2 ^ (2 ^ m - Module.finrank (ZMod 2) (relationModule δ hδ)) := by
  rw [← Module.finrank_mul_finrank F K (IntermediateField.adjoin K (Set.range s)),
    finrank_adjoin_range δ s hs hδ h2, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end GaloisGroups
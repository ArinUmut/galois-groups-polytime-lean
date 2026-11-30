import Mathlib
import GaloisGroups.E2E.TowersField.ChainCount

/-!
# One layer of a chain of subfields (Proposition 1.3, E.11)

Let `L/F` be finite normal inside an algebraically closed `E`, and `A ≤ B ≤ L` intermediate fields
with `B = A(β)`. The group `G = Gal(L/F)` acts on the embeddings `A →ₐ[F] L` and `B →ₐ[F] L` by
composition, and restriction is equivariant. On the fibre over an embedding `ρ` of `A`, the action of
the stabilizer of `ρ` is determined by an `A`-embedding of the splitting field
`N = A(roots of minpoly_A β)` into `E`, after conjugating `ρ` to the inclusion. There are
`[N : A] = |Gal(minpoly_A β)|` of them, so (`card_range_step`)

`|im (G → Sym Emb(B))| ≤ |im (G → Sym Emb(A))| · |Gal(minpoly_A β)|^{[A : F]}`.

This is the layer of the embedding `G ≤ H_t ≀ ⋯ ≀ H_1` of the paper, with `H_i = Gal(minpoly)`.
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial MulAction

section Layer

variable {F E : Type*} [Field F] [Field E] [Algebra F E] (L : IntermediateField F E)

/-- `Gal(L/F)` acts on embeddings into `L` by composition. -/
instance compAction (A : Type*) [Field A] [Algebra F A] : MulAction (L ≃ₐ[F] L) (A →ₐ[F] L) where
  smul g τ := (g : L →ₐ[F] L).comp τ
  one_smul τ := by ext; rfl
  mul_smul g h τ := by ext; rfl

theorem compAction_apply {A : Type*} [Field A] [Algebra F A] (g : L ≃ₐ[F] L) (τ : A →ₐ[F] L)
    (x : A) : (g • τ) x = g (τ x) := rfl

variable {L}

/-- Restriction of embeddings along `A ≤ B`. -/
def resEmb {A B : IntermediateField F E} (h : A ≤ B) (τ : B →ₐ[F] L) : A →ₐ[F] L :=
  τ.comp (inclusion h)

theorem resEmb_smul {A B : IntermediateField F E} (h : A ≤ B) (g : L ≃ₐ[F] L)
    (τ : B →ₐ[F] L) : resEmb h (g • τ) = g • resEmb h τ := by
  ext; rfl

variable [Normal F L] [FiniteDimensional F L]

/-- Two embeddings of a subfield of the normal field `L` differ by an automorphism of `L`. -/
theorem exists_galois_smul {A : IntermediateField F E} (ρ ρ' : A →ₐ[F] L) :
    ∃ g : L ≃ₐ[F] L, g • ρ = ρ' := by
  let φ : ρ.fieldRange →ₐ[F] L := ρ'.comp (AlgEquiv.ofInjectiveField ρ).symm.toAlgHom
  refine ⟨AlgEquiv.ofBijective (φ.liftNormal L) (AlgHom.bijective _), ?_⟩
  refine AlgHom.ext fun x => ?_
  rw [compAction_apply]
  have h := AlgHom.liftNormal_commutes φ L (⟨ρ x, ⟨x, rfl⟩⟩ : ρ.fieldRange)
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  change (φ.liftNormal L) (ρ x) = ρ' x
  rw [show (ρ x : L) = algebraMap ρ.fieldRange L ⟨ρ x, ⟨x, rfl⟩⟩ from rfl, h]
  change ρ' ((AlgEquiv.ofInjectiveField ρ).symm ⟨ρ x, _⟩) = ρ' x
  congr 1
  apply (AlgEquiv.ofInjectiveField ρ).injective
  rw [AlgEquiv.apply_symm_apply]
  rfl

/-- Embeddings of `B = A(β)` agreeing on `A` and at `β` are equal. -/
theorem emb_ext_adjoin {A B : IntermediateField F E} (hAB : A ≤ B) {β : E}
    (hβ : (adjoin A {β}).restrictScalars F = B) (hβB : β ∈ B) {τ τ' : B →ₐ[F] L}
    (hres : resEmb hAB τ = resEmb hAB τ') (hb : τ ⟨β, hβB⟩ = τ' ⟨β, hβB⟩) : τ = τ' := by
  have hS : B = adjoin F ((A : Set E) ∪ {β}) := by rw [← hβ, restrictScalars_adjoin]
  apply algHom_ext_of_eq_adjoin F hS
  rintro x (hx | rfl)
  · exact congrArg (fun φ : A →ₐ[F] L => φ ⟨x, hx⟩) hres
  · exact hb

end Layer

/-! ### The datum on a fibre -/

section Step

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosed E]
  {L : IntermediateField F E} [Normal F L] [FiniteDimensional F L]

/-- The restriction to `N ⊆ L` of an automorphism of `L` fixing `A`, as an `A`-embedding into `E`. -/
noncomputable def restrictFix {A : IntermediateField F E} {N' : IntermediateField A E}
    (hN : ∀ y ∈ N', y ∈ L) (hAL : A ≤ L) (h : L ≃ₐ[F] L)
    (hfix : ∀ a : A, (h ⟨a, hAL a.2⟩ : E) = a) : N' →ₐ[A] E where
  toFun y := (h ⟨y.1, hN _ y.2⟩ : E)
  map_one' := by
    rw [show (⟨((1 : N') : E), hN _ (1 : N').2⟩ : L) = 1 from rfl, map_one]; rfl
  map_mul' x y := by
    rw [show (⟨((x * y : N') : E), hN _ (x * y).2⟩ : L) = ⟨x.1, hN _ x.2⟩ * ⟨y.1, hN _ y.2⟩ from rfl,
      map_mul]; rfl
  map_zero' := by
    rw [show (⟨((0 : N') : E), hN _ (0 : N').2⟩ : L) = 0 from rfl, map_zero]; rfl
  map_add' x y := by
    rw [show (⟨((x + y : N') : E), hN _ (x + y).2⟩ : L) = ⟨x.1, hN _ x.2⟩ + ⟨y.1, hN _ y.2⟩ from rfl,
      map_add]; rfl
  commutes' a := hfix a

theorem restrictFix_apply {A : IntermediateField F E} {N' : IntermediateField A E}
    (hN : ∀ y ∈ N', y ∈ L) (hAL : A ≤ L) (h : L ≃ₐ[F] L)
    (hfix : ∀ a : A, (h ⟨a, hAL a.2⟩ : E) = a) (y : N') :
    restrictFix hN hAL h hfix y = (h ⟨y.1, hN _ y.2⟩ : E) := rfl

theorem isIntegral_of_mem {β : E} (hβL : β ∈ L) (A : IntermediateField F E) : IsIntegral A β := by
  have h1 : IsIntegral F (⟨β, hβL⟩ : L) := Algebra.IsIntegral.isIntegral _
  have h2 : IsIntegral F β := by simpa using h1.map L.val
  refine ⟨(minpoly F β).map (algebraMap F A), (minpoly.monic h2).map _, ?_⟩
  rw [eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact minpoly.aeval F β

/-- The roots in `E` of the minimal polynomial over `A ⊆ L` of `β ∈ L` lie in the normal field `L`. -/
theorem root_mem_of_normal (A : IntermediateField F E) {β : E} (hβL : β ∈ L) {x : E}
    (hx : x ∈ (minpoly A β).rootSet E) : x ∈ L := by
  have hβint : IsIntegral F β := by
    have h1 : IsIntegral F (⟨β, hβL⟩ : L) := Algebra.IsIntegral.isIntegral _
    simpa using h1.map L.val
  have hx' : aeval x (minpoly A β) = 0 := aeval_eq_zero_of_mem_rootSet hx
  have hdvd := minpoly.dvd_map_of_isScalarTower F A β
  obtain ⟨q, hq⟩ := hdvd
  have hx0 : aeval x (minpoly F β) = 0 := by
    have : aeval x ((minpoly F β).map (algebraMap F A)) = 0 := by
      rw [hq, map_mul, hx', zero_mul]
    rwa [aeval_map_algebraMap] at this
  have hmin : minpoly F (⟨β, hβL⟩ : L) = minpoly F β :=
    (minpoly.algebraMap_eq (algebraMap L E).injective (⟨β, hβL⟩ : L)).symm
  have hspl := Normal.splits (inferInstance : Normal F L) ⟨β, hβL⟩
  rw [hmin] at hspl
  have hroot : (((minpoly F β).map (algebraMap F L)).map (algebraMap L E)).IsRoot x := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, IsRoot, eval_map_algebraMap]
    exact hx0
  obtain ⟨y, rfl⟩ := hspl.mem_range_of_isRoot (Polynomial.map_ne_zero (minpoly.ne_zero hβint)) hroot
  exact y.2

theorem finiteDimensional_of_le' {A : IntermediateField F E} (hAL : A ≤ L) :
    FiniteDimensional F A :=
  FiniteDimensional.of_injective (inclusion hAL).toLinearMap (inclusion hAL).injective

theorem splits_of_le {A : IntermediateField F E} (hAL : A ≤ L) (x : A) :
    ((minpoly F x).map (algebraMap F L)).Splits := by
  rw [← minpoly.algHom_eq (inclusion hAL) (inclusion hAL).injective x]
  exact Normal.splits inferInstance _

/-- An embedding of `B = A(β)` over the inclusion of `A` sends `β` to a root of `minpoly_A β`. -/
theorem emb_gen_mem_rootSet {A B : IntermediateField F E} (hAB : A ≤ B) {β : E} (hβB : β ∈ B)
    (hβint : IsIntegral A β) (τ : B →ₐ[F] L) (hτ : ∀ a : A, (τ (inclusion hAB a) : E) = a) :
    (τ ⟨β, hβB⟩ : E) ∈ (minpoly A β).rootSet E := by
  rw [mem_rootSet']
  refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hβint), ?_⟩
  let ψ : B →+* E := L.val.toRingHom.comp τ.toRingHom
  let j : A →+* B := (inclusion hAB).toRingHom
  have hψj : ψ.comp j = algebraMap A E := by
    ext a; exact hτ a
  have h0 : eval₂ j ⟨β, hβB⟩ (minpoly A β) = 0 := by
    apply B.val.injective
    rw [map_zero]
    have := Polynomial.hom_eval₂ (minpoly A β) j B.val.toRingHom ⟨β, hβB⟩
    change B.val.toRingHom _ = _
    rw [this]
    exact minpoly.aeval A β
  have := Polynomial.hom_eval₂ (minpoly A β) j ψ ⟨β, hβB⟩
  rw [h0, map_zero, hψj] at this
  exact this.symm

/-- **One layer of the chain.** For `A ≤ B = A(β) ≤ L`,
`|im (G → Sym Emb(B))| ≤ |im (G → Sym Emb(A))| · |Gal(minpoly_A β)|^{[A : F]}`. -/
theorem card_range_step {A B : IntermediateField F E} (hAB : A ≤ B) (hBL : B ≤ L) {β : E}
    (hβ : (adjoin A {β}).restrictScalars F = B) :
    Nat.card (toPermHom (L ≃ₐ[F] L) (B →ₐ[F] L)).range ≤
      Nat.card (toPermHom (L ≃ₐ[F] L) (A →ₐ[F] L)).range *
        Nat.card (minpoly A β).Gal ^ Module.finrank F A := by
  classical
  have hAL : A ≤ L := hAB.trans hBL
  haveI : FiniteDimensional F A := finiteDimensional_of_le' hAL
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap F A).injective
  have hβB : β ∈ B := by rw [← hβ]; exact mem_adjoin_simple_self A β
  have hβL : β ∈ L := hBL hβB
  have hβint : IsIntegral A β := isIntegral_of_mem hβL A
  set m := minpoly A β with hm
  set N := adjoin A (m.rootSet E) with hN
  have hNL : ∀ y ∈ N, y ∈ L := by
    intro y hy
    have hle : N.restrictScalars F ≤ L := by
      rw [hN, restrictScalars_adjoin, adjoin_le_iff]
      rintro z (hz | hz)
      · exact hAL hz
      · exact root_mem_of_normal A hβL hz
    exact hle hy
  haveI : IsSplittingField A N m := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional A N := IsSplittingField.finiteDimensional N m
  have hsep : m.Separable := (minpoly.irreducible hβint).separable
  haveI : IsGalois A N := IsGalois.of_separable_splitting_field hsep
  have hcardT : Fintype.card (N →ₐ[A] E) = Nat.card m.Gal := by
    rw [AlgHom.card, Gal.card_of_separable hsep]
    exact (IsSplittingField.algEquiv N m).toLinearEquiv.finrank_eq
  have hcardY : Fintype.card (A →ₐ[F] L) = Module.finrank F A :=
    AlgHom.card_of_splits F A L (splits_of_le hAL)
  -- the conjugating elements
  let ι : A →ₐ[F] L := inclusion hAL
  have hg₀ : ∀ ρ : A →ₐ[F] L, ∃ g : L ≃ₐ[F] L, g • ι = ρ := fun ρ => exists_galois_smul ι ρ
  choose g₀ hg₀ using hg₀
  have hfixι : ∀ (ρ : A →ₐ[F] L) (g : L ≃ₐ[F] L), g • ρ = ρ → ((g₀ ρ)⁻¹ * g * g₀ ρ) • ι = ι := by
    intro ρ g hg
    rw [mul_smul, mul_smul, hg₀ ρ, hg]
    exact inv_smul_eq_iff.2 (hg₀ ρ).symm
  have hfixA : ∀ (ρ : A →ₐ[F] L) (g : L ≃ₐ[F] L), g • ρ = ρ →
      ∀ a : A, ((((g₀ ρ)⁻¹ * g * g₀ ρ) ⟨a, hAL a.2⟩ : L) : E) = a := by
    intro ρ g hg a
    have := congrArg (fun φ : A →ₐ[F] L => (φ a : E)) (hfixι ρ g hg)
    exact this
  let κ : ∀ ρ : A →ₐ[F] L, (L ≃ₐ[F] L) → (N →ₐ[A] E) := fun ρ g =>
    if hg : g • ρ = ρ then restrictFix (N' := N) hNL hAL ((g₀ ρ)⁻¹ * g * g₀ ρ) (hfixA ρ g hg)
    else IsScalarTower.toAlgHom A N E
  refine card_range_le_of_fibres (resEmb hAB) (fun g τ => resEmb_smul hAB g τ)
    (fun _ => N →ₐ[A] E) κ (Nat.card m.Gal) (fun _ => hcardT.le) ?_ |>.trans (le_of_eq ?_)
  · intro ρ g g' hg hg' hκ τ hτ
    have hκ' : ∀ y (hy : y ∈ N), (((g₀ ρ)⁻¹ * g * g₀ ρ) ⟨y, hNL y hy⟩ : L) =
        ((g₀ ρ)⁻¹ * g' * g₀ ρ) ⟨y, hNL y hy⟩ := by
      intro y hy
      have := congrArg (fun φ : N →ₐ[A] E => φ ⟨y, hy⟩) hκ
      simp only [κ, dif_pos hg, dif_pos hg', restrictFix_apply] at this
      exact Subtype.ext this
    obtain ⟨τ', hτ'⟩ : ∃ τ', τ' = (g₀ ρ)⁻¹ • τ := ⟨_, rfl⟩
    have hres' : resEmb hAB τ' = ι := by
      rw [hτ', resEmb_smul, hτ]
      exact inv_smul_eq_iff.2 (hg₀ ρ).symm
    have hkey : ((g₀ ρ)⁻¹ * g * g₀ ρ) • τ' = ((g₀ ρ)⁻¹ * g' * g₀ ρ) • τ' := by
      apply emb_ext_adjoin (L := L) hAB hβ hβB
      · rw [resEmb_smul, resEmb_smul, hres', hfixι ρ g hg, hfixι ρ g' hg']
      · rw [compAction_apply, compAction_apply]
        have hmem : (τ' ⟨β, hβB⟩ : E) ∈ N := by
          apply subset_adjoin
          apply emb_gen_mem_rootSet hAB hβB hβint τ'
          intro a
          exact congrArg (fun φ : A →ₐ[F] L => (φ a : E)) hres'
        exact hκ' _ hmem
    have e : ∀ g'' : L ≃ₐ[F] L, g'' • τ = g₀ ρ • (((g₀ ρ)⁻¹ * g'' * g₀ ρ) • τ') := by
      intro g''
      rw [hτ', ← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
        mul_assoc, mul_inv_cancel, mul_one]
    rw [e g, e g', hkey]
  · rw [hcardY]

/-- `|im (Gal(L/F) → Sym Emb(A))|`, the order of the group induced on the embeddings of `A`. -/
noncomputable abbrev embRange (L A : IntermediateField F E) : ℕ :=
  Nat.card (toPermHom (L ≃ₐ[F] L) (A →ₐ[F] L)).range

theorem embRange_step {A B : IntermediateField F E} (hAB : A ≤ B) (hBL : B ≤ L) {β : E}
    (hβ : (adjoin A {β}).restrictScalars F = B) :
    embRange L B ≤ embRange L A * Nat.card (minpoly A β).Gal ^ Module.finrank F A :=
  card_range_step hAB hBL hβ

theorem embRange_bot : embRange L (⊥ : IntermediateField F E) ≤ 1 := by
  have h1 := Subgroup.card_le_card_group (toPermHom (L ≃ₐ[F] L) ((⊥ : IntermediateField F E) →ₐ[F] L)).range
  rw [Nat.card_perm, Nat.card_eq_fintype_card (α := (⊥ : IntermediateField F E) →ₐ[F] L),
    AlgHom.card_of_splits F (⊥ : IntermediateField F E) L (splits_of_le bot_le),
    IntermediateField.finrank_bot, Nat.factorial_one] at h1
  exact h1

/-- **Faithfulness.** If `L` is generated by the roots of a monic irreducible `p` and `α` is a root,
`Gal(L/F)` acts faithfully on the embeddings of `F(α)`. -/
theorem card_aut_eq_embRange {p : F[X]} (hmon : p.Monic) (hirr : Irreducible p)
    (hL : L = adjoin F (p.rootSet E)) {α : E} (hα : α ∈ p.rootSet E) (hαL : F⟮α⟯ ≤ L) :
    Nat.card (L ≃ₐ[F] L) = embRange L F⟮α⟯ := by
  have hp0 : p ≠ 0 := hmon.ne_zero
  have hαroot : aeval α p = 0 := aeval_eq_zero_of_mem_rootSet hα
  have hint : IsIntegral F α := ⟨p, hmon, hαroot⟩
  have hmin : minpoly F α = p := (minpoly.eq_of_irreducible_of_monic hirr hαroot hmon).symm
  refine (Nat.card_range_of_injective ?_).symm
  rw [injective_iff_map_eq_one]
  intro g hg
  have hfix : ∀ τ : F⟮α⟯ →ₐ[F] L, g • τ = τ := fun τ =>
    congrArg (fun π : Equiv.Perm (F⟮α⟯ →ₐ[F] L) => π τ) hg
  have hroots : ∀ x (hx : x ∈ p.rootSet E), g ⟨x, hL ▸ subset_adjoin F _ hx⟩ =
      ⟨x, hL ▸ subset_adjoin F _ hx⟩ := by
    intro x hx
    have hxL : x ∈ L := hL ▸ subset_adjoin F _ hx
    have hxr : (⟨x, hxL⟩ : L) ∈ (minpoly F α).aroots L := by
      rw [hmin, mem_aroots]
      refine ⟨hp0, ?_⟩
      apply (algebraMap L E).injective
      rw [map_zero, ← aeval_algebraMap_apply]
      exact aeval_eq_zero_of_mem_rootSet hx
    set τ := (algHomAdjoinIntegralEquiv F hint).symm
      (⟨⟨x, hxL⟩, hxr⟩ : {y // y ∈ (minpoly F α).aroots L})
    have hτ : τ (AdjoinSimple.gen F α) = ⟨x, hxL⟩ := algHomAdjoinIntegralEquiv_symm_apply_gen F hint _
    have := congrArg (fun φ : F⟮α⟯ →ₐ[F] L => φ (AdjoinSimple.gen F α)) (hfix τ)
    simp only [compAction_apply, hτ] at this
    exact this
  have hid : (g : L →ₐ[F] L) = AlgHom.id F L := by
    apply algHom_ext_of_eq_adjoin F (S := L) (s := p.rootSet E) hL
    intro x hx
    exact hroots x hx
  ext x
  exact congrArg (fun φ : L →ₐ[F] L => (φ x : E)) hid

end Step
end GaloisGroups.E2E.TowersField
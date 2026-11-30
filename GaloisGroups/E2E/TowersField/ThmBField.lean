import Mathlib
import GaloisGroups.E2E.Towers.TheoremB
import GaloisGroups.E2E.Core.Basic
import GaloisGroups.E2E.Interface.Statements2

/-!
# Theorem B (a) on the field side (plan item G.27)

Let `f ∈ F[X]` be monic irreducible of degree `m ≥ 3` (`F` of characteristic `0`, roots in an
algebraically closed `E`), with roots labelled by `e`, Galois group `P ⊇ A_m` and splitting field
`L_P = F(roots) ⊆ E`. For `d ∈ F[X]` put `δ_i = d(β_i)`, and assume `δ = δ_0 ≠ 0`, `δ ∉ F` and `δ` not a
square in `F(β_0)`. Then:

* `relMod_lattice`: the relation module `R` of the `δ_i` over `L_P` is `0`, `⟨𝟙⟩`, `E` or `𝔽₂^m`;
* `conj_distinct`: the `δ_i` are pairwise distinct (else `δ` would be fixed by `Aut(L_P/F)`);
* `adjoin_conj_eq`: `F(δ_i) = F(β_i)` (primitivity, through the degree `m` of `minpoly δ_i`);
* `minpoly_sqrt_eq`: for `s² = δ`, `minpoly_F s = (minpoly_F δ)(X²)`, of degree `2m`, whose roots are the
  square roots of the `δ_i`;
* `adjoin_rootSet_sqrt`: the splitting field of `minpoly_F s` is `L_P(√δ_1, …, √δ_m)`;
* `thmB_order`: `|Gal(minpoly_F s)| · |R| = |P| · 2^m`.

`theoremBPartA` states the result as `TheoremBPartA` of `Statements2` (`F = ℚ`, `E = ℂ`).
-/

namespace GaloisGroups.E2E.TowersField

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

section Generic

variable {F E : Type*} [Field F] [CharZero F] [Field E] [Algebra F E] [IsAlgClosed E]
  (f : F[X]) [Fact ((f.map (algebraMap F E)).Splits)] {n : ℕ} (e : Fin n ≃ f.rootSet E)

local notation "LP" => Core.rootField f E

theorem root_mem_LP (i : Fin n) : (e i : E) ∈ LP := Core.mem_rootField f E (e i).2

/-- The root `e i` as an element of `L_P`. -/
def rootLP (i : Fin n) : LP := ⟨e i, root_mem_LP f e i⟩

theorem aeval_aut (φ : LP ≃ₐ[F] LP) (x : LP) (p : F[X]) : aeval (φ x) p = φ (aeval x p) :=
  aeval_algHom_apply (φ : LP →ₐ[F] LP) x p

theorem aeval_coe_LP (x : LP) (p : F[X]) : ((aeval x p : LP) : E) = aeval (x : E) p :=
  (aeval_algHom_apply (Core.rootField f E).val x p).symm

theorem aut_root_mem (φ : LP ≃ₐ[F] LP) (i : Fin n) :
    ((φ (rootLP f e i) : LP) : E) ∈ f.rootSet E := by
  have hf0 : f ≠ 0 := ne_zero_of_mem_rootSet (e i).2
  rw [mem_rootSet_of_ne hf0]
  have h1 : aeval (rootLP f e i) f = 0 := by
    apply (Core.rootField f E).val.injective
    rw [map_zero]
    change ((aeval (rootLP f e i) f : LP) : E) = 0
    rw [aeval_coe_LP]
    exact aeval_eq_zero_of_mem_rootSet (e i).2
  have h2 : aeval (φ (rootLP f e i)) f = 0 := by rw [aeval_aut, h1, map_zero]
  rw [← aeval_coe_LP, h2]
  rfl

/-- The permutation of the labels induced by `φ ∈ Aut(L_P/F)`. -/
noncomputable def autIdx (φ : LP ≃ₐ[F] LP) (i : Fin n) : Fin n :=
  e.symm ⟨φ (rootLP f e i), aut_root_mem f e φ i⟩

theorem autIdx_spec (φ : LP ≃ₐ[F] LP) (i : Fin n) :
    φ (rootLP f e i) = rootLP f e (autIdx f e φ i) := by
  apply Subtype.ext
  simp only [rootLP, autIdx, Equiv.apply_symm_apply]

theorem rootLP_injective : Function.Injective (rootLP f e) := fun i j h =>
  e.injective (Subtype.ext (by simpa [rootLP] using congrArg Subtype.val h))

/-- The action of `Aut(L_P/F)` on the labels. -/
noncomputable def autAction : MulAction (LP ≃ₐ[F] LP) (Fin n) where
  smul φ i := autIdx f e φ i
  one_smul i := rootLP_injective f e (by
    change rootLP f e (autIdx f e 1 i) = _
    rw [← autIdx_spec]; rfl)
  mul_smul φ ψ i := rootLP_injective f e (by
    change rootLP f e (autIdx f e (φ * ψ) i) = rootLP f e (autIdx f e φ (autIdx f e ψ i))
    rw [← autIdx_spec, ← autIdx_spec, AlgEquiv.mul_apply, autIdx_spec])

variable (d : F[X])

/-- The conjugates `δ_i = d(β_i) ∈ L_P`. -/
noncomputable def conjLP (i : Fin n) : LP := aeval (rootLP f e i) d

theorem coe_conjLP (i : Fin n) : (conjLP f e d i : E) = aeval (e i : E) d := by
  rw [conjLP, aeval_coe_LP]; rfl

theorem conjLP_aut (φ : LP ≃ₐ[F] LP) (i : Fin n) :
    φ (conjLP f e d i) = conjLP f e d (autIdx f e φ i) := by
  rw [conjLP, conjLP, ← autIdx_spec, aeval_aut]

/-- Elements of the labelled Galois group are induced by automorphisms of `L_P`. -/
theorem exists_aut_of_mem (π : Equiv.Perm (Fin n)) (hπ : π ∈ galPermGroup f E e) :
    ∃ φ : LP ≃ₐ[F] LP, ∀ i, autIdx f e φ i = π i := by
  obtain ⟨φ, hφ⟩ := (Core.mem_galPermGroup_iff_adjoin f E e π).1 hπ
  refine ⟨φ, fun i => rootLP_injective f e ?_⟩
  rw [← autIdx_spec]
  exact Subtype.ext (hφ i)

/-- **The four possible relation modules.** -/
theorem relMod_lattice (hn : 3 ≤ n) (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e)
    (hδ : ∀ i, conjLP f e d i ≠ 0) :
    IsGiantLattice (relationModule (conjLP f e d) hδ) := by
  letI := autAction f e
  exact relationModule_lattice (P := LP ≃ₐ[F] LP) hn (conjLP f e d) hδ
    (fun φ i => conjLP_aut f e d φ i)
    (fun σ hσ => exists_aut_of_mem f e σ (hA hσ))
/-! ### `A_m` on labels -/

omit [CharZero F] [IsAlgClosed E] [Fact ((f.map (algebraMap F E)).Splits)] in
theorem exists_alt_map (hn : 3 ≤ n) (i j : Fin n) : ∃ σ ∈ alternatingGroup (Fin n), σ i = j := by
  classical
  by_cases hij : i = j
  · exact ⟨1, Subgroup.one_mem _, by rw [hij]; rfl⟩
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_contra hcon
    push_neg at hcon
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ {i, j} := fun k _ => by
      by_cases h : k = i
      · simp [h]
      · simp [hcon k h]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ, Fintype.card_fin] at this
    have h2 := Finset.card_insert_le i ({j} : Finset (Fin n))
    rw [Finset.card_singleton] at h2
    omega
  refine ⟨Equiv.swap i k * Equiv.swap i j, ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap (Ne.symm hki),
      Equiv.Perm.sign_swap hij]
    rfl
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm hij)
      (Ne.symm hkj)]

omit [CharZero F] [IsAlgClosed E] [Fact ((f.map (algebraMap F E)).Splits)] in
theorem exists_alt_pair (hn : 3 ≤ n) {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ σ ∈ alternatingGroup (Fin n), (σ a = c ∧ σ b = d) ∨ (σ a = d ∧ σ b = c) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    have key : ∀ a b c d : Fin 3, a ≠ b → c ≠ d → ∃ j : Fin 3,
        ((finRotate 3 ^ (j : ℕ)) a = c ∧ (finRotate 3 ^ (j : ℕ)) b = d) ∨
          ((finRotate 3 ^ (j : ℕ)) a = d ∧ (finRotate 3 ^ (j : ℕ)) b = c) := by decide
    obtain ⟨j, hj⟩ := key a b c d hab hcd
    exact ⟨_, finRotate3_pow_mem j, hj⟩
  · obtain ⟨σ, hσ, h1, h2⟩ := exists_even_perm_two h c d a b hcd hab
    exact ⟨σ, hσ, Or.inl ⟨h1, h2⟩⟩

/-! ### Distinct conjugates and `F(δ_i) = F(β_i)` -/

instance isSplittingField_LP : IsSplittingField F LP f :=
  adjoin_rootSet_isSplittingField Fact.out

instance finiteDimensional_LP : FiniteDimensional F LP := IsSplittingField.finiteDimensional LP f

instance isGalois_LP : IsGalois F LP := ⟨⟩

/-- **The conjugates are pairwise distinct** (otherwise `δ` would be fixed by `Aut(L_P/F)`). -/
theorem conj_distinct (hn : 3 ≤ n) (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e)
    (i₀ : Fin n) (hδF : (conjLP f e d i₀ : E) ∉ Set.range (algebraMap F E)) :
    Function.Injective (conjLP f e d) := by
  intro a b hab
  by_contra hne
  have hall : ∀ c c', conjLP f e d c = conjLP f e d c' := by
    intro c c'
    by_cases hcc : c = c'
    · rw [hcc]
    obtain ⟨σ, hσ, hσ'⟩ := exists_alt_pair hn hne hcc
    obtain ⟨φ, hφ⟩ := exists_aut_of_mem f e σ (hA hσ)
    have ha := conjLP_aut f e d φ a
    have hb := conjLP_aut f e d φ b
    rw [hφ] at ha hb
    rcases hσ' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2, ← ha, ← hb, hab]
    · rw [← h1, ← h2, ← ha, ← hb, hab]
  apply hδF
  have hfix : conjLP f e d i₀ ∈ (⊥ : IntermediateField F LP) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro φ
    rw [conjLP_aut, hall]
  obtain ⟨c, hc⟩ := (IntermediateField.mem_bot).1 hfix
  exact ⟨c, by rw [← hc]; rfl⟩

theorem conjLP_isRoot_minpoly (hn : 3 ≤ n) (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e)
    (i j : Fin n) : aeval (conjLP f e d j) (minpoly F (conjLP f e d i)) = 0 := by
  obtain ⟨σ, hσ, hσij⟩ := exists_alt_map hn i j
  obtain ⟨φ, hφ⟩ := exists_aut_of_mem f e σ (hA hσ)
  rw [← hσij, ← hφ, ← conjLP_aut, aeval_aut, minpoly.aeval, map_zero]

theorem natDegree_minpoly_conj_ge (hn : 3 ≤ n) (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e)
    (i₀ : Fin n) (hδF : (conjLP f e d i₀ : E) ∉ Set.range (algebraMap F E)) (i : Fin n) :
    n ≤ (minpoly F (conjLP f e d i)).natDegree := by
  classical
  have hint : IsIntegral F (conjLP f e d i) := Algebra.IsIntegral.isIntegral _
  set p := (minpoly F (conjLP f e d i)).map (algebraMap F LP)
  have hp0 : p ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hsub : Finset.univ.image (conjLP f e d) ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, eval_map_algebraMap]
    exact conjLP_isRoot_minpoly f e d hn hA i j
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (conj_distinct f e d hn hA i₀ hδF), Finset.card_univ,
    Fintype.card_fin] at h1
  calc n ≤ p.roots.toFinset.card := h1
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := card_roots' p
    _ = (minpoly F (conjLP f e d i)).natDegree := natDegree_map _

include e in
theorem natDegree_eq_card (hirr : Irreducible f) : f.natDegree = n := by
  rw [← card_rootSet_eq_natDegree (K := E) hirr.separable Fact.out, Fintype.card_congr e.symm,
    Fintype.card_fin]

/-! ### The fields `F(δ_i)` and the minimal polynomial of `√δ` -/

section Degrees

variable (hmon : f.Monic) (hirr : Irreducible f) (hn : 3 ≤ n)
  (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e) (i₀ : Fin n)
  (hδF : (conjLP f e d i₀ : E) ∉ Set.range (algebraMap F E))
include hmon hirr hn hA hδF

theorem isIntegral_root (i : Fin n) : IsIntegral F (e i : E) :=
  ⟨f, hmon, aeval_eq_zero_of_mem_rootSet (e i).2⟩

theorem minpoly_conj_coe (i : Fin n) :
    minpoly F (conjLP f e d i : E) = minpoly F (conjLP f e d i) :=
  minpoly.algebraMap_eq (algebraMap LP E).injective _

/-- **`F(δ_i) = F(β_i)`.** -/
theorem adjoin_conj_eq (i : Fin n) : F⟮(conjLP f e d i : E)⟯ = F⟮(e i : E)⟯ := by
  have hβint := isIntegral_root f e d hmon hirr hn hA i₀ hδF i
  haveI : FiniteDimensional F F⟮(e i : E)⟯ := adjoin.finiteDimensional hβint
  have hle : F⟮(conjLP f e d i : E)⟯ ≤ F⟮(e i : E)⟯ := by
    rw [adjoin_simple_le_iff, coe_conjLP]
    exact IntermediateField.algebra_adjoin_le_adjoin F {(e i : E)} (aeval_mem_adjoin_singleton F (e i : E))
  have hint : IsIntegral F (conjLP f e d i : E) := by
    have := (Algebra.IsIntegral.isIntegral (R := F) (conjLP f e d i)).map (Core.rootField f E).val
    simpa using this
  apply IntermediateField.eq_of_le_of_finrank_le hle
  rw [adjoin.finrank hβint, adjoin.finrank hint,
    ← minpoly.eq_of_irreducible_of_monic hirr (aeval_eq_zero_of_mem_rootSet (e i).2) hmon,
    natDegree_eq_card f e hirr, minpoly_conj_coe f e d hmon hirr hn hA i₀ hδF]
  exact natDegree_minpoly_conj_ge f e d hn hA i₀ hδF i

theorem natDegree_minpoly_conj (i : Fin n) :
    (minpoly F (conjLP f e d i : E)).natDegree = n := by
  have hint : IsIntegral F (conjLP f e d i : E) := by
    have := (Algebra.IsIntegral.isIntegral (R := F) (conjLP f e d i)).map (Core.rootField f E).val
    simpa using this
  have hβint := isIntegral_root f e d hmon hirr hn hA i₀ hδF i
  rw [← adjoin.finrank hint, adjoin_conj_eq f e d hmon hirr hn hA i₀ hδF i, adjoin.finrank hβint,
    ← minpoly.eq_of_irreducible_of_monic hirr (aeval_eq_zero_of_mem_rootSet (e i).2) hmon,
    natDegree_eq_card f e hirr]

/-- The roots in `E` of `minpoly_F δ_{i₀}` are exactly the `δ_j`. -/
theorem root_minpoly_conj_iff (t : E) :
    aeval t (minpoly F (conjLP f e d i₀ : E)) = 0 ↔ ∃ j, t = conjLP f e d j := by
  classical
  have hint : IsIntegral F (conjLP f e d i₀ : E) := by
    have := (Algebra.IsIntegral.isIntegral (R := F) (conjLP f e d i₀)).map (Core.rootField f E).val
    simpa using this
  have hroot : ∀ j, aeval (conjLP f e d j : E) (minpoly F (conjLP f e d i₀ : E)) = 0 := fun j => by
    rw [minpoly_conj_coe f e d hmon hirr hn hA i₀ hδF, ← aeval_coe_LP,
      conjLP_isRoot_minpoly f e d hn hA i₀ j]; rfl
  set h := minpoly F (conjLP f e d i₀ : E)
  constructor
  · intro ht
    set p := h.map (algebraMap F E)
    have hp0 : p ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
    have hinj : Function.Injective fun j => (conjLP f e d j : E) :=
      Subtype.val_injective.comp (conj_distinct f e d hn hA i₀ hδF)
    have hsub : Finset.univ.image (fun j => (conjLP f e d j : E)) ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, eval_map_algebraMap]
      exact hroot j
    have hcard : p.roots.toFinset.card ≤ n := by
      calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := card_roots' p
        _ = n := by rw [natDegree_map]; exact natDegree_minpoly_conj f e d hmon hirr hn hA i₀ hδF i₀
    have heq : Finset.univ.image (fun j => (conjLP f e d j : E)) = p.roots.toFinset := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      exact hcard
    have htm : t ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot, eval_map_algebraMap]; exact ht
    rw [← heq] at htm
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 htm
    exact ⟨j, hj.symm⟩
  · rintro ⟨j, rfl⟩
    exact hroot j

variable (hsq : ¬ ∃ y ∈ F⟮(e i₀ : E)⟯, y ^ 2 = (conjLP f e d i₀ : E))
include hsq

/-- **`minpoly_F s = (minpoly_F δ)(X²)`** for `s² = δ`, of degree `2m`. -/
theorem minpoly_sqrt_eq {s : E} (hs : s ^ 2 = (conjLP f e d i₀ : E)) :
    minpoly F s = (minpoly F (conjLP f e d i₀ : E)).comp (X ^ 2) := by
  set δ := (conjLP f e d i₀ : E) with hδdef
  have hδint : IsIntegral F δ := by
    have := (Algebra.IsIntegral.isIntegral (R := F) (conjLP f e d i₀)).map (Core.rootField f E).val
    simpa using this
  set h := minpoly F δ
  have hmonh : h.Monic := minpoly.monic hδint
  have hq : (h.comp (X ^ 2)).Monic := hmonh.comp (monic_X_pow 2) (by norm_num)
  have hqs : aeval s (h.comp (X ^ 2)) = 0 := by
    rw [aeval_comp, aeval_X_pow, hs]; exact minpoly.aeval F δ
  have hsint : IsIntegral F s := ⟨_, hq, hqs⟩
  have hdvd : minpoly F s ∣ h.comp (X ^ 2) := minpoly.dvd F s hqs
  have hdegq : (h.comp (X ^ 2)).natDegree = 2 * n := by
    rw [natDegree_comp, natDegree_X_pow, natDegree_minpoly_conj f e d hmon hirr hn hA i₀ hδF i₀]
    ring
  -- `[F(s) : F] = 2 n`
  have hδs : δ ∈ F⟮s⟯ := by rw [← hs]; exact pow_mem (mem_adjoin_simple_self F s) 2
  have hle : F⟮δ⟯ ≤ F⟮s⟯ := adjoin_simple_le_iff.2 hδs
  have hsnot : s ∉ F⟮δ⟯ := by
    rw [hδdef, adjoin_conj_eq f e d hmon hirr hn hA i₀ hδF i₀]
    intro hsm
    exact hsq ⟨s, hsm, hs⟩
  have hsint' : IsIntegral F⟮δ⟯ s := hsint.tower_top
  have hdeg2 : (minpoly F⟮δ⟯ s).natDegree = 2 := by
    apply le_antisymm
    · have hd : minpoly F⟮δ⟯ s ∣ X ^ 2 - C (⟨δ, mem_adjoin_simple_self F δ⟩ : F⟮δ⟯) :=
        minpoly.dvd _ _ (by simp only [map_sub, map_pow, aeval_X, aeval_C]; rw [hs]; simp)
      calc (minpoly F⟮δ⟯ s).natDegree
          ≤ (X ^ 2 - C (⟨δ, mem_adjoin_simple_self F δ⟩ : F⟮δ⟯)).natDegree :=
            natDegree_le_of_dvd hd (monic_X_pow_sub_C _ two_ne_zero).ne_zero
        _ = 2 := natDegree_X_pow_sub_C _
    · rw [minpoly.two_le_natDegree_iff hsint']
      rintro ⟨x, hx⟩
      exact hsnot (hx ▸ x.2)
  have hext : extendScalars hle = adjoin F⟮δ⟯ {s} := by
    apply restrictScalars_injective F
    rw [extendScalars_restrictScalars, restrictScalars_adjoin]
    apply le_antisymm
    · exact adjoin.mono _ _ _ Set.subset_union_right
    · rw [adjoin_le_iff]
      rintro x (hx | hx)
      · exact hle hx
      · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact mem_adjoin_simple_self F s
  have h1 := relfinrank_mul_relfinrank (bot_le : (⊥ : IntermediateField F E) ≤ F⟮δ⟯) hle
  rw [relfinrank_bot_left, relfinrank_bot_left, relfinrank_eq_finrank_of_le hle, hext,
    adjoin.finrank hsint', hdeg2, adjoin.finrank hδint,
    natDegree_minpoly_conj f e d hmon hirr hn hA i₀ hδF i₀, adjoin.finrank hsint] at h1
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsint) hq hdvd
    (by rw [hdegq, ← h1, mul_comm])).symm

theorem mem_rootSet_minpoly_sqrt {s : E} (hs : s ^ 2 = (conjLP f e d i₀ : E)) (t : E) :
    t ∈ (minpoly F s).rootSet E ↔ ∃ j, t ^ 2 = (conjLP f e d j : E) := by
  have hint : IsIntegral F s := by
    have hδint : IsIntegral F (conjLP f e d i₀ : E) := by
      have := (Algebra.IsIntegral.isIntegral (R := F) (conjLP f e d i₀)).map
        (Core.rootField f E).val
      simpa using this
    refine ⟨_, (minpoly.monic hδint).comp (monic_X_pow 2) (by norm_num), ?_⟩
    rw [eval₂_comp, eval₂_X_pow]
    change aeval (s ^ 2) _ = 0
    rw [hs]; exact minpoly.aeval F _
  rw [mem_rootSet_of_ne (minpoly.ne_zero hint), minpoly_sqrt_eq f e d hmon hirr hn hA i₀ hδF hsq hs,
    aeval_comp, aeval_X_pow, root_minpoly_conj_iff f e d hmon hirr hn hA i₀ hδF]

end Degrees


/-! ### The splitting field and the order formula -/

section Order

variable (hmon : f.Monic) (hirr : Irreducible f) (hn : 3 ≤ n)
  (hA : alternatingGroup (Fin n) ≤ galPermGroup f E e) (i₀ : Fin n)
  (hδF : (conjLP f e d i₀ : E) ∉ Set.range (algebraMap F E))
  (hsq : ¬ ∃ y ∈ F⟮(e i₀ : E)⟯, y ^ 2 = (conjLP f e d i₀ : E))
include hmon hirr hn hA hδF hsq

/-- **The splitting field of `f = minpoly √δ` is `L_P(√δ_1, …, √δ_m)`.** -/
theorem adjoin_rootSet_sqrt {s : E} (hs : s ^ 2 = (conjLP f e d i₀ : E)) (sq : Fin n → E)
    (hsq' : ∀ j, sq j ^ 2 = (conjLP f e d j : E)) :
    adjoin F ((minpoly F s).rootSet E) = (adjoin LP (Set.range sq)).restrictScalars F := by
  have hmem := mem_rootSet_minpoly_sqrt f e d hmon hirr hn hA i₀ hδF hsq hs
  rw [restrictScalars_adjoin]
  apply le_antisymm
  · rw [adjoin_le_iff]
    intro t ht
    obtain ⟨j, hj⟩ := (hmem t).1 ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hj.trans (hsq' j).symm) with h | h
    · rw [h]; exact subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)
    · rw [h]; exact neg_mem (subset_adjoin _ _ (Or.inr ⟨j, rfl⟩))
  · rw [adjoin_le_iff]
    rintro t (ht | ⟨j, rfl⟩)
    · have hLP : Core.rootField f E ≤ adjoin F ((minpoly F s).rootSet E) := by
        rw [Core.rootField, adjoin_le_iff]
        intro x hx
        obtain ⟨j, hj⟩ : ∃ j, (e j : E) = x := ⟨e.symm ⟨x, hx⟩, by simp⟩
        rw [← hj]
        have h1 : (e j : E) ∈ F⟮(conjLP f e d j : E)⟯ := by
          rw [adjoin_conj_eq f e d hmon hirr hn hA i₀ hδF j]; exact mem_adjoin_simple_self F _
        have h2 : F⟮(conjLP f e d j : E)⟯ ≤ adjoin F ((minpoly F s).rootSet E) := by
          rw [adjoin_simple_le_iff, ← hsq' j]
          exact pow_mem (subset_adjoin _ _ ((hmem (sq j)).2 ⟨j, hsq' j⟩)) 2
        exact h2 h1
      exact hLP ht
    · exact subset_adjoin _ _ ((hmem (sq j)).2 ⟨j, hsq' j⟩)

theorem conjLP_ne_zero (hδ0 : (conjLP f e d i₀ : E) ≠ 0) (i : Fin n) : conjLP f e d i ≠ 0 := by
  intro h0
  obtain ⟨σ, hσ, hσi⟩ := exists_alt_map hn i i₀
  obtain ⟨φ, hφ⟩ := exists_aut_of_mem f e σ (hA hσ)
  have := conjLP_aut f e d φ i
  rw [h0, map_zero, hφ, hσi] at this
  exact hδ0 (by rw [← this]; rfl)

/-- **Theorem B (a), order formula.** `|Gal(minpoly √δ)| · |R| = |P| · 2^m`. -/
theorem thmB_order (hδ0 : (conjLP f e d i₀ : E) ≠ 0) {s : E} (hs : s ^ 2 = (conjLP f e d i₀ : E)) :
    Nat.card (minpoly F s).Gal *
        Nat.card (relationModule (conjLP f e d) (conjLP_ne_zero f e d hmon hirr hn hA i₀ hδF hsq hδ0)) =
      Nat.card (galPermGroup f E e) * 2 ^ n := by
  have hδ := conjLP_ne_zero f e d hmon hirr hn hA i₀ hδF hsq hδ0
  have hex : ∀ j, ∃ t : E, t ^ 2 = (conjLP f e d j : E) := fun j =>
    IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose sq hsq' using hex
  have hsint : IsIntegral F s := by
    have hδint : IsIntegral F (conjLP f e d i₀ : E) := by
      have := (Algebra.IsIntegral.isIntegral (R := F) (conjLP f e d i₀)).map
        (Core.rootField f E).val
      simpa using this
    refine ⟨_, (minpoly.monic hδint).comp (monic_X_pow 2) (by norm_num), ?_⟩
    rw [eval₂_comp, eval₂_X_pow]
    change aeval (s ^ 2) _ = 0
    rw [hs]; exact minpoly.aeval F _
  have hsepS : (minpoly F s).Separable := (minpoly.irreducible hsint).separable
  haveI : IsSplittingField F (adjoin F ((minpoly F s).rootSet E)) (minpoly F s) :=
    adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have hGs : Nat.card (minpoly F s).Gal =
      Module.finrank F (adjoin LP (Set.range sq)) := by
    rw [Gal.card_of_separable hsepS,
      ← (IsSplittingField.algEquiv (adjoin F ((minpoly F s).rootSet E)) (minpoly F s)).toLinearEquiv.finrank_eq,
      adjoin_rootSet_sqrt f e d hmon hirr hn hA i₀ hδF hsq hs sq hsq']
    rfl
  have h2 : (2 : E) ≠ 0 := by
    rw [← map_ofNat (algebraMap F E) 2]; exact (_root_.map_ne_zero _).2 two_ne_zero
  have hfr := finrank_adjoin_sqrt (F := F) (K := LP) (E := E) (conjLP f e d) hδ sq
    (fun j => hsq' j) h2
  have hP : Nat.card (galPermGroup f E e) = Module.finrank F LP := by
    rw [← Nat.card_congr (galPermGroupEquiv f E e).toEquiv, Gal.card_of_separable hirr.separable]
    exact (Core.sfEquiv f E).toLinearEquiv.finrank_eq
  have hR : Nat.card (relationModule (conjLP f e d) hδ) =
      2 ^ Module.finrank (ZMod 2) (relationModule (conjLP f e d) hδ) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hle : Module.finrank (ZMod 2) (relationModule (conjLP f e d) hδ) ≤ n := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [hGs, hfr, hR, hP, mul_assoc, ← pow_add, Nat.sub_add_cancel hle]

end Order


end Generic

/-! ### `TheoremBPartA` -/

theorem span_ones_coe (n : ℕ) :
    ((Submodule.span (ZMod 2) {onesV n} : Submodule (ZMod 2) (Fin n → ZMod 2)) :
      Set (Fin n → ZMod 2)) = {0, 1} := by
  ext v
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, rfl⟩
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases h01 a with rfl | rfl
    · left; simp
    · right; funext i; simp [onesV]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by funext i; simp [onesV]⟩

theorem relModule_eq_relationModule {g : ℤ[X]} (ℓ : Labelling g) (d : ℚ[X])
    (hδ : ∀ i, conjLP (fQ g) ℓ d i ≠ 0) :
    relModule ℓ d = (relationModule (conjLP (fQ g) ℓ d) hδ : Set (Fin g.natDegree → ZMod 2)) := by
  ext v
  simp only [relModule, Set.mem_setOf_eq, SetLike.mem_coe, mem_relationModule]
  have hcoe : ((∏ i, conjLP (fQ g) ℓ d i ^ (v i).val : Core.rootField (fQ g) ℂ) : ℂ) =
      ∏ i, thmBConj ℓ d i ^ (v i).val := by
    rw [IntermediateField.coe_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [IntermediateField.coe_pow, coe_conjLP]; rfl
  constructor
  · rintro ⟨y, hy, hy2⟩
    refine ⟨⟨y, hy⟩, Subtype.val_injective ?_⟩
    rw [hcoe, IntermediateField.coe_mul, ← hy2, sq]
  · rintro ⟨r, hr⟩
    refine ⟨r, r.2, ?_⟩
    rw [← hcoe, hr, IntermediateField.coe_mul, sq]

/-- **Theorem B (a)** (`TheoremBPartA` of `Statements2`): the relation module is one of
`0, ⟨𝟙⟩, E, 𝔽₂^m`, and `|Gal(f)| · |R| = |P| · 2^m` for `f` the minimal polynomial of `√δ`. -/
theorem theoremBPartA : TheoremBPartA := by
  intro g ℓ d hm hmon hirr hA δ hδ0 hsq hδF
  set i₀ : Fin g.natDegree := ⟨0, by omega⟩
  have hmonQ : (fQ g).Monic := hmon.map _
  have hirrQ : Irreducible (fQ g) := irreducible_map_rat hmon.isPrimitive hirr
  have hδe : (conjLP (fQ g) ℓ d i₀ : ℂ) = δ := coe_conjLP _ _ _ _
  rw [← hδe] at hδ0 hsq hδF
  have hA' : alternatingGroup (Fin g.natDegree) ≤ galPermGroup (fQ g) ℂ ℓ := hA
  have hδ := conjLP_ne_zero (fQ g) ℓ d hmonQ hirrQ hm hA' i₀ hδF hsq hδ0
  rw [relModule_eq_relationModule ℓ d hδ]
  refine ⟨?_, fun s hs => ?_⟩
  · rcases relMod_lattice (fQ g) ℓ d hm hA' hδ with h | h | h | h <;> rw [h]
    · left; simp
    · right; left; exact span_ones_coe _
    · right; right; left; rfl
    · right; right; right; simp
  · rw [← hδe] at hs
    have := thmB_order (fQ g) ℓ d hmonQ hirrQ hm hA' i₀ hδF hsq hδ0 hs
    exact this

end GaloisGroups.E2E.TowersField

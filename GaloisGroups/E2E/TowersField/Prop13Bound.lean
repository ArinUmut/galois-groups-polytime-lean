import Mathlib
import GaloisGroups.E2E.TowersField.ChainGalois
import GaloisGroups.E2E.TowersField.MarotiBound
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Interface.Contracts

/-!
# The order bound of Proposition 1.3 (E.11–E.14)

Let `h` be monic irreducible of degree `k` with a root `α`, and `ℚ = F_0 ⋖ F_1 ⋖ ⋯ ⋖ F_t = ℚ(α)` a
maximal chain of subfields in which no primitive component of degree `> C` is a giant
(`Prop13Hyp C h`). With `H_i = Gal(minpoly_{F_{i-1}} β_i)` (`F_i = F_{i-1}(β_i)`):

* `card_gal_layer`: `H_i` acts primitively on its roots (maximality of the chain, WP-1b's
  `isPreprimitive_iff_no_intermediate`), so `|H_i| ≤ 2^{C a_i}`, `a_i = [F_i : F_{i-1}]`
  (`card_le_of_primitive`, Maróti);
* `prop13_card_bound`: `|Gal(h)| ≤ ∏_i |H_i|^{[F_{i-1}:ℚ]} ≤ 2^{C Σ_i [F_i : ℚ]} ≤ 2^{2 C k}`
  (`card_range_step` along the chain, and `Σ_i [F_i:ℚ] ≤ 2 [F_t:ℚ]` since the degrees at least double).
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial MulAction GaloisGroups GaloisGroups.E2E

theorem isIntegral_of_finiteDimensional {A B : IntermediateField ℚ ℂ} [FiniteDimensional ℚ B]
    {β : ℂ} (hβB : β ∈ B) : IsIntegral A β := by
  have h1 : IsIntegral ℚ (⟨β, hβB⟩ : B) := Algebra.IsIntegral.isIntegral _
  have h2 : IsIntegral ℚ β := by simpa using h1.map B.val
  refine ⟨(minpoly ℚ β).map (algebraMap ℚ A), (minpoly.monic h2).map _, ?_⟩
  rw [eval₂_map, ← IsScalarTower.algebraMap_eq]
  exact minpoly.aeval ℚ β

/-- **One primitive component.** If `A ⋖ B = A(β)` and `Gal(minpoly_A β)` is not a giant when its
degree exceeds `C`, then `|Gal(minpoly_A β)| ≤ 2^{C · deg}`. -/
theorem card_gal_layer (hM : MarotiTheorem) {C : ℕ} (hC : 5 ≤ C) {A B : IntermediateField ℚ ℂ}
    (hcov : A ⋖ B) [FiniteDimensional ℚ B] {β : ℂ} (hβ : (adjoin A {β}).restrictScalars ℚ = B)
    (hng : C < (minpoly A β).natDegree →
      ¬ IsGiantAction (minpoly A β).Gal ((minpoly A β).rootSet ℂ)) :
    Nat.card (minpoly A β).Gal ≤ 2 ^ (C * (minpoly A β).natDegree) := by
  have hβB : β ∈ B := by rw [← hβ]; exact mem_adjoin_simple_self A β
  have hβint : IsIntegral A β := isIntegral_of_finiteDimensional hβB
  haveI : CharZero A := charZero_of_injective_algebraMap (algebraMap ℚ A).injective
  set m := minpoly A β with hm
  have hirr : Irreducible m := minpoly.irreducible hβint
  have hsep : m.Separable := hirr.separable
  have hroot : β ∈ m.rootSet ℂ := by
    rw [mem_rootSet']
    exact ⟨Polynomial.map_ne_zero (minpoly.ne_zero hβint), minpoly.aeval A β⟩
  have hprim : IsPreprimitive m.Gal (m.rootSet ℂ) := by
    rw [Core.isPreprimitive_iff_no_intermediate m ℂ hirr hsep ⟨β, hroot⟩]
    intro K hK
    have hAX : A ≤ K.restrictScalars ℚ := fun x hx => K.algebraMap_mem ⟨x, hx⟩
    have hXB : K.restrictScalars ℚ ≤ B := by
      rw [← hβ]; exact fun x hx => hK hx
    rcases hcov.eq_or_eq hAX hXB with h | h
    · left
      apply restrictScalars_injective ℚ
      rw [h, restrictScalars_bot_eq_self]
    · right
      apply restrictScalars_injective ℚ
      rw [h, ← hβ]
  set P := (Gal.galActionHom m ℂ).range with hP
  let f : (m.rootSet ℂ) →ₑ[(Gal.galActionHom m ℂ).rangeRestrict] (m.rootSet ℂ) :=
    { toFun := id, map_smul' := fun _ _ => rfl }
  have hprimP : IsPreprimitive P (m.rootSet ℂ) :=
    IsPreprimitive.of_surjective (f := f) Function.surjective_id
  have hcardP : Nat.card P = Nat.card m.Gal :=
    Nat.card_range_of_injective (Gal.galActionHom_injective m ℂ)
  have hcardΩ : Fintype.card (m.rootSet ℂ) = m.natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  have key := card_le_of_primitive hM P hprimP hC (by
    rw [hcardΩ]
    by_cases hd : C < m.natDegree
    · right
      intro hg
      exact hng hd hg
    · left; omega)
  rw [hcardP, hcardΩ] at key
  exact key

/-- A primitive element over `ℚ` of a finite intermediate field generates it over any subfield. -/
theorem exists_gen {A B : IntermediateField ℚ ℂ} (hAB : A ≤ B) [FiniteDimensional ℚ B] :
    ∃ β : ℂ, (adjoin A {β}).restrictScalars ℚ = B := by
  obtain ⟨γ, hγ⟩ := Field.exists_primitive_element ℚ B
  have hγ' : ℚ⟮(γ : ℂ)⟯ = B := by
    rw [← lift_adjoin_simple, hγ, lift_top]
  refine ⟨γ, ?_⟩
  rw [restrictScalars_adjoin]
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (hx | hx)
    · exact hAB hx
    · rw [Set.mem_singleton_iff] at hx; rw [hx]; exact γ.2
  · exact le_trans (le_of_eq hγ'.symm) (adjoin.mono _ _ _ Set.subset_union_right)

/-- Monotonicity along a chain of covering relations. -/
theorem chain_le {l : List (IntermediateField ℚ ℂ)} (hc : l.IsChain fun A B => A ⋖ B) :
    ∀ (i j : ℕ) (hij : i ≤ j) (hj : j < l.length), l[i] ≤ l[j] := by
  intro i j hij hj
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h; exact le_rfl
    · exact (ih (by omega) (by omega)).trans (hc.getElem j hj).le

/-- `[B : ℚ] = deg(minpoly_A β) · [A : ℚ]` for `B = A(β)`. -/
theorem finrank_step {A B : IntermediateField ℚ ℂ} (hAB : A ≤ B) [FiniteDimensional ℚ B] {β : ℂ}
    (hβ : (adjoin A {β}).restrictScalars ℚ = B) :
    Module.finrank ℚ B = (minpoly A β).natDegree * Module.finrank ℚ A := by
  have hβB : β ∈ B := by rw [← hβ]; exact mem_adjoin_simple_self A β
  have hint : IsIntegral A β := isIntegral_of_finiteDimensional hβB
  have h1 := relfinrank_mul_relfinrank (bot_le : (⊥ : IntermediateField ℚ ℂ) ≤ A) hAB
  rw [relfinrank_bot_left, relfinrank_bot_left] at h1
  have hext : extendScalars hAB = adjoin A {β} := by
    apply restrictScalars_injective ℚ
    rw [extendScalars_restrictScalars]
    exact hβ.symm
  rw [relfinrank_eq_finrank_of_le hAB, hext, adjoin.finrank hint] at h1
  rw [← h1, mul_comm]

theorem two_le_natDegree_step {A B : IntermediateField ℚ ℂ} (hcov : A ⋖ B) [FiniteDimensional ℚ B]
    {β : ℂ} (hβ : (adjoin A {β}).restrictScalars ℚ = B) : 2 ≤ (minpoly A β).natDegree := by
  have hβB : β ∈ B := by rw [← hβ]; exact mem_adjoin_simple_self A β
  rw [minpoly.two_le_natDegree_iff (isIntegral_of_finiteDimensional hβB)]
  rintro ⟨a, ha⟩
  have hβA : β ∈ A := ha ▸ a.2
  apply hcov.lt.ne'
  rw [← hβ]
  apply le_antisymm
  · intro x hx
    have : adjoin A {β} = ⊥ := (adjoin_simple_eq_bot_iff).2 ⟨⟨β, hβA⟩, rfl⟩
    rw [this, restrictScalars_bot_eq_self] at hx
    exact hx
  · intro x hx
    exact (IntermediateField.algebraMap_mem (adjoin A {β}) (⟨x, hx⟩ : A))

/-- **Proposition 1.3, order bound.** Under Maróti's theorem, `|Gal(h)| ≤ 2^{2 C k}` for monic
irreducible `h` of degree `k` with a maximal chain of subfields of `ℚ(α)` without primitive giant
components of degree `> C` (`C ≥ 5`). -/
theorem prop13_card_bound (hM : MarotiTheorem) {C : ℕ} (hC : 5 ≤ C) {h : ℤ[X]} (hm : h.Monic)
    (hirr : Irreducible h) (hyp : Prop13Hyp C h) :
    Nat.card (fQ h).Gal ≤ 2 ^ (2 * C * h.natDegree) := by
  obtain ⟨α, hα, Fl, ⟨hhead, hlast, hchain⟩, hng⟩ := hyp
  have hirrQ : Irreducible (fQ h) := irreducible_map_rat hm.isPrimitive hirr
  have hmonQ : (fQ h).Monic := hm.map _
  have hsep : (fQ h).Separable := hirrQ.separable
  set L := adjoin ℚ ((fQ h).rootSet ℂ) with hLdef
  haveI : IsSplittingField ℚ L (fQ h) := adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  haveI : FiniteDimensional ℚ L := IsSplittingField.finiteDimensional L (fQ h)
  haveI : Normal ℚ L := Normal.of_isSplittingField (fQ h)
  haveI : IsGalois ℚ L := IsGalois.of_separable_splitting_field hsep
  have hcardGal : Nat.card (fQ h).Gal = Nat.card (L ≃ₐ[ℚ] L) := by
    rw [Gal.card_of_separable hsep, IsGalois.card_aut_eq_finrank]
    exact ((IsSplittingField.algEquiv L (fQ h)).toLinearEquiv.finrank_eq).symm
  have hαL : ℚ⟮α⟯ ≤ L := adjoin_simple_le_iff.2 (subset_adjoin _ _ hα)
  have hfaith := card_aut_eq_embRange hmonQ hirrQ hLdef hα hαL
  -- the chain
  have hne : Fl ≠ [] := by rintro rfl; simp at hhead
  have hn : 0 < Fl.length := List.length_pos_of_ne_nil hne
  have h0 : Fl[0] = ⊥ := by
    cases Fl with
    | nil => exact absurd rfl hne
    | cons a l => simp at hhead; simp [hhead]
  have hlast' : Fl[Fl.length - 1] = ℚ⟮α⟯ := by
    rw [List.getLast?_eq_getElem?] at hlast
    rw [List.getElem?_eq_getElem (by omega)] at hlast
    exact Option.some_injective _ hlast
  have hFL : ∀ i (hi : i < Fl.length), Fl[i] ≤ L := fun i hi =>
    (chain_le hchain i (Fl.length - 1) (by omega) (by omega)).trans (hlast' ▸ hαL)
  have hfd : ∀ i (hi : i < Fl.length), FiniteDimensional ℚ Fl[i] := fun i hi =>
    finiteDimensional_of_le' (hFL i hi)
  let d : ℕ → ℕ := fun i => Module.finrank ℚ (Fl.getD i ⊥)
  have hd : ∀ i (hi : i < Fl.length), d i = Module.finrank ℚ Fl[i] := fun i hi => by
    show Module.finrank ℚ (Fl.getD i ⊥) = _
    rw [List.getD_eq_getElem _ _ hi]
  have key : ∀ i (hi : i < Fl.length),
      embRange L Fl[i] ≤ 2 ^ (C * ∑ j ∈ Finset.range i, d (j + 1)) ∧
      ∑ j ∈ Finset.range i, d (j + 1) + 2 ≤ 2 * d i := by
    intro i
    induction i with
    | zero =>
      intro hi
      refine ⟨?_, ?_⟩
      · have := embRange_bot (L := L)
        simp only [Finset.range_zero, Finset.sum_empty, mul_zero, pow_zero]
        rwa [← h0] at this
      · rw [hd 0 hi, h0, IntermediateField.finrank_bot]; simp
    | succ i ih =>
      intro hi
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have hcov : Fl[i] ⋖ Fl[i + 1] := hchain.getElem i hi
      haveI := hfd (i + 1) hi
      obtain ⟨β, hβ⟩ := exists_gen hcov.le
      have hstep := embRange_step hcov.le (hFL (i + 1) hi) hβ
      have hlayer := card_gal_layer hM hC hcov hβ (hng i hi β hβ)
      have hfr := finrank_step hcov.le hβ
      have h2 := two_le_natDegree_step hcov hβ
      set a := (minpoly Fl[i] β).natDegree
      have hdi : d (i + 1) = a * d i := by rw [hd (i + 1) hi, hd i (by omega), hfr]
      rw [Finset.sum_range_succ, hdi]
      refine ⟨?_, ?_⟩
      · calc embRange L Fl[i + 1]
            ≤ embRange L Fl[i] * Nat.card (minpoly Fl[i] β).Gal ^ Module.finrank ℚ Fl[i] := hstep
          _ ≤ 2 ^ (C * ∑ j ∈ Finset.range i, d (j + 1)) * (2 ^ (C * a)) ^ d i := by
            rw [hd i (by omega)]
            exact Nat.mul_le_mul ih1 (Nat.pow_le_pow_left hlayer _)
          _ = 2 ^ (C * (∑ j ∈ Finset.range i, d (j + 1) + a * d i)) := by
            rw [← pow_mul, ← pow_add]; ring_nf
      · have : 2 * d i ≤ a * d i := Nat.mul_le_mul_right _ h2
        omega
  obtain ⟨k1, k2⟩ := key (Fl.length - 1) (by omega)
  rw [hlast'] at k1
  have hdk : d (Fl.length - 1) = h.natDegree := by
    rw [hd _ (by omega), hlast', adjoin.finrank (⟨fQ h, hmonQ, aeval_eq_zero_of_mem_rootSet hα⟩),
      ← minpoly.eq_of_irreducible_of_monic hirrQ (aeval_eq_zero_of_mem_rootSet hα) hmonQ]
    exact natDegree_map_eq_of_injective (algebraMap ℤ ℚ).injective_int h
  rw [hcardGal, hfaith]
  refine k1.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  rw [hdk] at k2
  nlinarith

end GaloisGroups.E2E.TowersField

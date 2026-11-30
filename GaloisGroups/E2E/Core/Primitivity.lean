import Mathlib
import GaloisGroups.E2E.Core.Basic
import GaloisGroups.E2E.Galois.Lemma23
import GaloisGroups.E2E.Interface.Contracts

/-!
# Primitivity and intermediate fields (Theorem 2.2, inventory B.13)

For `f ∈ F[X]` irreducible and separable, splitting in `E`, and a root `α ∈ E`, the Galois group
acts primitively on the roots exactly when `F(α)` has no intermediate field other than `F` and
`F(α)` (`isPreprimitive_iff_no_intermediate`). The proof: the stabilizer of `α` is the fixing
subgroup of `F(α)` in `Gal(SF/F)` (`stabilizer_eq_fixingSubgroup`), primitivity of a transitive
action is maximality of the stabilizer (Mathlib's `isCoatom_stabilizer_iff_preprimitive`), the
Galois correspondence turns maximality of the fixing subgroup into minimality of `F(α)` over `F`
(`isCoatom_stabilizer_iff`), and the embedding of the splitting field into `E` identifies the
intermediate fields below `F(α)` on both sides (`forall_le_adjoin_iff`).

For `f ∈ ℤ[X]` (`isPrimitiveGal_iff_no_intermediate`) and a maximal chain of subfields
`ℚ = F_0 ⋖ F_1 ⋖ ⋯ ⋖ F_t = ℚ(α)` as returned by Landau–Miller [LM85]
(`isPrimitiveGal_iff_chain_length`): `G` is primitive iff the chain has length at most `2`. The
decision procedure of Theorem 2.2 is `primTest` (`primitivityTestSpec`: the contract
`PrimitivityTestSpec`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

section Field

variable {F : Type*} [Field F] (f : F[X]) (E : Type*) [Field E] [Algebra F E]
  [Fact ((f.map (algebraMap F E)).Splits)]

/-- The root of `f` in the splitting field corresponding to `x`. -/
noncomputable abbrev sfRoot (x : f.rootSet E) : f.SplittingField :=
  ((Gal.rootsEquivRootsAux f E).symm x : f.SplittingField)

theorem mem_fixingSubgroup_adjoin_simple {L : Type*} [Field L] [Algebra F L] (a : L)
    (σ : Gal(L/F)) : σ ∈ (F⟮a⟯).fixingSubgroup ↔ σ a = a := by
  rw [fixingSubgroup_adjoin, _root_.mem_fixingSubgroup_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  rfl

theorem galSMul_eq_iff (σ : f.Gal) (x y : f.rootSet E) :
    σ • x = y ↔ σ (sfRoot f E x) = sfRoot f E y := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    rw [coe_galSMul] at h'
    apply (sfEmb f E).injective
    change sfEmb f E (σ (sfRoot f E x)) = sfEmb f E (sfRoot f E y)
    rw [sfEmb_rootsEquivRootsAux_symm]
    exact h'
  · intro h
    apply Subtype.ext
    rw [coe_galSMul]
    change sfEmb f E (σ (sfRoot f E x)) = _
    rw [h]
    exact sfEmb_rootsEquivRootsAux_symm f E y

theorem stabilizer_eq_fixingSubgroup (x : f.rootSet E) :
    MulAction.stabilizer f.Gal x = (F⟮sfRoot f E x⟯).fixingSubgroup := by
  ext σ
  rw [MulAction.mem_stabilizer_iff, galSMul_eq_iff]
  exact (mem_fixingSubgroup_adjoin_simple (sfRoot f E x) σ).symm
theorem isAtom_iff_forall {α : Type*} [PartialOrder α] [OrderBot α] (a : α) :
    IsAtom a ↔ a ≠ ⊥ ∧ ∀ b ≤ a, b = ⊥ ∨ b = a := by
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun b hb => (eq_or_lt_of_le hb).elim Or.inr fun hlt => Or.inl (h b hlt)⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun b hb => (h b hb.le).resolve_right hb.ne⟩

theorem isCoatom_stabilizer_iff (hsep : f.Separable) (x : f.rootSet E) :
    IsCoatom (MulAction.stabilizer f.Gal x) ↔ IsAtom (F⟮sfRoot f E x⟯) := by
  have := IsGalois.of_separable_splitting_field (E := f.SplittingField) hsep
  have key : IsCoatom ((F⟮sfRoot f E x⟯).fixingSubgroup) ↔ IsAtom F⟮sfRoot f E x⟯ := by
    rw [← isAtom_dual_iff_isCoatom]
    exact IsGalois.intermediateFieldEquivSubgroup.isAtom_iff _
  rw [stabilizer_eq_fixingSubgroup]
  exact key

theorem map_sfEmb_adjoin (x : f.rootSet E) :
    (F⟮sfRoot f E x⟯).map (sfEmb f E) = F⟮(x : E)⟯ := by
  rw [adjoin_map, Set.image_singleton, sfEmb_rootsEquivRootsAux_symm]

theorem le_of_map_le {A B : IntermediateField F f.SplittingField}
    (h : A.map (sfEmb f E) ≤ B.map (sfEmb f E)) : A ≤ B := by
  intro y hy
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 (h ((IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩))
  rwa [← (sfEmb f E).injective hzy]

/-- Intermediate fields below `F(α)` in `E` and below `F(α)` in the splitting field. -/
theorem forall_le_adjoin_iff (x : f.rootSet E) :
    (∀ K : IntermediateField F f.SplittingField, K ≤ F⟮sfRoot f E x⟯ →
        K = ⊥ ∨ K = F⟮sfRoot f E x⟯) ↔
      ∀ K : IntermediateField F E, K ≤ F⟮(x : E)⟯ → K = ⊥ ∨ K = F⟮(x : E)⟯ := by
  have hmap := map_sfEmb_adjoin f E x
  have hle : F⟮(x : E)⟯ ≤ (sfEmb f E).fieldRange := by
    rw [fieldRange_sfEmb, adjoin_simple_le_iff]
    exact mem_rootField f E x.2
  have hinj := IntermediateField.map_injective (sfEmb f E)
  constructor
  · intro h K hK
    have hK' : K ≤ (sfEmb f E).fieldRange := hK.trans hle
    rcases h (K.comap (sfEmb f E)) (by
        apply le_of_map_le f E
        rw [map_comap_eq_self hK', hmap]
        exact hK) with h0 | h1
    · left; rw [← map_comap_eq_self hK', h0, IntermediateField.map_bot]
    · right; rw [← map_comap_eq_self hK', h1, hmap]
  · intro h K hK
    rcases h (K.map (sfEmb f E)) (by
        rw [← hmap]
        intro y hy
        obtain ⟨z, hz, rfl⟩ := (IntermediateField.mem_map _).1 hy
        exact (IntermediateField.mem_map _).2 ⟨z, hK hz, rfl⟩) with h0 | h1
    · left; apply hinj; rw [h0, IntermediateField.map_bot]
    · right; apply hinj; rw [h1, hmap]

theorem galSMul_eq_of_mem_bot (x : f.rootSet E) (hx : sfRoot f E x ∈ (⊥ : IntermediateField F
    f.SplittingField)) (σ : f.Gal) : σ • x = x := by
  obtain ⟨c, hc⟩ := (mem_bot).1 hx
  apply Subtype.ext
  rw [coe_galSMul]
  change sfEmb f E (σ (sfRoot f E x)) = _
  rw [← hc, show σ (algebraMap F f.SplittingField c) = algebraMap F f.SplittingField c from
    AlgEquiv.commutes (σ : f.SplittingField ≃ₐ[F] f.SplittingField) c, hc]
  exact sfEmb_rootsEquivRootsAux_symm f E x

/-- **Theorem 2.2, primitivity criterion (B.13).** For `f` irreducible and separable with a root
`α` in `E`, `Gal(f)` acts primitively on the roots iff no field lies strictly between `F` and
`F(α)`. -/
theorem isPreprimitive_iff_no_intermediate (hirr : Irreducible f) (hsep : f.Separable)
    (x : f.rootSet E) :
    MulAction.IsPreprimitive f.Gal (f.rootSet E) ↔
      ∀ K : IntermediateField F E, K ≤ F⟮(x : E)⟯ → K = ⊥ ∨ K = F⟮(x : E)⟯ := by
  have := Gal.galAction_isPretransitive f E hirr
  have := IsGalois.of_separable_splitting_field (E := f.SplittingField) hsep
  rcases subsingleton_or_nontrivial (f.rootSet E) with hs | hnt
  · have hpre : MulAction.IsPreprimitive f.Gal (f.rootSet E) :=
      MulAction.IsPreprimitive.of_subsingleton
    have hstab : (F⟮sfRoot f E x⟯).fixingSubgroup = (⊥ : IntermediateField F
        f.SplittingField).fixingSubgroup := by
      rw [← stabilizer_eq_fixingSubgroup, IntermediateField.fixingSubgroup_bot]
      ext σ
      exact iff_of_true (MulAction.mem_stabilizer_iff.2 (@Subsingleton.elim _ hs _ _))
        (Subgroup.mem_top σ)
    have hbot : F⟮sfRoot f E x⟯ = ⊥ :=
      IsGalois.intermediateFieldEquivSubgroup.injective (congrArg OrderDual.toDual hstab)
    have hbotE : F⟮(x : E)⟯ = ⊥ := by
      rw [← map_sfEmb_adjoin, hbot, IntermediateField.map_bot]
    refine ⟨fun _ K hK => Or.inl (le_bot_iff.1 (hbotE ▸ hK)), fun _ => hpre⟩
  · have hne : F⟮sfRoot f E x⟯ ≠ ⊥ := by
      intro h
      have hmem := adjoin_simple_eq_bot_iff.1 h
      obtain ⟨y, z, hyz⟩ := exists_pair_ne (f.rootSet E)
      obtain ⟨σ, hσ⟩ := MulAction.exists_smul_eq f.Gal x y
      obtain ⟨τ, hτ⟩ := MulAction.exists_smul_eq f.Gal x z
      rw [galSMul_eq_of_mem_bot f E x hmem] at hσ hτ
      exact hyz (hσ.symm.trans hτ)
    rw [← MulAction.isCoatom_stabilizer_iff_preprimitive f.Gal x, isCoatom_stabilizer_iff f E hsep,
      isAtom_iff_forall, forall_le_adjoin_iff]
    exact and_iff_right hne

end Field

/-! ### Integer polynomials and Landau–Miller chains -/

/-- `G` is primitive iff `ℚ(α)` has no proper intermediate field. -/
theorem isPrimitiveGal_iff_no_intermediate {f : ℤ[X]} (hm : f.Monic) (hf : Irreducible f)
    {α : ℂ} (hα : α ∈ (fQ f).rootSet ℂ) :
    IsPrimitiveGal f ↔ ∀ K : IntermediateField ℚ ℂ, K ≤ ℚ⟮α⟯ → K = ⊥ ∨ K = ℚ⟮α⟯ := by
  have hirr := irreducible_map_rat hm.isPrimitive hf
  exact isPreprimitive_iff_no_intermediate (fQ f) ℂ hirr hirr.separable ⟨α, hα⟩

/-- A chain of intermediate fields with consecutive covering relations is strictly increasing. -/
theorem chain_lt_last {L : List (IntermediateField ℚ ℂ)} (h : L.IsChain fun A B => A ⋖ B)
    {A : IntermediateField ℚ ℂ} {B : IntermediateField ℚ ℂ} (l : List (IntermediateField ℚ ℂ))
    (hL : L = A :: l) (hB : L.getLast? = some B) (hl : l ≠ []) : A < B := by
  subst hL
  have hpw : (A :: l).Pairwise (· < ·) :=
    List.isChain_iff_pairwise.1 (h.imp fun _ _ hab => hab.lt)
  have hBmem : B ∈ l := by
    obtain ⟨b, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    rw [List.getLast?_cons_cons] at hB
    exact List.mem_of_getLast? hB
  exact List.rel_of_pairwise_cons hpw hBmem

/-- **Theorem 2.2 with a Landau–Miller chain.** For a maximal chain `ℚ = F_0 ⋖ ⋯ ⋖ F_t = ℚ(α)`,
`G` is primitive iff the chain has at most two members. -/
theorem isPrimitiveGal_iff_chain_length {f : ℤ[X]} (hm : f.Monic) (hf : Irreducible f)
    {α : ℂ} (hα : α ∈ (fQ f).rootSet ℂ) (L : List (IntermediateField ℚ ℂ))
    (hhead : L.head? = some ⊥) (hlast : L.getLast? = some ℚ⟮α⟯)
    (hchain : L.IsChain fun A B => A ⋖ B) :
    IsPrimitiveGal f ↔ L.length ≤ 2 := by
  rw [isPrimitiveGal_iff_no_intermediate hm hf hα]
  match L, hhead, hlast, hchain with
  | [], h, _, _ => simp at h
  | [A], h, h', _ =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at h h'
    subst h
    refine ⟨fun _ => by simp, fun _ K hK => Or.inl (le_bot_iff.1 (h' ▸ hK))⟩
  | [A, B], h, h', hc =>
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_cons_cons,
      List.getLast?_singleton] at h h'
    subst h h'
    have hcov : (⊥ : IntermediateField ℚ ℂ) ⋖ ℚ⟮α⟯ := by
      simpa using hc
    refine ⟨fun _ => by simp, fun _ K hK => ?_⟩
    rcases eq_or_lt_of_le hK with h1 | h1
    · exact Or.inr h1
    rcases eq_or_lt_of_le (bot_le : ⊥ ≤ K) with h2 | h2
    · exact Or.inl h2.symm
    · exact absurd h1 (hcov.2 h2)
  | A :: B :: C :: l, h, h', hc =>
    simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    have hcov : (⊥ : IntermediateField ℚ ℂ) ⋖ B := (List.isChain_cons_cons.1 hc).1
    have hBl : B < ℚ⟮α⟯ :=
      chain_lt_last (List.isChain_cons_cons.1 hc).2 (C :: l) rfl
        (by rw [List.getLast?_cons_cons] at h'; exact h') (List.cons_ne_nil C l)
    simp only [List.length_cons]
    refine ⟨fun hP => ?_, fun h => by omega⟩
    rcases hP B hBl.le with h1 | h1
    · exact absurd h1 hcov.lt.ne'
    · exact absurd h1 hBl.ne

/-! ### The primitivity test -/

/-- The decision of Theorem 2.2: ask Landau–Miller for a maximal chain of subfields of `ℚ(α)` and
answer whether it has at most two members (inspecting at most three list cells). -/
def chainShort : List (List ℚ) → Bool
  | _ :: _ :: _ :: _ => false
  | _ => true

theorem chainShort_iff (l : List (List ℚ)) : chainShort l = true ↔ l.length ≤ 2 := by
  match l with
  | [] => simp [chainShort]
  | [_] => simp [chainShort]
  | [_, _] => simp [chainShort]
  | _ :: _ :: _ :: _ => simp [chainShort]

/-- The program of Theorem 2.2.

Uncharged local steps: the length test `chainShort c` on the answer; `O(1)` list cells. -/
def primTest (f : ℤ[X]) : GProg Bool := do
  let c ← ask (.subfieldChain f)
  return chainShort c

/-- **Contract `PrimitivityTestSpec`.** -/
theorem primitivityTestSpec : PrimitivityTestSpec := by
  refine ⟨primTest, fun O hO => ⟨fun f hm hf => ?_, ?_⟩⟩
  · have hirr := irreducible_map_rat hm.isPrimitive hf
    have hdeg : (fQ f).degree ≠ 0 := (irreducible_map_rat hm.isPrimitive hf).natDegree_pos.ne'
      |> fun h => by rw [degree_eq_natDegree hirr.ne_zero]; exact_mod_cast h
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (fQ f) hdeg
    have hαr : α ∈ (fQ f).rootSet ℂ := (mem_rootSet_of_ne hirr.ne_zero).2 hα
    obtain ⟨h1, h2, h3⟩ := hO.landauMiller f hm hf α hαr
    rw [isPrimitiveGal_iff_chain_length hm hf hαr _ h1 h2 h3, List.length_map]
    change chainShort (ansChain O f) = true ↔ _
    exact chainShort_iff _
  · obtain ⟨K, hK⟩ := hO.cost
    refine ⟨K, fun f => ?_⟩
    have : (primTest f).cost O = O.cost (.subfieldChain f) := by
      simp [primTest]
    rw [this]
    exact hK _

end GaloisGroups.E2E.Core

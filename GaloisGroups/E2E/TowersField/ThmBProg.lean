import Mathlib
import GaloisGroups.E2E.TowersField.ThmBTests
import GaloisGroups.E2E.Interface.Computable

/-!
# Theorem B (b): the program and `IsThmBAlg` (plan item G.28)

`R` is decided by the three tests `𝟙 ∈ R`, `e_1 ∈ R`, `e_1 + e_2 ∈ R` (repository:
`theoremB_tests_determine`), i.e. by whether `N(δ) = ∏ δ_i`, `δ_1`, `δ_1 δ_2` are squares in `L_P`. By
`sq_LP_iff` (`Θ_K = K^{×2} ∪ w² K^{×2}`, `w² = disc g`) each of these is two square tests in the field
`K` of the element: `ℚ`, `K_1 = ℚ(β_1)`, `K_2 = ℚ(β_1, β_2)` — at most six square tests, each a
factorization of `X² − x` over the field (`[Len83, Lan85]`).

The square tests are the subroutine `sq g a d c` (`c = 0, …, 5`), specified by `IsSqTestAlg`
(a contract for WP-1/WP-9: present the field and the element and factor `X² − x` with the level-0
oracle `factorNF`). The program `thmBProg sq` asks the six tests and decodes the answer.

* `thmBProg_isThmBAlg : IsSqTestAlg sq → IsThmBAlg (thmBProg sq)`; with `TheoremBPartA` this is
  `TheoremBFor (thmBProg sq)` (`theoremBFor_thmBProg`).
-/

namespace GaloisGroups.E2E.TowersField

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

/-! ### The elements and fields of the tests -/

/-- `w = ∏_{i<j}(β_i − β_j)` in `ℂ`. -/
noncomputable def vdmC {g : ℤ[X]} (ℓ : Labelling g) : ℂ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, ((ℓ i : ℂ) - ℓ j)

/-- The element of test `c / 2`: `∏ δ_i`, `δ_1`, `δ_1 δ_2` (labels `0, 1`). -/
noncomputable def testElt {g : ℤ[X]} (ℓ : Labelling g) (d : ℚ[X]) (h2 : 2 ≤ g.natDegree) :
    ℕ → ℂ
  | 0 => ∏ i, thmBConj ℓ d i
  | 1 => thmBConj ℓ d ⟨0, by omega⟩
  | _ => thmBConj ℓ d ⟨0, by omega⟩ * thmBConj ℓ d ⟨1, by omega⟩

/-- The field of test `c / 2`: `ℚ`, `ℚ(β_1)`, `ℚ(β_1, β_2)`. -/
noncomputable def testField {g : ℤ[X]} (ℓ : Labelling g) (h2 : 2 ≤ g.natDegree) :
    ℕ → IntermediateField ℚ ℂ
  | 0 => ⊥
  | 1 => ℚ⟮(ℓ ⟨0, by omega⟩ : ℂ)⟯
  | _ => adjoin ℚ {(ℓ ⟨0, by omega⟩ : ℂ), (ℓ ⟨1, by omega⟩ : ℂ)}

/-- Square-test programs: `sq g a d c`. -/
abbrev SqTestProg : Type := (g : ℤ[X]) → List (ℚ × ℚ) → ℚ[X] → ℕ → GProg Bool

/-- **Contract for the square tests** (requested from WP-1/WP-9). For good input of degree `≥ 3` and
`k < 3`: test `2k` decides whether `x_k` is a square in `K_k`, test `2k + 1` whether `w² x_k` is; the
cost is polynomial in `inSize g a + qpolySize d`. -/
def IsSqTestAlg (sq : SqTestProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ g a ℓ d, GoodInput g a ℓ → ∀ hm : 3 ≤ g.natDegree, ∀ k < 3,
      ((sq g a d (2 * k)).run O = true ↔
        ∃ y ∈ testField ℓ (by omega) k, y ^ 2 = testElt ℓ d (by omega) k) ∧
      ((sq g a d (2 * k + 1)).run O = true ↔
        ∃ y ∈ testField ℓ (by omega) k, y ^ 2 = vdmC ℓ ^ 2 * testElt ℓ d (by omega) k)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ g a d c,
      (sq g a d c).cost O ≤ K * (inSize g a + qpolySize d + 2) ^ K)

/-- Decoding the three test bits: `3` for `𝔽₂^m`, `2` for `E`, `1` for `⟨𝟙⟩`, `0` for `0`. -/
def decodeB (b1 b2 b3 : Bool) : ℕ := if b2 then 3 else if b3 then 2 else if b1 then 1 else 0

/-- **Theorem B (b), the program.**

Uncharged local steps:
* the Boolean `||` of the two answers of each test and `decodeB`: constant. -/
def thmBProg (sq : SqTestProg) (g : ℤ[X]) (a : List (ℚ × ℚ)) (d : ℚ[X]) : GProg ℕ := do
  let t0 ← sq g a d 0
  let t1 ← sq g a d 1
  let t2 ← sq g a d 2
  let t3 ← sq g a d 3
  let t4 ← sq g a d 4
  let t5 ← sq g a d 5
  pure (decodeB (t0 || t1) (t2 || t3) (t4 || t5))

/-! ### Decoding -/

section Decode

variable {n : ℕ}

theorem decodeB_spec (hn : 3 ≤ n) {R : Submodule (ZMod 2) (Fin n → ZMod 2)} (hR : IsGiantLattice R)
    {b1 b2 b3 : Bool} (h1 : b1 = true ↔ onesV n ∈ R)
    (h2 : b2 = true ↔ ev (⟨0, by omega⟩ : Fin n) ∈ R)
    (h3 : b3 = true ↔ ev (⟨0, by omega⟩ : Fin n) + ev ⟨1, by omega⟩ ∈ R) :
    (decodeB b1 b2 b3 = 0 ↔ R = ⊥) ∧
      (decodeB b1 b2 b3 = 1 ↔ R = Submodule.span (ZMod 2) {onesV n}) ∧
      (decodeB b1 b2 b3 = 2 ↔ R = evenSub n) ∧ (decodeB b1 b2 b3 = 3 ↔ R = ⊤) := by
  set i0 : Fin n := ⟨0, by omega⟩
  set i1 : Fin n := ⟨1, by omega⟩
  set i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h20 : i2 ≠ i0 := by simp [i0, i2, Fin.ext_iff]
  have h21 : i2 ≠ i1 := by simp [i1, i2, Fin.ext_iff]
  have hb : ∀ b : Bool, (b = true ↔ False) → b = false := by decide
  have ht : ∀ b : Bool, (b = true ↔ True) → b = true := by decide
  have L0 : R = ⊥ → decodeB b1 b2 b3 = 0 := by
    rintro rfl
    rw [hb b1 (by rw [h1, Submodule.mem_bot]; simp [onesV_ne_zero i0]),
      hb b2 (by rw [h2, Submodule.mem_bot]; simp [ev_ne_zero i0]),
      hb b3 (by rw [h3, Submodule.mem_bot]; simp [ev_add_ne_zero h01])]
    rfl
  have L1 : R = Submodule.span (ZMod 2) {onesV n} → decodeB b1 b2 b3 = 1 := by
    rintro rfl
    rw [ht b1 (by rw [h1]; simp [Submodule.mem_span_singleton_self]),
      hb b2 (by rw [h2, mem_span_onesV]; simp [ev_ne_zero i0, ev_ne_onesV h01]),
      hb b3 (by rw [h3, mem_span_onesV]; simp [ev_add_ne_zero h01, ev_add_ne_onesV h20 h21])]
    rfl
  have L2 : R = evenSub n → decodeB b1 b2 b3 = 2 := by
    rintro rfl
    rw [hb b2 (by rw [h2]; simp [ev_not_mem_evenSub i0]),
      ht b3 (by rw [h3]; simp [ev_add_mem_evenSub i0 i1])]
    rfl
  have L3 : R = ⊤ → decodeB b1 b2 b3 = 3 := by
    rintro rfl
    rw [ht b2 (by rw [h2]; simp)]
    rfl
  refine ⟨⟨fun h => ?_, L0⟩, ⟨fun h => ?_, L1⟩, ⟨fun h => ?_, L2⟩, ⟨fun h => ?_, L3⟩⟩ <;>
    rcases hR with h' | h' | h' | h'
  all_goals first
    | exact h'
    | (have := L0 h'; omega)
    | (have := L1 h'; omega)
    | (have := L2 h'; omega)
    | (have := L3 h'; omega)

end Decode

/-! ### The tests through `sq_LP_iff` -/

section Bridge

variable {g : ℤ[X]} (ℓ : Labelling g) (d : ℚ[X])

local notation "LPg" => Core.rootField (fQ g) ℂ

theorem map_fieldS' (S : Finset (Fin g.natDegree)) :
    (fieldS' (fQ g) ℓ S).map (Core.rootField (fQ g) ℂ).val =
      adjoin ℚ ((fun i => (ℓ i : ℂ)) '' (S : Set (Fin g.natDegree))) := by
  rw [fieldS', adjoin_map, ← Set.image_comp]
  rfl

theorem exists_sq_fieldS'_iff (S : Finset (Fin g.natDegree)) (x : LPg) :
    (∃ y ∈ fieldS' (fQ g) ℓ S, y ^ 2 = x) ↔
      ∃ y ∈ adjoin ℚ ((fun i => (ℓ i : ℂ)) '' (S : Set (Fin g.natDegree))), y ^ 2 = (x : ℂ) := by
  rw [← map_fieldS']
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, (mem_map _).2 ⟨y, hy, rfl⟩, by rw [← h]; rfl⟩
  · rintro ⟨y', hy', h⟩
    obtain ⟨y, hy, rfl⟩ := (mem_map _).1 hy'
    exact ⟨y, hy, Subtype.val_injective (by rw [← h]; rfl)⟩

theorem exists_sq_LP_iff (x : LPg) :
    (∃ y : LPg, y ^ 2 = x) ↔ ∃ y ∈ splitField g, y ^ 2 = (x : ℂ) := by
  constructor
  · rintro ⟨y, h⟩; exact ⟨y, y.2, by rw [← h]; rfl⟩
  · rintro ⟨y, hy, h⟩; exact ⟨⟨y, hy⟩, Subtype.val_injective (by rw [← h]; rfl)⟩

theorem coe_vdm : ((vdm (fQ g) ℓ : LPg) : ℂ) = vdmC ℓ := by
  change (Core.rootField (fQ g) ℂ).val (vdm (fQ g) ℓ) = vdmC ℓ
  rw [vdm, map_prod, vdmC]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_sub]
  rfl

theorem isSquare_iff_exists_sq {R : Type*} [CommMonoid R] (x : R) : IsSquare x ↔ ∃ y, y ^ 2 = x := by
  constructor
  · rintro ⟨r, hr⟩; exact ⟨r, by rw [hr, sq]⟩
  · rintro ⟨y, hy⟩; exact ⟨y, by rw [← hy, sq]⟩

end Bridge

/-! ### Correctness and cost -/

section Main

theorem prod_pow_ev {M : Type*} [CommMonoid M] {n : ℕ} (c : Fin n → M) (i : Fin n) :
    ∏ j, c j ^ (ev i j).val = c i := by
  rw [Finset.prod_eq_single i]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [ev, h1]
  · intro j _ hj; simp [ev, hj]
  · simp

theorem prod_pow_ev2 {M : Type*} [CommMonoid M] {n : ℕ} (c : Fin n → M) {i k : Fin n}
    (hik : i ≠ k) : ∏ j, c j ^ ((ev i + ev k) j).val = c i * c k := by
  rw [Finset.prod_eq_mul i k hik]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [ev, hik, hik.symm, h1]
  · intro j _ hj; simp [ev, hj.1, hj.2]
  · simp
  · simp

theorem prod_pow_ones {M : Type*} [CommMonoid M] {n : ℕ} (c : Fin n → M) :
    ∏ j, c j ^ (onesV n j).val = ∏ j, c j := by
  have h1 : (1 : ZMod 2).val = 1 := rfl
  simp [onesV, h1]

theorem run_thmBProg (sq : SqTestProg) (O : GOracle) (g : ℤ[X]) (a : List (ℚ × ℚ)) (d : ℚ[X]) :
    (thmBProg sq g a d).run O = decodeB ((sq g a d 0).run O || (sq g a d 1).run O)
      ((sq g a d 2).run O || (sq g a d 3).run O) ((sq g a d 4).run O || (sq g a d 5).run O) := by
  simp only [thmBProg, Prog.run_bind, Prog.run_pure']

theorem cost_thmBProg (sq : SqTestProg) (O : GOracle) (g : ℤ[X]) (a : List (ℚ × ℚ)) (d : ℚ[X]) :
    (thmBProg sq g a d).cost O = (sq g a d 0).cost O + ((sq g a d 1).cost O +
      ((sq g a d 2).cost O + ((sq g a d 3).cost O + ((sq g a d 4).cost O +
        ((sq g a d 5).cost O + 0))))) := by
  simp only [thmBProg, Prog.cost_bind, Prog.run_bind, Prog.cost_pure']

/-- **Theorem B (b)** for the program `thmBProg sq`, given the square tests. -/
theorem thmBProg_isThmBAlg {sq : SqTestProg} (hsq : IsSqTestAlg sq) : IsThmBAlg (thmBProg sq) := by
  intro O hO
  refine ⟨fun g a ℓ d hg hm hA hδ0 hsqδ hδF => ?_, fun hS => ?_⟩
  · set i0 : Fin g.natDegree := ⟨0, by omega⟩
    set i1 : Fin g.natDegree := ⟨1, by omega⟩
    have hmonQ : (fQ g).Monic := hg.1.map _
    have hirrQ : Irreducible (fQ g) := irreducible_map_rat hg.1.isPrimitive hg.2.1
    have hδe : (conjLP (fQ g) ℓ d i0 : ℂ) = aeval (ℓ i0 : ℂ) d := coe_conjLP _ _ _ _
    rw [← hδe] at hδ0 hsqδ hδF
    have hA' : alternatingGroup (Fin g.natDegree) ≤ galPermGroup (fQ g) ℂ ℓ := hA
    have hδ := conjLP_ne_zero (fQ g) ℓ d hmonQ hirrQ hm hA' i0 hδF hsqδ hδ0
    set R := relationModule (conjLP (fQ g) ℓ d) hδ
    have hlat := relMod_lattice (fQ g) ℓ d hm hA' hδ
    have hc := (hsq O hO).1 g a ℓ d hg hm
    -- the three tests
    have htest : ∀ (k : ℕ) (hk : k < 3) (S : Finset (Fin g.natDegree)) (x : Core.rootField (fQ g) ℂ),
        x ∈ fieldS' (fQ g) ℓ S →
        adjoin ℚ ((fun i => (ℓ i : ℂ)) '' (S : Set (Fin g.natDegree))) = testField ℓ (by omega) k →
        (x : ℂ) = testElt ℓ d (by omega) k →
        (((sq g a d (2 * k)).run O || (sq g a d (2 * k + 1)).run O) = true ↔ IsSquare x) := by
      intro k hk S x hx hF hE
      rw [isSquare_iff_exists_sq, sq_LP_iff (fQ g) ℓ S hA' hx, exists_sq_fieldS'_iff,
        exists_sq_fieldS'_iff, Bool.or_eq_true, (hc k hk).1, (hc k hk).2, hF]
      have hE2 : ((vdm (fQ g) ℓ ^ 2 * x : Core.rootField (fQ g) ℂ) : ℂ) =
          vdmC ℓ ^ 2 * testElt ℓ d (by omega) k := by
        rw [IntermediateField.coe_mul, IntermediateField.coe_pow, coe_vdm, hE]
      rw [hE, hE2]
    have hb1 : ((sq g a d 0).run O || (sq g a d 1).run O) = true ↔ onesV _ ∈ R := by
      rw [mem_relationModule, prod_pow_ones]
      refine htest 0 (by norm_num) ∅ _ ?_ ?_ ?_
      · have hbot : fieldS' (fQ g) ℓ ∅ = ⊥ := by simp [fieldS']
        rw [hbot, IsGalois.mem_bot_iff_fixed]
        intro φ
        rw [map_prod]
        exact Fintype.prod_equiv (autPerm (fQ g) ℓ φ) _ _ fun i => by
          rw [conjLP_aut]; rfl
      · simp [testField]
      · change ((Core.rootField (fQ g) ℂ).val (∏ i, conjLP (fQ g) ℓ d i)) = _
        rw [map_prod]
        exact Finset.prod_congr rfl fun i _ => coe_conjLP _ _ _ _
    have hb2 : ((sq g a d 2).run O || (sq g a d 3).run O) = true ↔ ev i0 ∈ R := by
      rw [mem_relationModule, prod_pow_ev]
      refine htest 1 (by norm_num) {i0} _ ?_ ?_ (coe_conjLP _ _ _ _)
      · simp only [fieldS', Finset.coe_singleton, Set.image_singleton]
        exact IntermediateField.algebra_adjoin_le_adjoin _ _
          (aeval_mem_adjoin_singleton _ _)
      · simp only [Finset.coe_singleton, Set.image_singleton]
        rfl
    have hb3 : ((sq g a d 4).run O || (sq g a d 5).run O) = true ↔ ev i0 + ev i1 ∈ R := by
      have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      rw [mem_relationModule, prod_pow_ev2 _ h01]
      refine htest 2 (by norm_num) {i0, i1} _ ?_ ?_ ?_
      · have hle : ∀ i ∈ ({i0, i1} : Finset (Fin g.natDegree)),
            conjLP (fQ g) ℓ d i ∈ fieldS' (fQ g) ℓ {i0, i1} := by
          intro i hi
          have h1 : conjLP (fQ g) ℓ d i ∈ adjoin ℚ {rootLP (fQ g) ℓ i} :=
            IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
          refine adjoin.mono _ _ _ ?_ h1
          rw [Set.singleton_subset_iff]
          exact ⟨i, hi, rfl⟩
        exact mul_mem (hle i0 (by simp)) (hle i1 (by simp))
      · simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq,
          Set.image_singleton]
        rfl
      · rw [IntermediateField.coe_mul, coe_conjLP, coe_conjLP]; rfl
    obtain ⟨d0, d1, d2, d3⟩ := decodeB_spec hm hlat hb1 hb2 hb3
    rw [run_thmBProg, relModule_eq_relationModule ℓ d hδ, d0, d1, d2, d3]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← SetLike.coe_set_eq, Submodule.bot_coe]
    · rw [← SetLike.coe_set_eq, span_ones_coe]
    · rw [← SetLike.coe_set_eq]; rfl
    · rw [← SetLike.coe_set_eq, Submodule.top_coe]
  · obtain ⟨K, hK⟩ := (hsq O hO).2 hS
    refine ⟨6 * K, fun g a d => ?_⟩
    rw [cost_thmBProg]
    set T := inSize g a + qpolySize d + 2
    have hT : 1 ≤ T := by omega
    have h6 := fun c => hK g a d c
    calc _ ≤ K * T ^ K + (K * T ^ K + (K * T ^ K + (K * T ^ K + (K * T ^ K +
          (K * T ^ K + 0))))) := by
          gcongr <;> exact h6 _
      _ = 6 * K * T ^ K := by ring
      _ ≤ 6 * K * T ^ (6 * K) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hT (by omega))

/-- **Theorem B** for `thmBProg sq`: part (a) and the program of part (b). -/
theorem theoremBFor_thmBProg {sq : SqTestProg} (hsq : IsSqTestAlg sq) : TheoremBFor (thmBProg sq) :=
  ⟨theoremBPartA, thmBProg_isThmBAlg hsq⟩

end Main

end GaloisGroups.E2E.TowersField

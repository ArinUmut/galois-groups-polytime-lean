import GaloisGroups.E2E.Towers.Kummer2
import GaloisGroups.E2E.Towers.Wreath

/-!
# Corollary 6.1: the square test for quadratic towers

Corollary 6.1 of the paper has three statements.

1. `R_j ≠ 0` iff `D_j ∈ L_{j-1}^{×2}` (`cor61_norm`). Here `L = L_{j-1}` is Galois over `F` with
   group a finite `2`-group acting transitively on the embeddings `Ω` of `K_{j-1}`, and
   `δ : Ω → L` are the conjugates of `δ_{j-1}`; `D_j = ∏_ω δ ω` lies in `F`. This is the
   repository's `relationModule_ne_bot_iff` (Lemma S) for the Galois action.
2. If `Gal(L/F) ≅ W_{j-1}`, then `D ∈ L^{×2}` iff `D ∈ F^{×2} ⟨D_1, …, D_{j-1}⟩` (`cor61_level`):
   by Kummer duality (`kummerEquiv`) and the level parities (`card_hom_of_mulEquiv`),
   `(Fˣ ∩ L^{×2}) / F^{×2}` has `2 ^ (j - 1)` elements, and the independent `D_1, …, D_{j-1}`
   already give that many classes (`exists_isSquare_mul_prod_of_card_le`).
3. `G_r = W_r` iff `D_1, …, D_r` are independent in `Fˣ / F^{×2}` (`cor61_maximal`), by induction
   on the level. The induction uses, at each level, the order formula
   `|G_j| = |G_{j-1}| 2 ^ (2 ^ (j - 1) - dim R_j)`, the bound `dim R_j ≤ 2 ^ (j - 1)`, the fact that
   `G_j ≤ W_j` with `|W_j| = 2 ^ (2 ^ j - 1)` (`card_wreathW`), and statements 1 and 2; these enter as
   the hypotheses of `cor61_maximal` (`TowerLevels`).

`SqIndep j D` says that `D 1, …, D j` are independent modulo squares; `sqIndep_succ` is the step of
the induction.
-/

namespace GaloisGroups

open MulAction

section Statement1

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

/-- **Corollary 6.1, first statement.** Let `Gal(L/F)` be a `2`-group acting transitively on a finite
set `Ω`, and let `δ : Ω → L` be nonzero and equivariant. Then `D = ∏_ω δ ω` lies in `F`, and the
relation module of the `δ ω` over `L` is nonzero iff `D` is a square in `L`. -/
theorem cor61_norm (hG : IsPGroup 2 (L ≃ₐ[F] L)) {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [MulAction (L ≃ₐ[F] L) Ω] [IsPretransitive (L ≃ₐ[F] L) Ω]
    (δ : Ω → L) (hδ : ∀ ω, δ ω ≠ 0) (hequiv : ∀ (g : L ≃ₐ[F] L) ω, g (δ ω) = δ (g • ω)) :
    (∏ ω, δ ω) ∈ Set.range (algebraMap F L) ∧
      (relationModule δ hδ ≠ ⊥ ↔ IsSquare (∏ ω, δ ω)) := by
  refine ⟨(IsGalois.mem_range_algebraMap_iff_fixed _).mpr fun g => ?_, ?_⟩
  · rw [map_prod]
    simp_rw [hequiv]
    exact Equiv.prod_comp (MulAction.toPerm g : Equiv.Perm Ω) δ
  · exact relationModule_ne_bot_iff δ hG hδ (fun g ω => by rw [AlgEquiv.smul_def]; exact hequiv g ω)

end Statement1

section Statement2

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

/-- **Corollary 6.1, second statement.** Suppose `Gal(L/F) ≅ W_m` and let `D 0, …, D (m - 1) ∈ F` be
nonzero squares in `L`, independent modulo `F^{×2}`. Then a nonzero `d ∈ F` is a square in `L` iff
`d ∈ F^{×2} ⟨D 0, …, D (m - 1)⟩`. -/
theorem cor61_level (h2 : (2 : L) ≠ 0) {m : ℕ} (e : (L ≃ₐ[F] L) ≃* wreathW m)
    (D : Fin m → F) (hD0 : ∀ i, D i ≠ 0) (hDL : ∀ i, IsSquare (algebraMap F L (D i)))
    (hind : relationModule D hD0 = ⊥) {d : F} (hd0 : d ≠ 0) :
    IsSquare (algebraMap F L d) ↔ ∃ v : Fin m → ZMod 2, IsSquare (d * ∏ i, D i ^ (v i).val) := by
  constructor
  · intro hdL
    exact exists_isSquare_mul_prod_of_card_le h2 (card_hom_of_mulEquiv e).le D hD0 hDL hind hd0 hdL
  · rintro ⟨v, c, hc⟩
    have hPL : IsSquare (algebraMap F L (∏ i, D i ^ (v i).val)) := by
      rw [map_prod]
      exact Finset.prod_induction _ (fun x => IsSquare x) (fun _ _ hx hy => hx.mul hy)
        IsSquare.one fun i _ => by rw [map_pow]; exact (hDL i).pow _
    obtain ⟨t, ht⟩ := hPL
    have hP0 : ∏ i, D i ^ (v i).val ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hD0 i)
    have ht0 : t ≠ 0 := by
      rintro rfl
      rw [mul_zero, map_eq_zero_iff _ (algebraMap F L).injective] at ht
      exact hP0 ht
    refine ⟨algebraMap F L c / t, ?_⟩
    have h := congrArg (algebraMap F L) hc
    rw [map_mul, map_mul, ht] at h
    field_simp
    linear_combination h

end Statement2

section Statement3

variable {F : Type*} [Field F]

/-- `D 1, …, D j` are independent in `Fˣ / F^{×2}`. -/
def SqIndep (j : ℕ) (D : ℕ → F) : Prop :=
  ∀ v : Fin j → ZMod 2, IsSquare (∏ i : Fin j, D (i + 1) ^ (v i).val) → v = 0

/-- `D (j + 1) ∉ F^{×2} ⟨D 1, …, D j⟩`. -/
def NotInSqSpan (j : ℕ) (D : ℕ → F) : Prop :=
  ∀ v : Fin j → ZMod 2, ¬ IsSquare (D (j + 1) * ∏ i : Fin j, D (i + 1) ^ (v i).val)

theorem sqIndep_zero (D : ℕ → F) : SqIndep 0 D := fun _ _ => funext fun i => i.elim0

/-- **The induction step**: `D 1, …, D (j + 1)` are independent iff `D 1, …, D j` are and
`D (j + 1)` is not in the span of the earlier ones. -/
theorem sqIndep_succ (j : ℕ) (D : ℕ → F) :
    SqIndep (j + 1) D ↔ SqIndep j D ∧ NotInSqSpan j D := by
  have hsplit : ∀ v : Fin (j + 1) → ZMod 2, ∏ i : Fin (j + 1), D (i + 1) ^ (v i).val =
      (∏ i : Fin j, D (i + 1) ^ (v i.castSucc).val) * D (j + 1) ^ (v (Fin.last j)).val := by
    intro v
    rw [Fin.prod_univ_castSucc]
    simp
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  constructor
  · intro h
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have := h (Fin.snoc w 0) (by
        rw [hsplit]
        simpa using hw)
      funext i
      have := congrFun this i.castSucc
      simpa using this
    · have := h (Fin.snoc w 1) (by
        rw [hsplit]
        simp only [Fin.snoc_castSucc, Fin.snoc_last, ZMod.val_one, pow_one]
        rw [mul_comm]
        exact hw)
      have h1 := congrFun this (Fin.last j)
      simp at h1
  · rintro ⟨h1, h2⟩ v hv
    rw [hsplit] at hv
    rcases h01 (v (Fin.last j)) with hl | hl
    · rw [hl, ZMod.val_zero, pow_zero, mul_one] at hv
      have hw := h1 _ hv
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · rw [hl]; rfl
      · exact congrFun hw k
    · rw [hl, ZMod.val_one, pow_one, mul_comm] at hv
      exact absurd hv (h2 _)

/-- The numerical data of a quadratic tower of height `r` over `F` used in Corollary 6.1 (3):
`card j = |G_j|`, `relDim (j + 1) = dim R_{j+1}`, and the norms `D (j + 1) = N(δ_j)`.

* `card_succ`: the order formula `|G_{j+1}| = |G_j| 2 ^ (2 ^ j - dim R_{j+1})` (Section 6.1,
  `finrank_adjoin_range` and the tower law);
* `relDim_le`: `dim R_{j+1} ≤ 2 ^ j`;
* `maximal_iff`: `G_j = W_j` iff `|G_j| = 2 ^ (2 ^ j - 1)`, since `G_j ≤ W_j` and `card_wreathW`;
* `crit`: statements 1 and 2 at level `j + 1`: if `G_j = W_j` and `D 1, …, D j` are independent,
  then `R_{j+1} = 0` iff `D (j + 1) ∉ F^{×2} ⟨D 1, …, D j⟩` (`cor61_norm`, `cor61_level`). -/
structure TowerLevels (F : Type*) [Field F] (r : ℕ) where
  /-- `|G_j|` -/
  card : ℕ → ℕ
  /-- `dim R_{j}` -/
  relDim : ℕ → ℕ
  /-- `D_j` -/
  D : ℕ → F
  /-- `G_j = W_j` -/
  IsMaximal : ℕ → Prop
  card_zero : card 0 = 1
  card_succ : ∀ j < r, card (j + 1) = card j * 2 ^ (2 ^ j - relDim (j + 1))
  relDim_le : ∀ j < r, relDim (j + 1) ≤ 2 ^ j
  maximal_iff : ∀ j ≤ r, IsMaximal j ↔ card j = 2 ^ (2 ^ j - 1)
  crit : ∀ j < r, IsMaximal j → SqIndep j D → (relDim (j + 1) = 0 ↔ NotInSqSpan j D)

namespace TowerLevels

variable {r : ℕ} (T : TowerLevels F r)

/-- `|G_j| = 2 ^ a` with `a ≤ 2 ^ j - 1`, and `a = 2 ^ j - 1` iff `R_1 = ⋯ = R_j = 0`. -/
theorem card_eq_pow (j : ℕ) (hj : j ≤ r) :
    ∃ a, T.card j = 2 ^ a ∧ a + 1 ≤ 2 ^ j ∧ (a + 1 = 2 ^ j ↔ ∀ i < j, T.relDim (i + 1) = 0) := by
  induction j with
  | zero => exact ⟨0, T.card_zero, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha, hale, haeq⟩ := ih (by omega)
    have hd := T.relDim_le j (by omega)
    refine ⟨a + (2 ^ j - T.relDim (j + 1)), by rw [T.card_succ j (by omega), ha, pow_add], ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [pow_succ]
      constructor
      · intro h i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact (haeq.mp (by omega)) i hi
        · omega
      · intro h
        have h1 := haeq.mpr fun i hi => h i (by omega)
        have h2 := h j (by omega)
        omega

theorem maximal_iff_relDim (j : ℕ) (hj : j ≤ r) :
    T.IsMaximal j ↔ ∀ i < j, T.relDim (i + 1) = 0 := by
  obtain ⟨a, ha, hale, haeq⟩ := T.card_eq_pow j hj
  rw [T.maximal_iff j hj, ha, ← haeq]
  constructor
  · intro h
    have := Nat.pow_right_injective (le_refl 2) h
    omega
  · intro h
    rw [show 2 ^ j - 1 = a by omega]

end TowerLevels

/-- **Corollary 6.1, third statement.** `G_r = W_r` iff `D_1, …, D_r` are independent in
`Fˣ / F^{×2}`. -/
theorem cor61_maximal {r : ℕ} (T : TowerLevels F r) : T.IsMaximal r ↔ SqIndep r T.D := by
  suffices h : ∀ j ≤ r, (∀ i < j, T.relDim (i + 1) = 0) ↔ SqIndep j T.D by
    rw [T.maximal_iff_relDim r le_rfl]
    exact h r le_rfl
  intro j
  induction j with
  | zero => intro _; exact ⟨fun _ => sqIndep_zero _, fun _ i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    intro hj
    rw [sqIndep_succ]
    have ih' := ih (by omega)
    constructor
    · intro h
      have hlow : ∀ i < j, T.relDim (i + 1) = 0 := fun i hi => h i (by omega)
      have hind := ih'.mp hlow
      have hmax := (T.maximal_iff_relDim j (by omega)).mpr hlow
      exact ⟨hind, (T.crit j (by omega) hmax hind).mp (h j (by omega))⟩
    · rintro ⟨hind, hspan⟩ i hi
      have hlow := ih'.mpr hind
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hlow i hi
      · exact (T.crit i (by omega) ((T.maximal_iff_relDim i (by omega)).mpr hlow) hind).mpr hspan

/-- **Corollary 6.1** (plan item G.6–G.7, `cor61`): the three statements together. -/
theorem cor61 {r : ℕ} (T : TowerLevels F r) :
    (T.IsMaximal r ↔ SqIndep r T.D) ∧
      ∀ j < r, T.IsMaximal j → SqIndep j T.D → (T.relDim (j + 1) = 0 ↔ NotInSqSpan j T.D) :=
  ⟨cor61_maximal T, T.crit⟩

end Statement3

end GaloisGroups

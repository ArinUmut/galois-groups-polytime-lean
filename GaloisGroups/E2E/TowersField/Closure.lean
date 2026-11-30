import Mathlib
import GaloisGroups.E2E.TowersField.Labelling
import GaloisGroups.E2E.Towers.Stoll

/-!
# Galois closures of a quadratic tower and the level data (plan items G.1, G.2, G.6)

Let `T` be a quadratic tower of height `r` inside a field `L` that is finite and Galois over `ℚ`.

* `labL j`: the labelling of the embeddings `K_j →ₐ[F] L` by the leaves `𝔽₂^j` (`labEquiv` with
  `Ω = L`; the minimal polynomials split since `L` is normal).
* `wperm j : Gal(L/F) →* Perm 𝔽₂^j`, the action on the labels; its image lies in `W_j`
  (`wperm_mem_wreathW`, from `tower_gal_le_W`).
* `Lc j`: the Galois closure of `K_j` in `L` (Mathlib's `normalClosure`); the kernel of `wperm j` is
  `Gal(L/L_j)` (`ker_wperm`), so `|im wperm j| = [L_j : F] = |G_j|` (`card_range_wperm`).
* the conjugates `δ'_x = τ_x(δ_j) ∈ L_j` of `δ_j` indexed by the leaves, their relation module
  `R_{j+1}`, and the order formula `[L_{j+1} : F] = [L_j : F] 2^(2^j - dim R_{j+1})`
  (`finrank_Lc_succ`, from `tower_order`, after `L_{j+1} = L_j(√δ'_x : x)`).
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial GaloisGroups

namespace QTower

variable {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L] {r : ℕ} (T : QTower F L r)

theorem splits_of_normal [Normal F L] (j : ℕ) (x : T.K j) :
    ((minpoly F x).map (algebraMap F L)).Splits := by
  rw [← minpoly.algebraMap_eq (algebraMap (T.K j) L).injective x]
  exact Normal.splits inferInstance _

variable [Normal F L]

/-- The labelling of the embeddings of `K_j` into `L`. -/
noncomputable def labL {j : ℕ} (hj : j ≤ r) : (T.K j →ₐ[F] L) ≃ (Fin j → ZMod 2) :=
  T.labEquiv hj (T.splits_of_normal j)

theorem labL_apply {j : ℕ} (hj : j ≤ r) (τ : T.K j →ₐ[F] L) : T.labL hj τ = T.lab hj τ := rfl

/-- The action of `Gal(L/F)` on the labels of the embeddings of `K_j`. -/
noncomputable def wperm {j : ℕ} (hj : j ≤ r) : (L ≃ₐ[F] L) →* Equiv.Perm (Fin j → ZMod 2) :=
  (Equiv.permCongrHom (T.labL hj)).toMonoidHom.comp (MulAction.toPermHom _ _)

theorem wperm_apply {j : ℕ} (hj : j ≤ r) (g : L ≃ₐ[F] L) (x : Fin j → ZMod 2) :
    T.wperm hj g x = T.labL hj (g • (T.labL hj).symm x) := rfl

theorem wperm_labL {j : ℕ} (hj : j ≤ r) (g : L ≃ₐ[F] L) (τ : T.K j →ₐ[F] L) :
    T.wperm hj g (T.labL hj τ) = T.labL hj (g • τ) := by
  rw [wperm_apply, Equiv.symm_apply_apply]

/-- **The Galois group acts on the leaves through `W_j`** (`tower_gal_le_W`). -/
theorem wperm_mem_wreathW {j : ℕ} (hj : j ≤ r) (g : L ≃ₐ[F] L) : T.wperm hj g ∈ wreathW j := by
  have h := tower_gal_le_W (F := F) (L := L) (r := j) (fun i : Fin (j + 1) => T.K i)
    (fun i => towerField_mono T.s (by have := i.2; simp only [Fin.val_last]; omega)) (T.labL hj)
    (fun i τ τ' => T.agreeBelow_lab_iff hj (by have := i.2; omega) τ τ') g
  exact h

/-- The Galois closure `L_j` of `K_j` in `L`. -/
noncomputable abbrev Lc (j : ℕ) : IntermediateField F L := normalClosure F (T.K j) L

theorem fieldRange_le_Lc {j : ℕ} (τ : T.K j →ₐ[F] L) : τ.fieldRange ≤ T.Lc j :=
  AlgHom.fieldRange_le_normalClosure τ

theorem mem_Lc {j : ℕ} (τ : T.K j →ₐ[F] L) (x : T.K j) : τ x ∈ T.Lc j :=
  T.fieldRange_le_Lc τ ⟨x, rfl⟩

/-- `g` acts trivially on the embeddings of `K_j` iff it fixes `L_j`. -/
theorem smul_eq_self_iff {j : ℕ} (g : L ≃ₐ[F] L) :
    (∀ τ : T.K j →ₐ[F] L, g • τ = τ) ↔ ∀ y ∈ T.Lc j, g y = y := by
  constructor
  · intro hfix y hy
    have hle : T.Lc j ≤ fixedField (Subgroup.zpowers g) := by
      rw [Lc, normalClosure_def, iSup_le_iff]
      rintro τ _ ⟨x, rfl⟩
      rw [mem_fixedField_iff]
      intro f hf
      have hg : g ∈ MulAction.stabilizer (L ≃ₐ[F] L) (τ x) :=
        congrArg (fun φ : T.K j →ₐ[F] L => φ x) (hfix τ)
      exact (Subgroup.zpowers_le.2 hg) hf
    exact (mem_fixedField_iff _ _).1 (hle hy) g (Subgroup.mem_zpowers g)
  · intro h τ
    ext x
    exact h _ (T.mem_Lc τ x)

theorem ker_wperm {j : ℕ} (hj : j ≤ r) : (T.wperm hj).ker = (T.Lc j).fixingSubgroup := by
  ext g
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h
    apply (T.smul_eq_self_iff g).1
    intro τ
    apply (T.labL hj).injective
    rw [← wperm_labL, h]
    rfl
  · intro h
    have h' := (T.smul_eq_self_iff g).2 h
    ext x
    rw [wperm_apply, h']
    simp

variable [FiniteDimensional F L] [IsGalois F L]

/-- **`|im (Gal(L/F) → W_j)| = [L_j : F]`.** -/
theorem card_range_wperm {j : ℕ} (hj : j ≤ r) :
    Nat.card (T.wperm hj).range = Module.finrank F (T.Lc j) := by
  rw [← Subgroup.index_ker, T.ker_wperm hj]
  have h1 := IsGalois.card_fixingSubgroup_eq_finrank (T.Lc j)
  have h2 := (T.Lc j).fixingSubgroup.card_mul_index
  rw [h1, IsGalois.card_aut_eq_finrank, ← Module.finrank_mul_finrank F (T.Lc j) L] at h2
  have hpos : 0 < Module.finrank (T.Lc j) L := Module.finrank_pos
  rw [mul_comm (Module.finrank F (T.Lc j))] at h2
  exact (Nat.eq_of_mul_eq_mul_left hpos h2)

theorem range_wperm_le {j : ℕ} (hj : j ≤ r) : (T.wperm hj).range ≤ wreathW j := by
  rintro _ ⟨g, rfl⟩
  exact T.wperm_mem_wreathW hj g

/-- `[L_j : F]` is a power of `2`, at most `2^(2^j - 1)`. -/
theorem finrank_Lc_dvd {j : ℕ} (hj : j ≤ r) :
    Module.finrank F (T.Lc j) ∣ 2 ^ (2 ^ j - 1) := by
  rw [← T.card_range_wperm hj, ← card_wreathW]
  exact Subgroup.card_dvd_of_le (T.range_wperm_le hj)

/-! ### Extensions of embeddings -/

/-- Every embedding of `K_i` extends to `K_j` (`i ≤ j ≤ r`). -/
theorem exists_res_eq {i j : ℕ} (hij : i ≤ j) (hj : j ≤ r) (ρ : T.K i →ₐ[F] L) :
    ∃ τ : T.K j →ₐ[F] L, T.res hij τ = ρ := by
  refine ⟨(T.labL hj).symm
    (fun l => if h : (l : ℕ) < i then T.labL (hij.trans hj) ρ ⟨l, h⟩ else 0), ?_⟩
  apply (T.labL (hij.trans hj)).injective
  funext l
  rw [labL_apply, T.lab_res hij hj, ← labL_apply, Equiv.apply_symm_apply]
  simp only [Fin.coe_castLE, l.2, dite_true]

theorem Lc_mono {i j : ℕ} (hij : i ≤ j) : T.Lc i ≤ T.Lc j :=
  normalClosure_mono _ _ (towerField_mono T.s hij)

/-- A field range is contained in `M` as soon as the generators are mapped into `M`. -/
theorem fieldRange_le_of_gen {E' : Type*} [Field E'] [Algebra F E'] {X : Set E'}
    {S : IntermediateField F E'} (hS : S = adjoin F X)
    (φ : S →ₐ[F] L) (M : IntermediateField F L)
    (h : ∀ x (hx : x ∈ X), φ ⟨x, hS.ge (subset_adjoin F X hx)⟩ ∈ M) : φ.fieldRange ≤ M := by
  subst hS
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  show φ ⟨y, hy⟩ ∈ M
  induction hy using adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap q =>
    have : φ ⟨algebraMap F E' q, IntermediateField.algebraMap_mem _ q⟩ = algebraMap F L q := φ.commutes q
    rw [this]; exact IntermediateField.algebraMap_mem M q
  | add x y hx hy ihx ihy =>
    have : φ ⟨x + y, add_mem hx hy⟩ = φ ⟨x, hx⟩ + φ ⟨y, hy⟩ := by
      rw [← map_add]; rfl
    rw [this]; exact add_mem ihx ihy
  | inv x hx ih =>
    have : φ ⟨x⁻¹, inv_mem hx⟩ = (φ ⟨x, hx⟩)⁻¹ := by
      rw [← map_inv₀]; rfl
    rw [this]; exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    have : φ ⟨x * y, mul_mem hx hy⟩ = φ ⟨x, hx⟩ * φ ⟨y, hy⟩ := by
      rw [← map_mul]; rfl
    rw [this]; exact mul_mem ihx ihy

/-! ### The conjugates of `δ_j` and the order formula -/

theorem two_ne_zero_of_algebra (F' L' : Type*) [Field F'] [CharZero F'] [Field L'] [Algebra F' L'] :
    (2 : L') ≠ 0 := by
  rw [← map_ofNat (algebraMap F' L') 2]
  exact (_root_.map_ne_zero _).2 two_ne_zero

theorem two_ne_zero' (_ : QTower F L r) : (2 : L) ≠ 0 := by
  have _x : (2 : L) ≠ 0 := two_ne_zero_of_algebra F L
  exact _x
  /-
-/

theorem s_ne_zero (j : ℕ) (hj : j < r) : T.s j ≠ 0 := fun h =>
  T.not_mem j hj (h ▸ zero_mem _)

theorem δ_ne_zero (j : ℕ) (hj : j < r) : T.δ j hj ≠ 0 := by
  intro h
  have : T.s j ^ 2 = 0 := congrArg Subtype.val h
  exact T.s_ne_zero j hj (pow_eq_zero_iff two_ne_zero |>.1 this)

/-- The conjugates `δ'_x = τ_x(δ_j) ∈ L_j`, indexed by the leaves `x ∈ 𝔽₂^j`. -/
noncomputable def conj (j : ℕ) (hj : j < r) (x : Fin j → ZMod 2) : T.Lc j :=
  ⟨(T.labL hj.le).symm x (T.δ j hj), T.mem_Lc _ _⟩

theorem conj_ne_zero (j : ℕ) (hj : j < r) (x : Fin j → ZMod 2) : T.conj j hj x ≠ 0 := by
  intro h
  have h' : (T.labL hj.le).symm x (T.δ j hj) = 0 := congrArg Subtype.val h
  exact T.δ_ne_zero j hj ((map_eq_zero_iff _ ((T.labL hj.le).symm x).injective).1 h')

/-- The relation module `R_{j+1}` of the conjugates of `δ_j` over `L_j`. -/
noncomputable def relMod (j : ℕ) (hj : j < r) : Submodule (ZMod 2) ((Fin j → ZMod 2) → ZMod 2) :=
  relationModule (T.conj j hj) (T.conj_ne_zero j hj)

/-- The `0`-child of the embedding labelled `x`. -/
noncomputable def child (j : ℕ) (hj : j < r) (x : Fin j → ZMod 2) : T.K (j + 1) →ₐ[F] L :=
  (T.labL (Nat.succ_le_of_lt hj)).symm (Fin.snoc x 0)

theorem res_child (j : ℕ) (hj : j < r) (x : Fin j → ZMod 2) :
    T.res (Nat.le_succ j) (T.child j hj x) = (T.labL hj.le).symm x := by
  apply (T.labL hj.le).injective
  rw [Equiv.apply_symm_apply]
  funext l
  rw [labL_apply, T.lab_res (Nat.le_succ j) (Nat.succ_le_of_lt hj), ← labL_apply, child,
    Equiv.apply_symm_apply]
  have : (Fin.castLE (Nat.le_succ j) l : Fin (j + 1)) = Fin.castSucc l := Fin.ext rfl
  rw [this, Fin.snoc_castSucc]

/-- A square root `√δ'_x ∈ L`: the image of `s_j` under the `0`-child of `τ_x`. -/
noncomputable def sqrtConj (j : ℕ) (hj : j < r) (x : Fin j → ZMod 2) : L :=
  T.child j hj x (T.gen (Nat.lt_succ_self j))

theorem sqrtConj_sq (j : ℕ) (hj : j < r) (x : Fin j → ZMod 2) :
    T.sqrtConj j hj x ^ 2 = algebraMap (T.Lc j) L (T.conj j hj x) := by
  rw [sqrtConj, T.sq_gen (Nat.lt_succ_self j) hj, res_child]
  rfl

theorem sqrtConj_mem (j : ℕ) (hj : j < r) (x : Fin j → ZMod 2) :
    T.sqrtConj j hj x ∈ T.Lc (j + 1) :=
  T.mem_Lc _ _

/-- **`L_{j+1} = L_j(√δ'_x : x ∈ 𝔽₂^j)`.** -/
theorem Lc_succ_eq (j : ℕ) (hj : j < r) :
    (adjoin (T.Lc j) (Set.range (T.sqrtConj j hj))).restrictScalars F = T.Lc (j + 1) := by
  rw [restrictScalars_adjoin]
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro y (hy | ⟨x, rfl⟩)
    · exact T.Lc_mono (Nat.le_succ j) hy
    · exact T.sqrtConj_mem j hj x
  · rw [Lc, normalClosure_def, iSup_le_iff]
    intro σ
    apply fieldRange_le_of_gen (X := T.s '' Set.Iio (j + 1)) rfl σ
    rintro _ ⟨l, hl, rfl⟩
    have hl' : l < j + 1 := hl
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with hlj | rfl
    · -- `σ(s_l) = (σ|K_j)(s_l) ∈ L_j`
      apply subset_adjoin
      left
      exact T.mem_Lc (T.res (Nat.le_succ _) σ) (T.gen hlj)
    · -- `σ(s_j) = ± √δ'_x` with `x` the label of `σ|K_j`
      set x := T.labL hj.le (T.res (Nat.le_succ _) σ)
      have h1 : σ (T.gen (Nat.lt_succ_self l)) ^ 2 = T.sqrtConj l hj x ^ 2 := by
        rw [T.sq_gen (Nat.lt_succ_self l) hj, sqrtConj_sq]
        change _ = (T.labL hj.le).symm x (T.δ l hj)
        rw [Equiv.symm_apply_apply]
      have hmem : T.sqrtConj l hj x ∈ adjoin F (↑(T.Lc l) ∪ Set.range (T.sqrtConj l hj)) :=
        subset_adjoin _ _ (Or.inr ⟨x, rfl⟩)
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
      · exact h ▸ hmem
      · exact h ▸ neg_mem hmem

/-- **The order formula** `[L_{j+1} : F] = [L_j : F] · 2^(2^j - dim R_{j+1})` (plan G.2). -/
theorem finrank_Lc_succ (j : ℕ) (hj : j < r) :
    Module.finrank F (T.Lc (j + 1)) =
      Module.finrank F (T.Lc j) * 2 ^ (2 ^ j - Module.finrank (ZMod 2) (T.relMod j hj)) := by
  have h := tower_order (F := F) (K := T.Lc j) (E := L) (T.conj j hj) (T.conj_ne_zero j hj)
    (T.sqrtConj j hj) (T.sqrtConj_sq j hj) (two_ne_zero' T)
  rw [← T.Lc_succ_eq j hj]
  exact h

end QTower

end GaloisGroups.E2E.TowersField

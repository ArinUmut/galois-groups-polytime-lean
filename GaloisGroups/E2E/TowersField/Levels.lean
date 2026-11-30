import Mathlib
import GaloisGroups.E2E.TowersField.Closure

/-!
# The level data of a concrete quadratic tower and Corollary 6.1 (plan items G.1, G.2, G.6)

For a quadratic tower `T` of height `r` inside `L`, finite and Galois over `ℚ`:

* `exists_smul_eq`: `Gal(L/F)` is transitive on the embeddings of each `K_j`;
* `galLcEquiv`: `Gal(L_j/F) ≃* im (Gal(L/F) → W_j)`, compatible with the action on the leaves;
* `conj_equivariant`: `h(δ'_x) = δ'_{h·x}` for `h ∈ Gal(L_j/F)`;
* `prod_conj`: `∏_x δ'_x = N_{K_j/F}(δ_j) = D_{j+1}`;
* `levels`: the `TowerLevels` structure of the towers package, with `card j = [L_j : F] = |G_j|`,
  `relDim (j+1) = dim R_{j+1}`, `D (j+1) = N(δ_j)` and `IsMaximal j` meaning that the image of
  `Gal(L/F)` in `W_j` is all of `W_j`;
* `cor61_tower`: Corollary 6.1 for the tower (from `cor61`).
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial GaloisGroups

namespace QTower

variable {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L] {r : ℕ} (T : QTower F L r)
  [Normal F L] [FiniteDimensional F L] [IsGalois F L]

/-- **Transitivity**: two embeddings of `K_j` into the normal field `L` differ by an automorphism
of `L`. -/
theorem exists_smul_eq {j : ℕ} (τ τ' : T.K j →ₐ[F] L) : ∃ g : L ≃ₐ[F] L, g • τ = τ' := by
  let φ : τ.fieldRange →ₐ[F] L := τ'.comp (AlgEquiv.ofInjectiveField τ).symm.toAlgHom
  refine ⟨AlgEquiv.ofBijective (φ.liftNormal L) (AlgHom.bijective _), ?_⟩
  ext x
  rw [embeddingAction_smul_apply]
  have h := AlgHom.liftNormal_commutes φ L (⟨τ x, ⟨x, rfl⟩⟩ : τ.fieldRange)
  rw [Algebra.algebraMap_self, RingHom.id_apply] at h
  change (φ.liftNormal L) (τ x) = τ' x
  rw [show (τ x : L) = algebraMap τ.fieldRange L ⟨τ x, ⟨x, rfl⟩⟩ from rfl, h]
  change τ' ((AlgEquiv.ofInjectiveField τ).symm ⟨τ x, _⟩) = τ' x
  congr 1
  apply (AlgEquiv.ofInjectiveField τ).injective
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem wperm_transitive {j : ℕ} (hj : j ≤ r) (x y : Fin j → ZMod 2) :
    ∃ g : L ≃ₐ[F] L, T.wperm hj g x = y := by
  obtain ⟨g, hg⟩ := T.exists_smul_eq ((T.labL hj).symm x) ((T.labL hj).symm y)
  exact ⟨g, by rw [wperm_apply, hg, Equiv.apply_symm_apply]⟩

/-! ### `Gal(L_j/F)` and its action on the leaves -/

theorem ker_restrict_eq_ker_wperm {j : ℕ} (hj : j ≤ r) :
    (AlgEquiv.restrictNormalHom (F := F) (K₁ := L) (T.Lc j)).ker = (T.wperm hj).ker := by
  rw [IntermediateField.restrictNormalHom_ker, T.ker_wperm hj]

/-- `Gal(L_j/F) ≃* im (Gal(L/F) → Perm 𝔽₂^j)`. -/
noncomputable def galLcEquiv {j : ℕ} (hj : j ≤ r) :
    (T.Lc j ≃ₐ[F] T.Lc j) ≃* (T.wperm hj).range :=
  (QuotientGroup.quotientKerEquivOfSurjective _
      (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := T.Lc j) L)).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (T.ker_restrict_eq_ker_wperm hj)).trans
      (QuotientGroup.quotientKerEquivRange (T.wperm hj)))

theorem galLcEquiv_restrict {j : ℕ} (hj : j ≤ r) (g : L ≃ₐ[F] L) :
    (T.galLcEquiv hj (AlgEquiv.restrictNormalHom (T.Lc j) g) : Equiv.Perm (Fin j → ZMod 2)) =
      T.wperm hj g := by
  have h1 : (QuotientGroup.quotientKerEquivOfSurjective _
      (AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := T.Lc j) L)).symm
        (AlgEquiv.restrictNormalHom (T.Lc j) g) = (g : _ ⧸ _) := by
    apply (QuotientGroup.quotientKerEquivOfSurjective _ _).injective
    rw [MulEquiv.apply_symm_apply]
    rfl
  simp only [galLcEquiv, MulEquiv.trans_apply, h1]
  rfl

/-- The action of `Gal(L_j/F)` on the leaves `𝔽₂^j`. -/
noncomputable def lcAction {j : ℕ} (hj : j ≤ r) :
    MulAction (T.Lc j ≃ₐ[F] T.Lc j) (Fin j → ZMod 2) :=
  MulAction.compHom _ ((T.wperm hj).range.subtype.comp (T.galLcEquiv hj).toMonoidHom)

theorem lcAction_smul {j : ℕ} (hj : j ≤ r) (h : T.Lc j ≃ₐ[F] T.Lc j) (x : Fin j → ZMod 2) :
    (T.lcAction hj).smul h x = (T.galLcEquiv hj h : Equiv.Perm (Fin j → ZMod 2)) x := rfl

/-- Restriction to `L_j` acts on the conjugates as the automorphism itself. -/
theorem restrict_conj (j : ℕ) (hj : j < r) (g : L ≃ₐ[F] L) (x : Fin j → ZMod 2) :
    AlgEquiv.restrictNormalHom (T.Lc j) g (T.conj j hj x) = T.conj j hj (T.wperm hj.le g x) := by
  apply Subtype.val_injective
  have h1 : ((AlgEquiv.restrictNormalHom (T.Lc j) g (T.conj j hj x) : T.Lc j) : L) =
      g (T.conj j hj x : L) := AlgEquiv.restrictNormal_commutes g (T.Lc j) (T.conj j hj x)
  rw [h1]
  change g ((T.labL hj.le).symm x (T.δ j hj)) = (T.labL hj.le).symm (T.wperm hj.le g x) (T.δ j hj)
  rw [wperm_apply, Equiv.symm_apply_apply]
  rfl

/-- **Equivariance of the conjugates** under `Gal(L_j/F)`. -/
theorem conj_equivariant (j : ℕ) (hj : j < r) (h : T.Lc j ≃ₐ[F] T.Lc j) (x : Fin j → ZMod 2) :
    h (T.conj j hj x) = T.conj j hj ((T.lcAction hj.le).smul h x) := by
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := T.Lc j) L h
  rw [lcAction_smul, galLcEquiv_restrict]
  exact T.restrict_conj j hj g x

theorem lcAction_transitive {j : ℕ} (hj : j ≤ r) (x y : Fin j → ZMod 2) :
    ∃ h : T.Lc j ≃ₐ[F] T.Lc j, (T.lcAction hj).smul h x = y := by
  obtain ⟨g, hg⟩ := T.wperm_transitive hj x y
  exact ⟨AlgEquiv.restrictNormalHom (T.Lc j) g, by rw [lcAction_smul, galLcEquiv_restrict, hg]⟩

theorem card_galLc {j : ℕ} (hj : j ≤ r) :
    Nat.card (T.Lc j ≃ₐ[F] T.Lc j) = Module.finrank F (T.Lc j) := by
  rw [Nat.card_congr (T.galLcEquiv hj).toEquiv, T.card_range_wperm hj]

theorem isPGroup_galLc {j : ℕ} (hj : j ≤ r) : IsPGroup 2 (T.Lc j ≃ₐ[F] T.Lc j) := by
  obtain ⟨a, -, ha⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 (T.finrank_Lc_dvd hj)
  exact IsPGroup.of_card (by rw [T.card_galLc hj, ha])

/-! ### The norms `D_{j+1} = N(δ_j)` -/

/-- The product of the conjugates of `x ∈ K_j` over the embeddings into `L` is `N_{K_j/F}(x)`. -/
theorem norm_eq_prod_emb {j : ℕ} (hj : j ≤ r) (x : T.K j) [Fintype (T.K j →ₐ[F] L)] :
    algebraMap F L (Algebra.norm F x) = ∏ τ : T.K j →ₐ[F] L, τ x := by
  let E := AlgebraicClosure L
  let ι : L →ₐ[F] E := IsScalarTower.toAlgHom F L E
  have hinj : Function.Injective ι := ι.injective
  apply hinj
  rw [map_prod]
  have h := Algebra.norm_eq_prod_embeddings F E x
  rw [show ι (algebraMap F L (Algebra.norm F x)) = algebraMap F E (Algebra.norm F x) from
    ι.commutes _, h]
  -- the embeddings into `E` are the embeddings into `L` followed by `ι`
  have hcard : Fintype.card (T.K j →ₐ[F] L) = Fintype.card (T.K j →ₐ[F] E) := by
    rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, T.card_emb hj (T.splits_of_normal j),
      T.card_emb hj (fun _ => IsAlgClosed.splits _)]
  have hbij : Function.Bijective (fun τ : T.K j →ₐ[F] L => ι.comp τ) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun τ τ' h => ?_, hcard⟩
    ext y
    exact hinj (congrArg (fun φ : T.K j →ₐ[F] E => φ y) h)
  exact (Fintype.prod_bijective _ hbij _ _ fun τ => rfl).symm

/-- `D_{j+1} = N_{K_j/F}(δ_j)`. -/
noncomputable def normD (j : ℕ) (hj : j < r) : F := Algebra.norm F (T.δ j hj)

theorem normD_ne_zero (j : ℕ) (hj : j < r) : T.normD j hj ≠ 0 :=
  (Algebra.norm_ne_zero_iff).2 (T.δ_ne_zero j hj)

/-- **`∏_x δ'_x = D_{j+1}`** in `L_j`. -/
theorem prod_conj (j : ℕ) (hj : j < r) :
    ∏ x, T.conj j hj x = algebraMap F (T.Lc j) (T.normD j hj) := by
  classical
  letI : Fintype (T.K j →ₐ[F] L) := Fintype.ofEquiv _ (T.labL hj.le).symm
  apply Subtype.val_injective
  rw [IntermediateField.coe_prod]
  change _ = algebraMap F L (T.normD j hj)
  rw [normD, T.norm_eq_prod_emb hj.le]
  exact Fintype.prod_equiv (T.labL hj.le).symm _ _ fun x => rfl

/-- `D_{i+1}` is a square in `L_j` for `i < j`. -/
theorem isSquare_normD {i j : ℕ} (hij : i < j) (hj : j < r) :
    IsSquare (algebraMap F (T.Lc j) (T.normD i (hij.trans hj))) := by
  have hi : i < r := hij.trans hj
  have hmem : ∀ x, T.sqrtConj i hi x ∈ T.Lc j := fun x =>
    T.Lc_mono (Nat.succ_le_of_lt hij) (T.sqrtConj_mem i hi x)
  refine ⟨∏ x, ⟨T.sqrtConj i hi x, hmem x⟩, ?_⟩
  apply Subtype.val_injective
  rw [IntermediateField.coe_mul, IntermediateField.coe_prod]
  change algebraMap F L (T.normD i hi) = _
  have h := congrArg Subtype.val (T.prod_conj i hi)
  rw [IntermediateField.coe_prod] at h
  change _ = algebraMap F L (T.normD i hi) at h
  rw [← h, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← sq, T.sqrtConj_sq]
  rfl

/-! ### The level data -/

/-- `G_j = W_j`: the image of `Gal(L/F)` in `Perm 𝔽₂^j` is `W_j`. -/
def IsMaximalLevel (j : ℕ) : Prop := ∃ h : j ≤ r, (T.wperm h).range = wreathW j

/-- `D_j` with `D_{j+1} = N(δ_j)` (and `D_0 = 1`, unused). -/
noncomputable def Dseq : ℕ → F
  | 0 => 1
  | j + 1 => if h : j < r then T.normD j h else 1

/-- `dim R_j` (and `0` for `j = 0` or `j > r`). -/
noncomputable def relDimSeq : ℕ → ℕ
  | 0 => 0
  | j + 1 => if h : j < r then Module.finrank (ZMod 2) (T.relMod j h) else 0

theorem Dseq_succ {j : ℕ} (hj : j < r) : T.Dseq (j + 1) = T.normD j hj := by
  simp [Dseq, hj]

theorem relDimSeq_succ {j : ℕ} (hj : j < r) :
    T.relDimSeq (j + 1) = Module.finrank (ZMod 2) (T.relMod j hj) := by
  simp [relDimSeq, hj]

theorem finrank_Lc_zero : Module.finrank F (T.Lc 0) = 1 := by
  have := T.finrank_Lc_dvd (Nat.zero_le r)
  simpa using this

theorem isMaximalLevel_iff {j : ℕ} (hj : j ≤ r) :
    T.IsMaximalLevel j ↔ Module.finrank F (T.Lc j) = 2 ^ (2 ^ j - 1) := by
  constructor
  · rintro ⟨h, hW⟩
    rw [← T.card_range_wperm h, hW, card_wreathW]
  · intro hc
    refine ⟨hj, Subgroup.eq_of_le_of_card_ge (T.range_wperm_le hj) ?_⟩
    rw [card_wreathW, T.card_range_wperm hj, hc]

/-- `Gal(L_j/F) ≃* W_j` when `G_j = W_j`. -/
noncomputable def galLcEquivW {j : ℕ} (hj : j ≤ r) (hW : (T.wperm hj).range = wreathW j) :
    (T.Lc j ≃ₐ[F] T.Lc j) ≃* wreathW j :=
  (T.galLcEquiv hj).trans (MulEquiv.subgroupCongr hW)

theorem relMod_eq_bot_iff (j : ℕ) (hj : j < r) :
    T.relMod j hj = ⊥ ↔ ¬ IsSquare (algebraMap F (T.Lc j) (T.normD j hj)) := by
  letI := T.lcAction hj.le
  haveI : MulAction.IsPretransitive (T.Lc j ≃ₐ[F] T.Lc j) (Fin j → ZMod 2) :=
    ⟨fun x y => T.lcAction_transitive hj.le x y⟩
  have h := relationModule_ne_bot_iff (T.conj j hj) (T.isPGroup_galLc hj.le) (T.conj_ne_zero j hj)
    (fun g x => T.conj_equivariant j hj g x)
  rw [relMod, ← T.prod_conj j hj, ← h, not_not]

/-- **Statements 1–2 of Corollary 6.1 at level `j + 1`.** -/
theorem crit_level (j : ℕ) (hj : j < r) (hmax : T.IsMaximalLevel j) (hind : SqIndep j T.Dseq) :
    T.relDimSeq (j + 1) = 0 ↔ NotInSqSpan j T.Dseq := by
  obtain ⟨hjr, hW⟩ := hmax
  rw [T.relDimSeq_succ hj, Submodule.finrank_eq_zero, T.relMod_eq_bot_iff j hj]
  have hD0 : ∀ i : Fin j, T.Dseq (i + 1) ≠ 0 := fun i => by
    rw [T.Dseq_succ (by omega)]; exact T.normD_ne_zero _ _
  have hDL : ∀ i : Fin j, IsSquare (algebraMap F (T.Lc j) (T.Dseq (i + 1))) := fun i => by
    rw [T.Dseq_succ (by omega)]; exact T.isSquare_normD i.2 hj
  have hind' : relationModule (fun i : Fin j => T.Dseq (i + 1)) hD0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact hind v hv
  have h2 : (2 : T.Lc j) ≠ 0 := two_ne_zero
  have key := cor61_level (F := F) (L := T.Lc j) h2 (T.galLcEquivW hjr hW)
    (fun i : Fin j => T.Dseq (i + 1)) hD0 hDL hind' (d := T.normD j hj) (T.normD_ne_zero j hj)
  rw [key, NotInSqSpan, T.Dseq_succ hj]
  push_neg
  rfl

/-- **The level data of the tower** (the structure `TowerLevels` of the towers package), derived
from the fields: `card j = [L_j : F] = |G_j|`, `relDim (j+1) = dim R_{j+1}`,
`D (j+1) = N_{K_j/F}(δ_j)`, `IsMaximal j ⇔ G_j = W_j`. -/
noncomputable def levels : TowerLevels F r where
  card j := Module.finrank F (T.Lc j)
  relDim := T.relDimSeq
  D := T.Dseq
  IsMaximal := T.IsMaximalLevel
  card_zero := T.finrank_Lc_zero
  card_succ j hj := by rw [T.relDimSeq_succ hj]; exact T.finrank_Lc_succ j hj
  relDim_le j hj := by
    rw [T.relDimSeq_succ hj]
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  maximal_iff j hj := T.isMaximalLevel_iff hj
  crit j hj hmax hind := T.crit_level j hj hmax hind

/-- **Corollary 6.1 for the tower.** `G_r = W_r` iff `D_1, …, D_r` are independent in
`F^× / F^{×2}`; and at each level, under `G_j = W_j` and independence of `D_1, …, D_j`,
`R_{j+1} = 0` iff `D_{j+1} ∉ F^{×2} ⟨D_1, …, D_j⟩`. -/
theorem cor61_tower :
    (T.IsMaximalLevel r ↔ SqIndep r T.Dseq) ∧
      ∀ j < r, T.IsMaximalLevel j → SqIndep j T.Dseq →
        (T.relDimSeq (j + 1) = 0 ↔ NotInSqSpan j T.Dseq) :=
  cor61 T.levels

end QTower

end GaloisGroups.E2E.TowersField

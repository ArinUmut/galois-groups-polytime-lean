import GaloisGroups.E2E.Towers.Kummer2
import GaloisGroups.E2E.Towers.Wreath
import GaloisGroups.TowerOrder

/-!
# Theorem 6.2 (b), and the time-independent parts of Theorem 6.2 (c)

The leaves of level `r - 1` are `x : Fin n → ZMod 2` (`n = r - 1` in the paper's numbering), and
`δ x ∈ L = L_{r-1}` are the conjugates of `δ_{r-1}`. Let `b_S` be the monomial of index `j`, i.e.
`bIdx S + 1 = j`, and `γ_S = ∏_{x : b_S(x) = 1} δ x = ∏_x δ x ^ b_S(x)` (`gammaS`).

* `thm62b_reduction`: if `V_{j-1} ⊆ R`, then `V_j ⊆ R` iff `γ_S ∈ L^{×2}`.
* `mem_of_bIdx_lt_two_pow`: if `j ≤ 2^k` then `S ⊆ {0, …, k - 1}`, so `b_S` depends only on the top
  `k` levels.
* `gammaS_smul_of_stab`: `γ_S` is fixed by every element of the stabilizer of `b_S`; in the Galois
  setting `gammaS_mem_fixedField`: `γ_S ∈ F_S`, the fixed field of the stabilizer `H_S`.
* `thm62b_kummer`: `Θ_S / F_S^{×2} ≃* Hom(H_S, {±1})`, with `Θ_S = F_S^× ∩ L^{×2}`; so the number
  of generators of `Θ_S` modulo `F_S^{×2}` is `t_S = dim Hom(H_S, 𝔽₂)`.
* `thm62c_mem_iff`: if `R = V_{j*}`, the test for the monomial of index `d + 1` succeeds iff
  `d < j*`; so the iteration of (b) for `j = 2, 3, …` stops exactly at `j = j* + 1`.
* `thm62c_two_pow_lt`, `thm62c_tS_bound`: with `k = ⌈log₂ j⌉`, `2^k < 2j`; and if `j ≤ C r + 1`,
  then `2^k + (|S| + 1)(r - 1 - k) ≤ 2 C r + 2 + (log₂(2 C r + 2) + 1) r`.
-/

namespace GaloisGroups

open Module

variable {n : ℕ}

/-! ### The layer test -/

section Layer

variable {K : Type*} [Field K]

/-- `γ_S = ∏_x δ x ^ b_S(x)`, the product of the `δ x` over the support of `b_S`. -/
def gammaS (δ : (Fin n → ZMod 2) → K) (S : Finset (Fin n)) : K :=
  ∏ x, δ x ^ (bmono S x).val

theorem bmono_mem_relationModule_iff (δ : (Fin n → ZMod 2) → K) (hδ : ∀ x, δ x ≠ 0)
    (S : Finset (Fin n)) : bmono S ∈ relationModule δ hδ ↔ IsSquare (gammaS δ S) :=
  mem_relationModule δ hδ _

/-- **Theorem 6.2 (b), reduction.** If `V_d ⊆ R` and `b_S` is the monomial of index `d + 1`, then
`V_{d+1} ⊆ R` iff `γ_S` is a square in `L`. -/
theorem thm62b_reduction (δ : (Fin n → ZMod 2) → K) (hδ : ∀ x, δ x ≠ 0) {S : Finset (Fin n)}
    {d : ℕ} (hS : bIdx S = d) (hV : Vspan n d ≤ relationModule δ hδ) :
    Vspan n (d + 1) ≤ relationModule δ hδ ↔ IsSquare (gammaS δ S) := by
  rw [Vspan_succ hS, sup_le_iff, Submodule.span_singleton_le_iff_mem,
    bmono_mem_relationModule_iff]
  exact ⟨fun h => h.2, fun h => ⟨hV, h⟩⟩

/-- If the index of `b_S` is at most `2 ^ k`, then `S ⊆ {0, …, k - 1}`. -/
theorem mem_of_bIdx_lt_two_pow {S : Finset (Fin n)} {k : ℕ} (hS : bIdx S < 2 ^ k) :
    ∀ l ∈ S, (l : ℕ) < k := by
  intro l hl
  by_contra h
  push Not at h
  have h1 : 2 ^ (l : ℕ) ≤ bIdx S := Finset.single_le_sum (f := fun i : Fin n => 2 ^ (i : ℕ))
    (fun _ _ => Nat.zero_le _) hl
  have h2 : 2 ^ k ≤ 2 ^ (l : ℕ) := Nat.pow_le_pow_right (by norm_num) h
  omega

/-- `γ_S` is fixed by every element that stabilizes `b_S`. -/
theorem gammaS_smul_of_stab {G : Type*} [Group G] [MulSemiringAction G K]
    [MulAction G (Fin n → ZMod 2)] (δ : (Fin n → ZMod 2) → K)
    (hequiv : ∀ (g : G) x, g • δ x = δ (g • x)) (S : Finset (Fin n)) (g : G)
    (hg : ∀ x, bmono S (g • x) = bmono S x) : g • gammaS δ S = gammaS δ S := by
  rw [gammaS, Finset.smul_prod']
  have h : ∀ x, g • (δ x ^ (bmono S x).val) = δ (g • x) ^ (bmono S (g • x)).val := fun x => by
    rw [smul_pow', hequiv, hg]
  rw [Finset.prod_congr rfl fun x _ => h x]
  exact Equiv.prod_comp (MulAction.toPerm g : Equiv.Perm (Fin n → ZMod 2))
    (fun y => δ y ^ (bmono S y).val)

end Layer

/-! ### The Galois setting -/

section Galois

variable {F L : Type*} [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  [MulAction (L ≃ₐ[F] L) (Fin n → ZMod 2)]

/-- The stabilizer `H_S` of `b_S` in `Gal(L/F)`. -/
def stabS (S : Finset (Fin n)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {g | ∀ x, bmono S (g • x) = bmono S x}
  one_mem' := fun x => by rw [one_smul]
  mul_mem' := fun {g h} hg hh x => by rw [mul_smul, hg, hh]
  inv_mem' := fun {g} hg x => by
    have := hg (g⁻¹ • x)
    rw [smul_inv_smul] at this
    exact this.symm

/-- `F_S`, the fixed field of `H_S`. -/
abbrev fieldS (S : Finset (Fin n)) : IntermediateField F L :=
  IntermediateField.fixedField (stabS (F := F) (L := L) S)

omit [FiniteDimensional F L] [IsGalois F L] in
/-- **γ_S ∈ F_S.** -/
theorem gammaS_mem_fixedField (δ : (Fin n → ZMod 2) → L)
    (hequiv : ∀ (g : L ≃ₐ[F] L) x, g (δ x) = δ (g • x)) (S : Finset (Fin n)) :
    gammaS δ S ∈ fieldS (F := F) (L := L) S := by
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  exact gammaS_smul_of_stab δ (fun g x => by rw [AlgEquiv.smul_def]; exact hequiv g x) S g hg

/-- `Gal(L/F_S) ≃* H_S`. -/
noncomputable def galFieldSEquiv (S : Finset (Fin n)) :
    (L ≃ₐ[fieldS (F := F) (L := L) S] L) ≃* stabS (F := F) (L := L) S :=
  (IntermediateField.fixingSubgroupEquiv (fieldS (F := F) (L := L) S)).symm.trans
    (MulEquiv.subgroupCongr (IntermediateField.fixingSubgroup_fixedField _))

/-- **Theorem 6.2 (b), Kummer step** (plan item G.10): `Θ_S / F_S^{×2} ≃* Hom(H_S, {±1})`, where
`Θ_S = F_S^× ∩ L^{×2}`. -/
noncomputable def thm62b_kummer (h2 : (2 : L) ≠ 0) (S : Finset (Fin n)) :
    sqClasses (fieldS (F := F) (L := L) S) L ⧸
        (sqSub (fieldS (F := F) (L := L) S)).subgroupOf (sqClasses (fieldS (F := F) (L := L) S) L) ≃*
      (stabS (F := F) (L := L) S →* ℤˣ) :=
  (kummerEquiv h2).trans
    { toFun := fun χ => χ.comp (galFieldSEquiv S).symm.toMonoidHom
      invFun := fun χ => χ.comp (galFieldSEquiv S).toMonoidHom
      left_inv := fun χ => by ext g; simp
      right_inv := fun χ => by ext g; simp
      map_mul' := fun χ ψ => rfl }

/-- The number of classes of `Θ_S` modulo `F_S^{×2}` is `|Hom(H_S, {±1})| = 2 ^ {t_S}`. -/
theorem thm62b_card (h2 : (2 : L) ≠ 0) (S : Finset (Fin n)) :
    Nat.card (sqClasses (fieldS (F := F) (L := L) S) L ⧸
        (sqSub (fieldS (F := F) (L := L) S)).subgroupOf (sqClasses (fieldS (F := F) (L := L) S) L)) =
      Nat.card (stabS (F := F) (L := L) S →* ℤˣ) :=
  Nat.card_congr (thm62b_kummer h2 S).toEquiv

/-- **Theorem 6.2 (b)** (plan item G.10, `thm62b`): if `V_d ⊆ R` and `b_S` has index `d + 1`, then
`V_{d+1} ⊆ R` iff `γ_S ∈ Θ_S = F_S^× ∩ L^{×2}`; `γ_S` lies in `F_S`, and
`Θ_S / F_S^{×2} ≃* Hom(H_S, {±1})`. -/
theorem thm62b (h2 : (2 : L) ≠ 0) (δ : (Fin n → ZMod 2) → L) (hδ : ∀ x, δ x ≠ 0)
    (hequiv : ∀ (g : L ≃ₐ[F] L) x, g (δ x) = δ (g • x)) {S : Finset (Fin n)} {d : ℕ}
    (hS : bIdx S = d) (hV : Vspan n d ≤ relationModule δ hδ) :
    (Vspan n (d + 1) ≤ relationModule δ hδ ↔ IsSquare (gammaS δ S)) ∧
      gammaS δ S ∈ fieldS (F := F) (L := L) S ∧
      Nonempty (sqClasses (fieldS (F := F) (L := L) S) L ⧸
        (sqSub (fieldS (F := F) (L := L) S)).subgroupOf (sqClasses (fieldS (F := F) (L := L) S) L) ≃*
          (stabS (F := F) (L := L) S →* ℤˣ)) :=
  ⟨thm62b_reduction δ hδ hS hV, gammaS_mem_fixedField δ hequiv S, ⟨thm62b_kummer h2 S⟩⟩

end Galois

/-! ### Theorem 6.2 (c): the iteration and the counts -/

/-- If `R = V_{j*}`, the monomial of index `d + 1` lies in `R` iff `d < j*`. -/
theorem thm62c_mem_iff {j : ℕ} {S : Finset (Fin n)} :
    bmono S ∈ Vspan n j ↔ bIdx S < j := by
  constructor
  · intro h
    by_contra hlt
    push Not at hlt
    exact bmono_notMem_Vspan S (Vspan_mono hlt h)
  · exact bmono_mem_Vspan

/-- **The iteration of Theorem 6.2 (c).** Let `R = V_{j*}` with `j* ≥ 1` (`R ≠ 0`, Theorem 6.2 (a)),
so `V_1 ⊆ R`. Running the test of (b) for the monomials of index `d + 1 = 2, 3, …`, every test with
`d < j*` succeeds and the test with `d = j*` fails; so `j*` is read off from the first failure. -/
theorem thm62c_iterate {j : ℕ} (hj1 : 1 ≤ j) :
    Vspan n 1 ≤ Vspan n j ∧ ∀ S : Finset (Fin n), (bmono S ∈ Vspan n j ↔ bIdx S < j) :=
  ⟨Vspan_mono hj1, fun _ => thm62c_mem_iff⟩

/-- With `k = ⌈log₂ j⌉` and `j ≥ 2`: `j ≤ 2 ^ k < 2 j`. -/
theorem thm62c_two_pow_lt {j : ℕ} (hj : 2 ≤ j) :
    j ≤ 2 ^ Nat.clog 2 j ∧ 2 ^ Nat.clog 2 j < 2 * j := by
  refine ⟨Nat.le_pow_clog (by norm_num) j, ?_⟩
  have h1 := Nat.pow_pred_clog_lt_self 2 (show 1 < j by omega)
  have hk : 1 ≤ Nat.clog 2 j := Nat.succ_le_of_lt (Nat.clog_pos (by norm_num) (by omega))
  have hpk : (Nat.clog 2 j).pred + 1 = Nat.clog 2 j := Nat.succ_pred_eq_of_pos hk
  calc 2 ^ Nat.clog 2 j = 2 ^ ((Nat.clog 2 j).pred + 1) := by rw [hpk]
    _ = 2 * 2 ^ (Nat.clog 2 j).pred := pow_succ' _ _
    _ < 2 * j := by omega

/-- **The number of generators in Theorem 6.2 (c).** If `2 ≤ j ≤ C r + 1`, `k = ⌈log₂ j⌉`, and
`|S| ≤ k`, then `2^k + (|S| + 1)(r - 1 - k) ≤ 2 C r + 2 + (log₂(2 C r + 2) + 1) r`, which is
`O_C(r log r)`. -/
theorem thm62c_tS_bound {j C r s : ℕ} (hj : 2 ≤ j) (hjC : j ≤ C * r + 1)
    (hs : s ≤ Nat.clog 2 j) :
    2 ^ Nat.clog 2 j + (s + 1) * (r - 1 - Nat.clog 2 j) ≤
      2 * C * r + 2 + (Nat.log 2 (2 * C * r + 2) + 1) * r := by
  obtain ⟨_, hlt⟩ := thm62c_two_pow_lt hj
  set k := Nat.clog 2 j
  have hCr : 2 * C * r = 2 * (C * r) := by ring
  have h2k : 2 ^ k < 2 * C * r + 2 + 1 := by omega
  have hk : k ≤ Nat.log 2 (2 * C * r + 2) := by
    have : 2 ^ k ≤ 2 * C * r + 2 := by omega
    exact Nat.le_log_of_pow_le (by norm_num) this
  have h1 : (s + 1) * (r - 1 - k) ≤ (Nat.log 2 (2 * C * r + 2) + 1) * r :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

end GaloisGroups

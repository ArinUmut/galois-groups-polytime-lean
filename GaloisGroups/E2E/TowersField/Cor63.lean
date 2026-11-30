import Mathlib
import GaloisGroups.E2E.TowersField.Thm62
import GaloisGroups.E2E.Towers.H1Layers
import GaloisGroups.H90Descent

/-!
# Corollary 6.3 for a concrete tower (plan items G.14–G.16)

Indices: the layer `K_{q+2} = K_{q+1}(s_{q+1})` over `K_{q+1} = K_q(s_q)`; the paper's `r` is `q + 1`.
Write `δ_{q+1} = u + v s_q` with `u, v ∈ K_q` and assume `N(δ_{q+1}) = u² − v² s_q² = c²` with `c ∈ K_q`
and `c + δ_{q+1} ≠ 0`; put `ρ = c · N(c + δ_{q+1}) = c ((c + u)² − v² s_q²) ∈ K_q`.

* `cor63a`: `δ_{q+1} = ρ w²` with `w ∈ K_{q+1}^×` (Lemma H90), hence `K_{q+2} = K_{q+1}(√ρ)`.
* `cor63b`: the relation module `R_{q+2}` contains `e_x + e_{x'}` for sibling leaves, hence `V_{2^q}`.
* `cor63c`: if `G_{q+1} = W_{q+1}` and `D_1, …, D_{q+1}` are independent, `V_{2^q + 1} ⊆ R_{q+2}` iff
  `N_{K_q/F}(ρ) ∈ F^{×2} ⟨D_1, …, D_{q+1}⟩`.
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial GaloisGroups

namespace QTower

variable {F L : Type*} [Field F] [CharZero F] [Field L] [Algebra F L] {r : ℕ} (T : QTower F L r)

section A

variable {q : ℕ} (hq : q + 2 ≤ r) {u v c : L} (hu : u ∈ T.K q) (hv : v ∈ T.K q) (hc : c ∈ T.K q)
  (hδ : T.s (q + 1) ^ 2 = u + v * T.s q) (hN : u ^ 2 - v ^ 2 * T.s q ^ 2 = c ^ 2)
  (hθ : c + (u + v * T.s q) ≠ 0)

/-- `ρ = c · N(c + δ)`. -/
def rho63 (q : ℕ) (u v c : L) : L := c * ((c + u) ^ 2 - v ^ 2 * T.s q ^ 2)

include hq hu hv hc hδ hN hθ in
theorem conj_add_ne_zero : c + (u - v * T.s q) ≠ 0 := by
  intro h0
  by_cases hv0 : v = 0
  · apply hθ; rw [hv0] at h0 ⊢; simpa using h0
  · apply T.not_mem q (by omega)
    have : T.s q = (c + u) / v := by field_simp; linear_combination -h0
    rw [this]
    exact div_mem (add_mem hc hu) hv

include hq hu hv hc hδ hN hθ in
/-- **Corollary 6.3 (a)**: `δ_{q+1} = ρ w²` with `w ∈ K_{q+1}`, `w ≠ 0`. -/
theorem cor63a_class : ∃ w ∈ T.K (q + 1), w ≠ 0 ∧ T.s (q + 1) ^ 2 = T.rho63 q u v c * w ^ 2 := by
  have hconj := T.conj_add_ne_zero hq hu hv hc hδ hN hθ
  have hNθ : (c + (u + v * T.s q)) * (c + (u - v * T.s q)) ≠ 0 := mul_ne_zero hθ hconj
  have hprod : (u + v * T.s q) * (u - v * T.s q) = c ^ 2 := by linear_combination hN
  have key := h90_square_class c (u + v * T.s q) (u - v * T.s q) hprod hNθ
  have hsq : T.s q ∈ T.K (q + 1) := mem_towerField T.s (Nat.lt_succ_self q)
  have hKq : ∀ {x}, x ∈ T.K q → x ∈ T.K (q + 1) := fun hx => towerField_mono T.s (Nat.le_succ q) hx
  refine ⟨(c + (u + v * T.s q)) / ((c + (u + v * T.s q)) * (c + (u - v * T.s q))), ?_, ?_, ?_⟩
  · have h1 : c + (u + v * T.s q) ∈ T.K (q + 1) := add_mem (hKq hc) (add_mem (hKq hu) (mul_mem (hKq hv) hsq))
    have h2 : c + (u - v * T.s q) ∈ T.K (q + 1) := add_mem (hKq hc) (sub_mem (hKq hu) (mul_mem (hKq hv) hsq))
    exact div_mem h1 (mul_mem h1 h2)
  · exact div_ne_zero hθ hNθ
  · rw [hδ, rho63]
    convert key using 2
    ring

include hq hu hv hc hδ hN hθ in
/-- **Corollary 6.3 (a)**: `K_{q+2} = K_{q+1}(√ρ)`. -/
theorem cor63a : ∃ t ∈ T.K (q + 2), t ^ 2 = T.rho63 q u v c ∧
    (adjoin (T.K (q + 1)) {t}).restrictScalars F = T.K (q + 2) := by
  obtain ⟨w, hw, hw0, hsw⟩ := T.cor63a_class hq hu hv hc hδ hN hθ
  have hwK : w ∈ T.K (q + 2) := towerField_mono T.s (Nat.le_succ _) hw
  have hs : T.s (q + 1) ∈ T.K (q + 2) := mem_towerField T.s (Nat.lt_succ_self _)
  refine ⟨T.s (q + 1) / w, div_mem hs hwK, ?_, ?_⟩
  · rw [div_pow, hsw]; field_simp
  · show _ = towerField F T.s (q + 1 + 1)
    rw [towerField_succ T.s (q + 1)]
    apply le_antisymm
    · rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_le_iff]
      rintro x (hx | hx)
      · exact subset_adjoin _ _ (Or.inl hx)
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        exact div_mem (subset_adjoin _ _ (Or.inr rfl)) (subset_adjoin _ _ (Or.inl hw))
    · rw [restrictScalars_adjoin, restrictScalars_adjoin, adjoin_le_iff]
      rintro x (hx | hx)
      · exact subset_adjoin _ _ (Or.inl hx)
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        have hm := mul_mem (subset_adjoin F ((T.K (q + 1) : Set L) ∪ {T.s (q + 1) / w})
          (Set.mem_union_right _ rfl)) (subset_adjoin F _ (Set.mem_union_left _ hw))
        rwa [div_mul_cancel₀ _ hw0] at hm

end A

section B

variable [Normal F L] [FiniteDimensional F L] [IsGalois F L]
variable {q : ℕ} (hq : q + 2 ≤ r) {u v c : L} (hu : u ∈ T.K q) (hv : v ∈ T.K q) (hc : c ∈ T.K q)
  (hδ : T.s (q + 1) ^ 2 = u + v * T.s q) (hN : u ^ 2 - v ^ 2 * T.s q ^ 2 = c ^ 2)
  (hθ : c + (u + v * T.s q) ≠ 0)

/-- The sibling of a leaf: flip the last coordinate. -/
def sib {m : ℕ} (x : Fin (m + 1) → ZMod 2) : Fin (m + 1) → ZMod 2 :=
  Function.update x (Fin.last m) (x (Fin.last m) + 1)

theorem sib_ne {m : ℕ} (x : Fin (m + 1) → ZMod 2) : sib x ≠ x := by
  intro h
  have := congrFun h (Fin.last m)
  simp only [sib, Function.update_self] at this
  have h1 : ∀ a : ZMod 2, a + 1 ≠ a := by decide
  exact h1 _ this

theorem sib_agree {m : ℕ} (x : Fin (m + 1) → ZMod 2) : AgreeBelow m (sib x) x := by
  intro l hl
  have : l ≠ Fin.last m := fun h => by rw [h] at hl; simp at hl
  simp [sib, Function.update_of_ne this]

include hq in
/-- The two extensions of an embedding of `K_q` to `K_{q+1}` send `s_q` to opposite values. -/
theorem sib_gen (x : Fin (q + 1) → ZMod 2) :
    T.res (Nat.le_succ q) ((T.labL (by omega)).symm (sib x)) =
        T.res (Nat.le_succ q) ((T.labL (by omega)).symm x) ∧
      (T.labL (by omega)).symm (sib x) (T.gen (Nat.lt_succ_self q)) =
        -((T.labL (by omega)).symm x (T.gen (Nat.lt_succ_self q))) := by
  have hle : q + 1 ≤ r := by omega
  set τ := (T.labL hle).symm x
  set τ' := (T.labL hle).symm (sib x)
  have hres : T.res (Nat.le_succ q) τ' = T.res (Nat.le_succ q) τ := by
    rw [← T.agreeBelow_lab_iff hle (Nat.le_succ q), ← labL_apply, ← labL_apply,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact sib_agree x
  refine ⟨hres, ?_⟩
  have hsq : τ' (T.gen (Nat.lt_succ_self q)) ^ 2 = τ (T.gen (Nat.lt_succ_self q)) ^ 2 := by
    rw [T.sq_gen _ (by omega), T.sq_gen _ (by omega), hres]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · exfalso
    have : τ' = τ := by
      apply T.emb_ext
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | rfl
      · have := congrArg (fun φ : T.K q →ₐ[F] L => φ (T.gen hl')) hres
        simp only [res_gen] at this
        exact this
      · exact h
    have h2 := congrArg (T.labL hle) this
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h2
    exact sib_ne x h2
  · exact h

theorem sib_sib {m : ℕ} (x : Fin (m + 1) → ZMod 2) : sib (sib x) = x := by
  funext l
  by_cases hl : l = Fin.last m
  · subst hl
    have h2 : ∀ a : ZMod 2, a + 1 + 1 = a := by decide
    simp [sib, h2]
  · simp [sib, Function.update_of_ne hl]

theorem sib_last {m : ℕ} (x : Fin (m + 1) → ZMod 2) : sib x (Fin.last m) = x (Fin.last m) + 1 := by
  simp [sib]

/-- A function invariant under `sib` is a sum of sibling-pair indicators. -/
theorem eq_sum_pairs {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → ZMod 2) (hf : ∀ x, f (sib x) = f x) :
    f = ∑ x ∈ Finset.univ.filter (fun x : Fin (m + 1) → ZMod 2 => x (Fin.last m) = 0),
      f x • (Pi.single (M := fun _ => ZMod 2) x 1 + Pi.single (M := fun _ => ZMod 2) (sib x) 1) := by
  classical
  funext y
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have hA : ∀ x : Fin (m + 1) → ZMod 2, Pi.single (M := fun _ => ZMod 2) x 1 y =
      if y = x then 1 else 0 := by
    intro x; simp [Pi.single_apply]
  simp_rw [hA, mul_ite, mul_one, mul_zero]
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hsy : ∀ x, (y = sib x ↔ x = sib y) := fun x =>
    ⟨fun h => by rw [h, sib_sib], fun h => by rw [h, sib_sib]⟩
  simp_rw [hsy]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq']
  rcases h01 (y (Fin.last m)) with h | h
  · have hs : ¬ (sib y (Fin.last m) = 0) := by rw [sib_last, h]; decide
    simp [h, hs]
  · have hy : ¬ (y (Fin.last m) = 0) := by rw [h]; decide
    have hs : sib y (Fin.last m) = 0 := by rw [sib_last, h]; decide
    simp [hy, hs, hf]

include hq hu hv hc hδ hN in
/-- **The sibling conjugates of `δ_{q+1}` multiply to a square** (`c` is the norm root). -/
theorem isSquare_conj_sib (x : Fin (q + 1) → ZMod 2) :
    IsSquare (T.conj (q + 1) (by omega) x * T.conj (q + 1) (by omega) (sib x)) := by
  have hle : q + 1 ≤ r := by omega
  obtain ⟨hres, hgen⟩ := T.sib_gen hq x
  set τ := (T.labL hle).symm x
  set τ' := (T.labL hle).symm (sib x)
  set ρ := T.res (Nat.le_succ q) τ
  set u' : T.K q := ⟨u, hu⟩
  set v' : T.K q := ⟨v, hv⟩
  set c' : T.K q := ⟨c, hc⟩
  have hδel : T.δ (q + 1) (by omega) =
      inclusion (towerField_mono T.s (Nat.le_succ q)) u' +
        inclusion (towerField_mono T.s (Nat.le_succ q)) v' * T.gen (Nat.lt_succ_self q) :=
    Subtype.ext hδ
  have hval : ∀ σ : T.K (q + 1) →ₐ[F] L, σ (T.δ (q + 1) (by omega)) =
      T.res (Nat.le_succ q) σ u' + T.res (Nat.le_succ q) σ v' * σ (T.gen (Nat.lt_succ_self q)) := by
    intro σ; rw [hδel, map_add, map_mul]; rfl
  have hsqg : τ (T.gen (Nat.lt_succ_self q)) ^ 2 = ρ (T.δ q (by omega)) :=
    T.sq_gen (Nat.lt_succ_self q) (by omega) τ
  have hNel : u' ^ 2 - v' ^ 2 * T.δ q (by omega) = c' ^ 2 := Subtype.ext hN
  have hprod : τ (T.δ (q + 1) (by omega)) * τ' (T.δ (q + 1) (by omega)) = ρ c' ^ 2 := by
    rw [hval, hval, hres, hgen]
    have : ρ c' ^ 2 = ρ u' ^ 2 - ρ v' ^ 2 * ρ (T.δ q (by omega)) := by
      rw [← map_pow, ← hNel, map_sub, map_mul, map_pow, map_pow]
    rw [this, ← hsqg]
    ring
  have hmem : ρ c' ∈ T.Lc (q + 1) := T.Lc_mono (Nat.le_succ q) (T.mem_Lc ρ c')
  refine ⟨⟨ρ c', hmem⟩, Subtype.ext ?_⟩
  rw [IntermediateField.coe_mul, IntermediateField.coe_mul]
  change τ (T.δ (q + 1) _) * τ' (T.δ (q + 1) _) = _
  rw [hprod, sq]

include hq hu hv hc hδ hN in
/-- **Corollary 6.3 (b)**: `V_{2^q} ⊆ R_{q+2}`. -/
theorem cor63b : Vspan (q + 1) (2 ^ q) ≤ T.relMod (q + 1) (by omega) := by
  rw [Vspan, Submodule.span_le]
  rintro _ ⟨S, hS, rfl⟩
  have hSl : ∀ l ∈ S, (l : ℕ) < q := mem_of_bIdx_lt_two_pow hS
  have hinv : ∀ x, bmono S (sib x) = bmono S x := by
    intro x
    simp only [bmono]
    refine Finset.prod_congr rfl fun l hl => ?_
    have : l ≠ Fin.last q := fun h => by have := hSl l hl; rw [h] at this; simp at this
    simp [sib, Function.update_of_ne this]
  rw [SetLike.mem_coe, eq_sum_pairs _ hinv]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  rw [relMod, mem_relationModule]
  have hne : x ≠ sib x := (sib_ne x).symm
  have := T.isSquare_conj_sib hq hu hv hc hδ hN x
  convert this using 1
  rw [Finset.prod_eq_mul x (sib x) hne]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [Pi.single_apply, hne, hne.symm, h1]
  · intro y _ hy; simp [Pi.single_apply, hy.1, hy.2]
  · simp
  · simp

/-- Squares of elements of `F` in `L_j`, when `G_j = W_j` (Corollary 6.1, second statement). -/
theorem isSquare_Lc_iff {j : ℕ} (hj : j < r) (hmax : T.IsMaximalLevel j) (hind : SqIndep j T.Dseq)
    {d : F} (hd : d ≠ 0) :
    IsSquare (algebraMap F (T.Lc j) d) ↔
      ∃ v : Fin j → ZMod 2, IsSquare (d * ∏ i : Fin j, T.Dseq (i + 1) ^ (v i).val) := by
  obtain ⟨hjr, hW⟩ := hmax
  have hD0 : ∀ i : Fin j, T.Dseq (i + 1) ≠ 0 := fun i => by
    rw [T.Dseq_succ (by omega)]; exact T.normD_ne_zero _ _
  have hDL : ∀ i : Fin j, IsSquare (algebraMap F (T.Lc j) (T.Dseq (i + 1))) := fun i => by
    rw [T.Dseq_succ (by omega)]; exact T.isSquare_normD i.2 hj
  have hind' : relationModule (fun i : Fin j => T.Dseq (i + 1)) hD0 = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    exact hind v hv
  have h2 : (2 : T.Lc j) ≠ 0 := two_ne_zero
  exact cor61_level (F := F) (L := T.Lc j) h2 (T.galLcEquivW hjr hW)
    (fun i : Fin j => T.Dseq (i + 1)) hD0 hDL hind' hd

theorem prod_pow_last {M : Type*} [CommMonoid M] {m : ℕ} (f : (Fin (m + 1) → ZMod 2) → M) :
    ∏ x, f x ^ (x (Fin.last m)).val = ∏ y : Fin m → ZMod 2, f (Fin.snoc y 1) := by
  rw [← (Fin.snocEquiv (fun _ => ZMod 2)).prod_comp, Fintype.prod_prod_type]
  simp only [Fin.snocEquiv_apply, Fin.snoc_last]
  rw [Fintype.prod_eq_single (1 : ZMod 2)]
  · have h1 : (1 : ZMod 2).val = 1 := rfl
    simp [h1]
  · intro a ha
    have h0 : a = 0 := by revert a; decide
    subst h0
    simp

include hq hu hv hc in
theorem rho63_mem : T.rho63 q u v c ∈ T.K q :=
  mul_mem hc (sub_mem (pow_mem (add_mem hc hu) 2) (mul_mem (pow_mem hv 2) (T.sq_mem q (by omega))))

include hq hu hv hc hδ hN hθ in
/-- **Corollary 6.3 (c).** If `G_{q+1} = W_{q+1}` and `D_1, …, D_{q+1}` are independent, then
`V_{2^q + 1} ⊆ R_{q+2}` iff `N_{K_q/F}(ρ) ∈ F^{×2} ⟨D_1, …, D_{q+1}⟩`. -/
theorem cor63c (hmax : T.IsMaximalLevel (q + 1)) (hind : SqIndep (q + 1) T.Dseq) :
    Vspan (q + 1) (2 ^ q + 1) ≤ T.relMod (q + 1) (by omega) ↔
      ∃ w : Fin (q + 1) → ZMod 2, IsSquare (Algebra.norm F
        (⟨T.rho63 q u v c, T.rho63_mem hq hu hv hc⟩ : T.K q) * ∏ i : Fin (q + 1), T.Dseq (i + 1) ^ (w i).val) := by
  classical
  have hj : q + 1 < r := by omega
  set S0 : Finset (Fin (q + 1)) := {Fin.last q}
  have hS0 : bIdx S0 = 2 ^ q := by simp [S0, bIdx]
  rw [relMod, thm62b_reduction (T.conj (q + 1) hj) (T.conj_ne_zero (q + 1) hj) hS0
    (T.cor63b hq hu hv hc hδ hN)]
  obtain ⟨w, hw, hw0, hsw⟩ := T.cor63a_class hq hu hv hc hδ hN hθ
  set ρ' : T.K q := ⟨T.rho63 q u v c, T.rho63_mem hq hu hv hc⟩
  set w' : T.K (q + 1) := ⟨w, hw⟩
  set N := Algebra.norm F ρ'
  have hN0 : N ≠ 0 := by
    rw [Algebra.norm_ne_zero_iff]
    intro h0
    have : T.s (q + 1) ^ 2 = 0 := by rw [hsw]; simp [show T.rho63 q u v c = 0 from congrArg Subtype.val h0]
    exact T.s_ne_zero (q + 1) hj (pow_eq_zero_iff two_ne_zero |>.1 this)
  have hδel : T.δ (q + 1) hj = inclusion (towerField_mono T.s (Nat.le_succ q)) ρ' * w' ^ 2 :=
    Subtype.ext hsw
  -- the values of the conjugates
  have hconj : ∀ x, ((T.conj (q + 1) hj x : T.Lc (q + 1)) : L) =
      T.res (Nat.le_succ q) ((T.labL hj.le).symm x) ρ' * ((T.labL hj.le).symm x w') ^ 2 := by
    intro x
    change (T.labL hj.le).symm x (T.δ (q + 1) hj) = _
    rw [hδel, map_mul, map_pow]
    rfl
  have hWmem : ∀ x, (T.labL hj.le).symm x w' ∈ T.Lc (q + 1) := fun x => T.mem_Lc _ _
  set Wt : T.Lc (q + 1) := ∏ x, (⟨_, hWmem x⟩ : T.Lc (q + 1)) ^ (bmono S0 x).val
  have hWt0 : Wt ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro x _
    apply pow_ne_zero
    intro h0
    have : (T.labL hj.le).symm x w' = 0 := congrArg Subtype.val h0
    exact hw0 (congrArg Subtype.val ((map_eq_zero_iff _ ((T.labL hj.le).symm x).injective).1 this))
  have hbm : ∀ x : Fin (q + 1) → ZMod 2, bmono S0 x = x (Fin.last q) := fun x => by
    simp [S0, bmono]
  have hres : ∀ y : Fin q → ZMod 2,
      T.res (Nat.le_succ q) ((T.labL hj.le).symm (Fin.snoc y 1)) = (T.labL (by omega)).symm y := by
    intro y
    apply (T.labL (by omega)).injective
    rw [Equiv.apply_symm_apply]
    funext l
    rw [labL_apply, T.lab_res (Nat.le_succ q) hj.le, ← labL_apply, Equiv.apply_symm_apply]
    have : (Fin.castLE (Nat.le_succ q) l : Fin (q + 1)) = Fin.castSucc l := Fin.ext rfl
    rw [this, Fin.snoc_castSucc]
  have hnorm : ∏ y : Fin q → ZMod 2, (T.labL (by omega)).symm y ρ' = algebraMap F L N := by
    letI : Fintype (T.K q →ₐ[F] L) := Fintype.ofEquiv _ (T.labL (by omega)).symm
    rw [T.norm_eq_prod_emb (by omega)]
    exact (Fintype.prod_equiv (T.labL (by omega)).symm _ _ fun y => rfl)
  have hWtval : (Wt : L) = ∏ y : Fin q → ZMod 2, (T.labL hj.le).symm (Fin.snoc y 1) w' := by
    simp only [Wt]
    rw [IntermediateField.coe_prod]
    simp_rw [IntermediateField.coe_pow, hbm]
    exact prod_pow_last (fun x => (T.labL hj.le).symm x w')
  have hgam : gammaS (T.conj (q + 1) hj) S0 = algebraMap F (T.Lc (q + 1)) N * Wt ^ 2 := by
    apply Subtype.val_injective
    rw [gammaS, IntermediateField.coe_prod, IntermediateField.coe_mul, IntermediateField.coe_pow,
      hWtval]
    simp_rw [IntermediateField.coe_pow, hconj, hbm]
    rw [prod_pow_last (fun x => T.res (Nat.le_succ q) ((T.labL hj.le).symm x) ρ' *
      ((T.labL hj.le).symm x w') ^ 2), Finset.prod_mul_distrib]
    simp_rw [hres]
    rw [hnorm, Finset.prod_pow]
    rfl
  rw [hgam, ← T.isSquare_Lc_iff hj hmax hind hN0]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y / Wt, by rw [div_mul_div_comm, ← hy, ← sq]; field_simp⟩
  · rintro ⟨y, hy⟩
    exact ⟨y * Wt, by rw [hy]; ring⟩

end B



end QTower

end GaloisGroups.E2E.TowersField

import GaloisGroups.E2E.Geometry.Y2Sound2
import GaloisGroups.E2E.Geometry.Dispatch

/-!
# Family (Y), `q = 2`: the symplectic isometry search

`enumV m`: the `2^m` vectors of `𝔽₂^m`. `sympBasis B`: a symplectic basis of `𝔽₂^m` for the
alternating form `B`, found by a Gram--Schmidt search over all pairs of vectors. `isomFun`: the
linear map that sends a symplectic basis of `B` to a symplectic basis of `B'`; it is an isometry
(`isomFun_isometry`) when both bases are complete.

Uncharged local work: `sympBasis` is `m` rounds, each a search over the `4^m` pairs, each pair
checked against the at most `m` pairs of the basis by an `m²`-term form evaluation.
-/

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

namespace Y2Coord

variable {m : ℕ}

/-- The coordinate space `𝔽₂^m`. -/
abbrev V2 (m : ℕ) := Fin m → ZMod 2

/-- All vectors of `𝔽₂^m`, by recursion on `m`. -/
def enumV : (m : ℕ) → List (V2 m)
  | 0 => [fun i => i.elim0]
  | m + 1 => ((enumV m).map fun v => Fin.cons 0 v) ++ ((enumV m).map fun v => Fin.cons 1 v)

theorem enumV_length : ∀ m : ℕ, (enumV m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
    simp only [enumV, List.length_append, List.length_map, enumV_length m, pow_succ]
    ring

theorem enumV_mem : ∀ (m : ℕ) (v : V2 m), v ∈ enumV m
  | 0, v => by
    have hv : v = fun i => i.elim0 := by funext i; exact i.elim0
    rw [hv]
    exact List.mem_singleton_self _
  | m + 1, v => by
    have hv : v = Fin.cons (v 0) (fun i => v i.succ) := by
      funext j
      rcases Fin.eq_zero_or_eq_succ j with h | ⟨k, rfl⟩
      · subst h; simp
      · simp
    rw [hv]
    rcases eq_zero_or_one_of_card_two card_zmod2 (v 0) with h0 | h1
    · rw [h0]
      exact List.mem_append_left _ (List.mem_map_of_mem (enumV_mem m (fun i => v i.succ)))
    · rw [h1]
      exact List.mem_append_right _ (List.mem_map_of_mem (enumV_mem m (fun i => v i.succ)))

/-- All pairs of vectors of `𝔽₂^m`. -/
def enumPairs (m : ℕ) : List (V2 m × V2 m) :=
  (enumV m).flatMap fun u => (enumV m).map fun v => (u, v)

theorem mem_enumPairs {m : ℕ} {u v : V2 m} : (u, v) ∈ enumPairs m := by
  unfold enumPairs
  rw [List.mem_flatMap]
  exact ⟨u, enumV_mem m u, List.mem_map_of_mem (enumV_mem m v)⟩

/-! ### Scalars of `𝔽₂` -/

theorem zmod2_neg (a : ZMod 2) : -a = a := by fin_cases a <;> rfl

/-! ### Hyperbolic families -/

variable {B : LinearMap.BilinForm (ZMod 2) (V2 m)} {basis : List (V2 m × V2 m)}

/-- A family of hyperbolic pairs: each pair `(p.1, p.2)` has `B p.1 p.2 = 1`, distinct pairs are
orthogonal, and no pair is repeated. -/
def SympFam (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (basis : List (V2 m × V2 m)) : Prop :=
  basis.Nodup ∧
    (∀ p ∈ basis, B p.1 p.2 = 1) ∧
      ∀ p ∈ basis, ∀ q ∈ basis, p ≠ q →
        B p.1 q.1 = 0 ∧ B p.1 q.2 = 0 ∧ B p.2 q.1 = 0 ∧ B p.2 q.2 = 0

theorem sympFam_nil (B : LinearMap.BilinForm (ZMod 2) (V2 m)) : SympFam B [] :=
  ⟨List.nodup_nil, by simp, by simp⟩

theorem symm_zero (hB : B.IsAlt) {x y : V2 m} (h : B x y = 0) : B y x = 0 := by
  have h1 : -B y x = B x y := LinearMap.BilinForm.IsAlt.neg_eq hB y x
  rw [h] at h1
  exact neg_eq_zero.1 h1

/-! ### The Gram--Schmidt search -/

/-- The search predicate: the pair is orthogonal to the basis and hyperbolic. -/
def okPair (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (basis : List (V2 m × V2 m))
    (p : V2 m × V2 m) : Bool :=
  basis.all (fun q => decide (B p.1 q.1 = 0) && decide (B p.1 q.2 = 0)) &&
    (basis.all (fun q => decide (B p.2 q.1 = 0) && decide (B p.2 q.2 = 0)) &&
      decide (B p.1 p.2 = 1))

theorem okPair_iff {B : LinearMap.BilinForm (ZMod 2) (V2 m)} {basis : List (V2 m × V2 m)}
    {p : V2 m × V2 m} :
    okPair B basis p = true ↔
      (∀ q ∈ basis, B p.1 q.1 = 0 ∧ B p.1 q.2 = 0) ∧
        (∀ q ∈ basis, B p.2 q.1 = 0 ∧ B p.2 q.2 = 0) ∧ B p.1 p.2 = 1 := by
  simp only [okPair, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]

/-- The first hyperbolic pair orthogonal to the basis. -/
def findPair (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (basis : List (V2 m × V2 m)) :
    Option (V2 m × V2 m) :=
  (enumPairs m).find? (okPair B basis)

theorem findPair_some {B : LinearMap.BilinForm (ZMod 2) (V2 m)} {basis : List (V2 m × V2 m)}
    {p : V2 m × V2 m} (h : findPair B basis = some p) : okPair B basis p = true :=
  List.find?_some h

theorem findPair_none {B : LinearMap.BilinForm (ZMod 2) (V2 m)} {basis : List (V2 m × V2 m)}
    (h : findPair B basis = none) (p : V2 m × V2 m) : okPair B basis p = false := by
  have := List.find?_eq_none.1 h p mem_enumPairs
  simpa using this

/-- One Gram--Schmidt round. -/
def stepB (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (basis : List (V2 m × V2 m)) :
    List (V2 m × V2 m) :=
  match findPair B basis with
  | some p => basis ++ [p]
  | none => basis

/-- `k` Gram--Schmidt rounds. -/
def sympBasisAux (B : LinearMap.BilinForm (ZMod 2) (V2 m)) : ℕ → List (V2 m × V2 m)
  | 0 => []
  | k + 1 => stepB B (sympBasisAux B k)

/-- A symplectic basis of `B`. -/
def sympBasis (B : LinearMap.BilinForm (ZMod 2) (V2 m)) : List (V2 m × V2 m) :=
  sympBasisAux B m

/-- Adding one hyperbolic pair orthogonal to the family preserves hyperbolicity. -/
theorem sympFam_append_one (hB : B.IsAlt) {basis : List (V2 m × V2 m)} (h : SympFam B basis)
    {u v : V2 m} (h1 : B u v = 1)
    (h2 : ∀ q ∈ basis, B u q.1 = 0 ∧ B u q.2 = 0)
    (h3 : ∀ q ∈ basis, B v q.1 = 0 ∧ B v q.2 = 0)
    (hnd : (u, v) ∉ basis) : SympFam B (basis ++ [(u, v)]) := by
  rcases h with ⟨hndb, hnorm, horth⟩
  refine ⟨List.nodup_append.2 ⟨hndb, by simp, ?_⟩, ?_, ?_⟩
  · rintro x hx y hy rfl
    rw [List.mem_singleton] at hy
    exact hnd (hy ▸ hx)
  · intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact hnorm q hq
    · rw [List.mem_singleton] at hq
      rw [hq]
      exact h1
  · intro q hq r hr hqr
    rcases List.mem_append.1 hq with hq | hq <;> rcases List.mem_append.1 hr with hr | hr
    · exact horth q hq r hr hqr
    · rw [List.mem_singleton] at hr
      rw [hr]
      exact ⟨symm_zero hB (h2 q hq).1, symm_zero hB (h3 q hq).1, symm_zero hB (h2 q hq).2,
        symm_zero hB (h3 q hq).2⟩
    · rw [List.mem_singleton] at hq
      rw [hq] at hqr ⊢
      exact ⟨(h2 r hr).1, (h2 r hr).2, (h3 r hr).1, (h3 r hr).2⟩
    · rw [List.mem_singleton] at hq hr
      rw [hq, hr] at hqr
      exact absurd rfl hqr

theorem sympFam_step {B : LinearMap.BilinForm (ZMod 2) (V2 m)} (hB : B.IsAlt)
    {basis : List (V2 m × V2 m)} (h : SympFam B basis) : SympFam B (stepB B basis) := by
  cases hf : findPair B basis with
  | none =>
    simp only [stepB, hf]
    exact h
  | some p =>
    simp only [stepB, hf]
    obtain ⟨h1, h2, h3⟩ := okPair_iff.1 (findPair_some hf)
    have hp : p ∉ basis := by
      intro hp
      have hz : B p.1 p.2 = 0 := (h1 p hp).2
      rw [h3] at hz
      exact one_ne_zero hz
    exact sympFam_append_one hB h h3 h1 h2 hp

theorem sympFam_sympBasisAux (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (hB : B.IsAlt) :
    ∀ k, SympFam B (sympBasisAux B k)
  | 0 => sympFam_nil B
  | k + 1 => sympFam_step hB (sympFam_sympBasisAux B hB k)

theorem sympFam_sympBasis (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (hB : B.IsAlt) :
    SympFam B (sympBasis B) :=
  sympFam_sympBasisAux B hB m

/-! ### Bilinearity over lists -/

theorem bform_sum_left (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (l : List (V2 m)) (x : V2 m) :
    B l.sum x = (l.map (fun y => B y x)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem bform_sum_right (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (x : V2 m) (l : List (V2 m)) :
    B x l.sum = (l.map (fun y => B x y)).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

theorem bform_smul_left (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (c : ZMod 2) (x y : V2 m) :
    B (c • x) y = c * B x y := by
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem bform_smul_right (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (c : ZMod 2) (x y : V2 m) :
    B x (c • y) = c * B x y := by
  rw [map_smul, smul_eq_mul]

theorem sum_map_eq_zero {α : Type*} (l : List α) (f : α → ZMod 2) (h : ∀ a ∈ l, f a = 0) :
    (l.map f).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem sum_map_eq_single {α : Type*} {l : List α} (hnd : l.Nodup) (f : α → ZMod 2) {a : α}
    (ha : a ∈ l) (h : ∀ b ∈ l, b ≠ a → f b = 0) : (l.map f).sum = f a := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    obtain ⟨hbt, hndt⟩ := List.nodup_cons.1 hnd
    rw [List.map_cons, List.sum_cons]
    by_cases hba : b = a
    · subst hba
      rw [sum_map_eq_zero t f (fun c hc => h c (List.mem_cons_of_mem b hc) (fun e => hbt (e ▸ hc)))]
      simp
    · rw [h b List.mem_cons_self hba, zero_add]
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact absurd rfl hba
      · exact ih hndt ha' (fun c hc hcne => h c (List.mem_cons_of_mem b hc) hcne)

theorem sum_map_congr {α M : Type*} [AddCommMonoid M] (l : List α) {f g : α → M}
    (h : ∀ a ∈ l, f a = g a) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem finset_sum_apply' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → V2 m →ₗ[ZMod 2] ZMod 2) (a : V2 m) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, LinearMap.add_apply, ih]

theorem bform_finset_sum_left (B : LinearMap.BilinForm (ZMod 2) (V2 m)) {α : Type*}
    [DecidableEq α] (s : Finset α) (f : α → V2 m) (x : V2 m) :
    B (∑ i ∈ s, f i) x = ∑ i ∈ s, B (f i) x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, LinearMap.add_apply, ih]

theorem bform_finset_sum_right (B : LinearMap.BilinForm (ZMod 2) (V2 m)) {α : Type*}
    [DecidableEq α] (x : V2 m) (s : Finset α) (f : α → V2 m) :
    B x (∑ i ∈ s, f i) = ∑ i ∈ s, B x (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, map_add, ih]

/-! ### The projection onto a hyperbolic family -/

/-- The Gram--Schmidt projection: the coefficients are read off from the form. -/
def proj (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (basis : List (V2 m × V2 m)) (u : V2 m) :
    V2 m :=
  (basis.map fun p => B u p.2 • p.1 + B u p.1 • p.2).sum

theorem proj_map_eq (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (basis : List (V2 m × V2 m))
    (u z : V2 m) :
    B (proj B basis u) z =
      (basis.map (fun p => B (B u p.2 • p.1 + B u p.1 • p.2) z)).sum := by
  unfold proj
  rw [bform_sum_left, List.map_map]
  rfl

theorem proj_map_eq' (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (basis : List (V2 m × V2 m))
    (w z : V2 m) :
    B z (proj B basis w) =
      (basis.map (fun r => B z (B w r.2 • r.1 + B w r.1 • r.2))).sum := by
  unfold proj
  rw [bform_sum_right, List.map_map]
  rfl

theorem proj_pairing (hB : B.IsAlt) (h : SympFam B basis) {q : V2 m × V2 m} (hq : q ∈ basis)
    (u : V2 m) :
    B (proj B basis u) q.1 = B u q.1 ∧ B (proj B basis u) q.2 = B u q.2 := by
  rcases h with ⟨hnd, hnorm, horth⟩
  have hq21 : B q.2 q.1 = 1 := by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB q.1 q.2, hnorm q hq]
    exact zmod2_neg 1
  have hzero1 : ∀ p ∈ basis, p ≠ q → B (B u p.2 • p.1 + B u p.1 • p.2) q.1 = 0 := by
    intro p hp hpq
    obtain ⟨a1, a2, a3, a4⟩ := horth p hp q hq hpq
    rw [map_add, LinearMap.add_apply, bform_smul_left, bform_smul_left, a1, a3, mul_zero,
      mul_zero, add_zero]
  have hq1 : B (B u q.2 • q.1 + B u q.1 • q.2) q.1 = B u q.1 := by
    rw [map_add, LinearMap.add_apply, bform_smul_left, bform_smul_left, hB q.1, hq21,
      mul_zero, mul_one, zero_add]
  have hzero2 : ∀ p ∈ basis, p ≠ q → B (B u p.2 • p.1 + B u p.1 • p.2) q.2 = 0 := by
    intro p hp hpq
    obtain ⟨a1, a2, a3, a4⟩ := horth p hp q hq hpq
    rw [map_add, LinearMap.add_apply, bform_smul_left, bform_smul_left, a2, a4, mul_zero,
      mul_zero, add_zero]
  have hq2 : B (B u q.2 • q.1 + B u q.1 • q.2) q.2 = B u q.2 := by
    rw [map_add, LinearMap.add_apply, bform_smul_left, bform_smul_left, hnorm q hq, hB q.2,
      mul_one, mul_zero, add_zero]
  constructor
  · rw [proj_map_eq, sum_map_eq_single hnd _ hq hzero1, hq1]
  · rw [proj_map_eq, sum_map_eq_single hnd _ hq hzero2, hq2]

theorem proj_orth (hB : B.IsAlt) (h : SympFam B basis) (u : V2 m) :
    ∀ q ∈ basis, B (u - proj B basis u) q.1 = 0 ∧ B (u - proj B basis u) q.2 = 0 := by
  intro q hq
  obtain ⟨h1, h2⟩ := proj_pairing hB h hq u
  constructor
  · rw [map_sub, LinearMap.sub_apply, h1, sub_self]
  · rw [map_sub, LinearMap.sub_apply, h2, sub_self]

/-- The coefficients of the projection, read from the other side. -/
theorem proj_coeff (hB : B.IsAlt) (h : SympFam B basis) {p : V2 m × V2 m} (hp : p ∈ basis)
    (w : V2 m) :
    B p.1 (proj B basis w) = B w p.1 ∧ B p.2 (proj B basis w) = B w p.2 := by
  rcases h with ⟨hnd, hnorm, horth⟩
  have hp21 : B p.2 p.1 = 1 := by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB p.1 p.2, hnorm p hp]
    exact zmod2_neg 1
  have hzero1 : ∀ r ∈ basis, r ≠ p → B p.1 (B w r.2 • r.1 + B w r.1 • r.2) = 0 := by
    intro r hr hrp
    obtain ⟨a1, a2, a3, a4⟩ := horth p hp r hr (fun e => hrp e.symm)
    rw [map_add, bform_smul_right, bform_smul_right, a1, a2, mul_zero, mul_zero, add_zero]
  have hp1 : B p.1 (B w p.2 • p.1 + B w p.1 • p.2) = B w p.1 := by
    rw [map_add, bform_smul_right, bform_smul_right, hB p.1, hnorm p hp, mul_zero, mul_one,
      zero_add]
  have hzero2 : ∀ r ∈ basis, r ≠ p → B p.2 (B w r.2 • r.1 + B w r.1 • r.2) = 0 := by
    intro r hr hrp
    obtain ⟨a1, a2, a3, a4⟩ := horth p hp r hr (fun e => hrp e.symm)
    rw [map_add, bform_smul_right, bform_smul_right, a3, a4, mul_zero, mul_zero, add_zero]
  have hp2 : B p.2 (B w p.2 • p.1 + B w p.1 • p.2) = B w p.2 := by
    rw [map_add, bform_smul_right, bform_smul_right, hp21, hB p.2, mul_one, mul_zero, add_zero]
  constructor
  · rw [proj_map_eq', sum_map_eq_single hnd _ hp hzero1, hp1]
  · rw [proj_map_eq', sum_map_eq_single hnd _ hp hzero2, hp2]

theorem bform_proj_right_zero (B : LinearMap.BilinForm (ZMod 2) (V2 m))
    {basis : List (V2 m × V2 m)} {u : V2 m}
    (horth : ∀ q ∈ basis, B u q.1 = 0 ∧ B u q.2 = 0) (v : V2 m) :
    B u (proj B basis v) = 0 := by
  rw [proj_map_eq', sum_map_eq_zero]
  intro p hp
  rw [map_add, bform_smul_right, bform_smul_right, (horth p hp).1, (horth p hp).2, mul_zero,
    mul_zero, add_zero]

/-- **Completeness**: if no hyperbolic pair is orthogonal to the family, the projection is the
identity. -/
theorem proj_eq_self (hB : B.IsAlt) (hBn : B.Nondegenerate) (h : SympFam B basis)
    (hnone : findPair B basis = none) (u : V2 m) : proj B basis u = u := by
  have horth := proj_orth (B := B) hB h u
  have hzero : u - proj B basis u = 0 := by
    by_contra hne
    obtain ⟨v, hv⟩ : ∃ v, B (u - proj B basis u) v ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (hBn.1 (u - proj B basis u) hcon)
    have hv' : B (u - proj B basis u) (v - proj B basis v) ≠ 0 := by
      rw [map_sub, bform_proj_right_zero B horth v, sub_zero]
      exact hv
    have h1 : B (u - proj B basis u) (v - proj B basis v) = 1 := by
      rcases eq_zero_or_one_of_card_two card_zmod2
        (B (u - proj B basis u) (v - proj B basis v)) with h0 | h1
      · exact absurd h0 hv'
      · exact h1
    have hok := (okPair_iff (B := B) (basis := basis)
      (p := (u - proj B basis u, v - proj B basis v))).2
      ⟨horth, proj_orth (B := B) hB h v, h1⟩
    rw [findPair_none hnone] at hok
    exact absurd hok (by decide)
  exact (sub_eq_zero.1 hzero).symm

/-- **The expansion in a complete hyperbolic family.** -/
theorem bform_expand (hB : B.IsAlt) (h : SympFam B basis) (hc : ∀ u, proj B basis u = u)
    (u w : V2 m) :
    B u w = (basis.map (fun p => B u p.2 * B w p.1 + B u p.1 * B w p.2)).sum := by
  have huw : B u w = B (proj B basis u) (proj B basis w) := by rw [hc u, hc w]
  rw [huw, proj_map_eq]
  rw [sum_map_congr (f := fun p => B (B u p.2 • p.1 + B u p.1 • p.2) (proj B basis w))
    (g := fun p => B u p.2 * B w p.1 + B u p.1 * B w p.2) basis ?_]
  intro p hp
  rw [map_add, LinearMap.add_apply, bform_smul_left, bform_smul_left,
    (proj_coeff hB h hp w).1, (proj_coeff hB h hp w).2]

/-! ### The family is independent -/

theorem sympFam_indep (hB : B.IsAlt) (h : SympFam B basis) :
    LinearIndependent (ZMod 2) (fun p : ↑(basis.toFinset) => (p : V2 m × V2 m).1) := by
  rcases h with ⟨hnd, hnorm, horth⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have key : (∑ j : ↑(basis.toFinset), (B (g j • (j : V2 m × V2 m).1)) ((i : V2 m × V2 m).2)) = 0 := by
    rw [← finset_sum_apply', ← map_sum, hg]
    simp
  rw [Finset.sum_eq_single i] at key
  · rwa [bform_smul_left, hnorm i.1 (List.mem_toFinset.1 i.2), mul_one] at key
  · intro j _ hji
    rw [bform_smul_left]
    have hne : (j : V2 m × V2 m) ≠ (i : V2 m × V2 m) := fun e => hji (Subtype.ext e)
    obtain ⟨a1, a2, a3, a4⟩ := horth j.1 (List.mem_toFinset.1 j.2) i.1 (List.mem_toFinset.1 i.2) hne
    rw [a2, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem sympFam_length_le (hB : B.IsAlt) (h : SympFam B basis) : basis.length ≤ m := by
  have hcard := (sympFam_indep hB h).fintype_card_le_finrank
  rw [Fintype.card_coe, List.toFinset_card_of_nodup h.1, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin] at hcard
  exact hcard

/-! ### Termination of the search -/

theorem sympBasisAux_succ_eq_self {B : LinearMap.BilinForm (ZMod 2) (V2 m)} {k : ℕ}
    (h : findPair B (sympBasisAux B k) = none) (j : ℕ) :
    sympBasisAux B (k + j) = sympBasisAux B k := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hstep : sympBasisAux B (k + (j + 1)) = stepB B (sympBasisAux B (k + j)) := by
      rw [show k + (j + 1) = k + j + 1 from rfl]
      rfl
    rw [hstep, ih, stepB, h]

theorem sympBasisAux_length_eq {B : LinearMap.BilinForm (ZMod 2) (V2 m)} {k : ℕ}
    (h : ∀ j, j ≤ k → findPair B (sympBasisAux B j) ≠ none) :
    (sympBasisAux B k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk : (sympBasisAux B k).length = k := ih (fun j hj => h j (by omega))
    obtain ⟨p, hp⟩ : ∃ p, findPair B (sympBasisAux B k) = some p := by
      cases hh : findPair B (sympBasisAux B k) with
      | none => exact absurd hh (h k (by omega))
      | some p => exact ⟨p, rfl⟩
    have hstep : sympBasisAux B (k + 1) = sympBasisAux B k ++ [p] := by
      show stepB B (sympBasisAux B k) = _
      rw [stepB, hp]
    rw [hstep, List.length_append, hk]
    simp

/-- The search reaches a fixed point in `m` rounds. -/
theorem sympBasisAux_fixed (B : LinearMap.BilinForm (ZMod 2) (V2 m)) (hB : B.IsAlt) :
    findPair B (sympBasisAux B m) = none := by
  by_contra hne
  obtain ⟨p, hp⟩ : ∃ p, findPair B (sympBasisAux B m) = some p := by
    cases hh : findPair B (sympBasisAux B m) with
    | none => exact absurd hh hne
    | some p => exact ⟨p, rfl⟩
  have hall : ∀ j, j ≤ m → findPair B (sympBasisAux B j) ≠ none := by
    intro j hj hnone
    have h1 := sympBasisAux_succ_eq_self (B := B) hnone (m - j)
    rw [show j + (m - j) = m by omega] at h1
    rw [h1] at hp
    rw [hnone] at hp
    exact absurd hp (by simp)
  have hlen : (sympBasisAux B m).length = m := sympBasisAux_length_eq hall
  have hnext : (sympBasisAux B (m + 1)).length = m + 1 := by
    have hstep : sympBasisAux B (m + 1) = sympBasisAux B m ++ [p] := by
      show stepB B (sympBasisAux B m) = _
      rw [stepB, hp]
    rw [hstep, List.length_append, hlen]
    simp
  have hle := sympFam_length_le (B := B) hB (sympFam_sympBasisAux B hB (m + 1))
  omega

/-- The projection is the identity for the computed basis. -/
theorem proj_sympBasis (hB : B.IsAlt) (hBn : B.Nondegenerate) (u : V2 m) :
    proj B (sympBasis B) u = u :=
  proj_eq_self hB hBn (sympFam_sympBasis B hB) (sympBasisAux_fixed B hB) u

/-- The expansion for the computed basis. -/
theorem bform_expand_sympBasis (hB : B.IsAlt) (hBn : B.Nondegenerate) (u w : V2 m) :
    B u w = ((sympBasis B).map
      (fun p => B u p.2 * B w p.1 + B u p.1 * B w p.2)).sum :=
  bform_expand hB (sympFam_sympBasis B hB) (proj_sympBasis hB hBn) u w

/-! ### The two bounds on the length of a symplectic family -/

theorem sympFam_indep_all (hB : B.IsAlt) (h : SympFam B basis) :
    LinearIndependent (ZMod 2) (fun i : ↑(basis.toFinset) × Fin 2 =>
      if i.2 = 0 then (i.1 : V2 m × V2 m).1 else (i.1 : V2 m × V2 m).2) := by
  rcases h with ⟨hnd, hnorm, horth⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsplit : (∑ p : ↑basis.toFinset, g (p, 0) • (p : V2 m × V2 m).1)
      + (∑ p : ↑basis.toFinset, g (p, 1) • (p : V2 m × V2 m).2) = 0 := by
    have h1 : (∑ i : ↑basis.toFinset × Fin 2, g i •
        (if i.2 = 0 then (i.1 : V2 m × V2 m).1 else (i.1 : V2 m × V2 m).2))
        = ∑ p : ↑basis.toFinset,
            ((g (p, 0) • (p : V2 m × V2 m).1) + (g (p, 1) • (p : V2 m × V2 m).2)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Fin.sum_univ_two]
      simp
    rw [h1, Finset.sum_add_distrib] at hg
    exact hg
  have hq21 : ∀ q : ↑basis.toFinset,
      B (q : V2 m × V2 m).2 (q : V2 m × V2 m).1 = 1 := by
    intro q
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hB (q : V2 m × V2 m).1 (q : V2 m × V2 m).2,
      hnorm q.1 (List.mem_toFinset.1 q.2)]
    exact zmod2_neg 1
  rintro ⟨q, k⟩
  have hq2 : B ((∑ p : ↑basis.toFinset, g (p, 0) • (p : V2 m × V2 m).1)
      + (∑ p : ↑basis.toFinset, g (p, 1) • (p : V2 m × V2 m).2)) ((q : V2 m × V2 m).2) = 0 := by
    rw [hsplit]; simp
  have hq1 : B ((∑ p : ↑basis.toFinset, g (p, 0) • (p : V2 m × V2 m).1)
      + (∑ p : ↑basis.toFinset, g (p, 1) • (p : V2 m × V2 m).2)) ((q : V2 m × V2 m).1) = 0 := by
    rw [hsplit]; simp
  rw [map_add, LinearMap.add_apply, bform_finset_sum_left, bform_finset_sum_left] at hq2 hq1
  have hzero1 : (∑ p : ↑basis.toFinset,
      B (g (p, 0) • (p : V2 m × V2 m).1) ((q : V2 m × V2 m).1)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [bform_smul_left]
    by_cases hpq : p = q
    · rw [hpq, hB, mul_zero]
    · obtain ⟨a1, a2, a3, a4⟩ := horth p.1 (List.mem_toFinset.1 p.2) q.1
        (List.mem_toFinset.1 q.2) (fun e => hpq (Subtype.ext e))
      rw [a1, mul_zero]
  have hzero2' : (∑ p : ↑basis.toFinset,
      B (g (p, 1) • (p : V2 m × V2 m).2) ((q : V2 m × V2 m).2)) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [bform_smul_left]
    by_cases hpq : p = q
    · rw [hpq, hB, mul_zero]
    · obtain ⟨a1, a2, a3, a4⟩ := horth p.1 (List.mem_toFinset.1 p.2) q.1
        (List.mem_toFinset.1 q.2) (fun e => hpq (Subtype.ext e))
      rw [a4, mul_zero]
  have hone1 : (∑ p : ↑basis.toFinset,
      B (g (p, 0) • (p : V2 m × V2 m).1) ((q : V2 m × V2 m).2)) = g (q, 0) := by
    rw [Finset.sum_eq_single q]
    · rw [bform_smul_left, hnorm q.1 (List.mem_toFinset.1 q.2), mul_one]
    · intro p _ hpq
      rw [bform_smul_left]
      obtain ⟨a1, a2, a3, a4⟩ := horth p.1 (List.mem_toFinset.1 p.2) q.1
        (List.mem_toFinset.1 q.2) (fun e => hpq (Subtype.ext e))
      rw [a2, mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  have hone2 : (∑ p : ↑basis.toFinset,
      B (g (p, 1) • (p : V2 m × V2 m).2) ((q : V2 m × V2 m).1)) = g (q, 1) := by
    rw [Finset.sum_eq_single q]
    · rw [bform_smul_left, hq21 q, mul_one]
    · intro p _ hpq
      rw [bform_smul_left]
      obtain ⟨a1, a2, a3, a4⟩ := horth p.1 (List.mem_toFinset.1 p.2) q.1
        (List.mem_toFinset.1 q.2) (fun e => hpq (Subtype.ext e))
      rw [a3, mul_zero]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  rw [hzero1, hone2, zero_add] at hq1
  rw [hone1, hzero2', add_zero] at hq2
  fin_cases k
  · exact hq2
  · exact hq1

theorem sympFam_two_mul_length_le (hB : B.IsAlt) (h : SympFam B basis) :
    2 * basis.length ≤ m := by
  have hcard := (sympFam_indep_all hB h).fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_coe, List.toFinset_card_of_nodup h.1, Fintype.card_fin,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hcard
  omega

theorem length_two_mul_ge (hB : B.IsAlt) (h : SympFam B basis)
    (hc : ∀ u, proj B basis u = u) : m ≤ 2 * basis.length := by
  have hinj : Function.Injective (fun u : V2 m =>
      (fun p : ↑basis.toFinset => B u (p : V2 m × V2 m).2,
       fun p : ↑basis.toFinset => B u (p : V2 m × V2 m).1)) := by
    intro u w huw
    have h1 : proj B basis u = proj B basis w := by
      unfold proj
      refine sum_map_congr basis (fun p hp => ?_)
      have h2 := congrFun (congrArg Prod.fst huw) ⟨p, List.mem_toFinset.2 hp⟩
      have h3 := congrFun (congrArg Prod.snd huw) ⟨p, List.mem_toFinset.2 hp⟩
      simp only at h2 h3
      rw [h2, h3]
    rw [hc u, hc w] at h1
    exact h1
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_coe,
    List.toFinset_card_of_nodup h.1, ZMod.card, Fintype.card_fin] at hcard
  rw [← pow_add, show basis.length + basis.length = 2 * basis.length from by ring] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hcard

/-- The computed symplectic basis has exactly half the dimension as many pairs. -/
theorem sympBasis_length (hB : B.IsAlt) (hBn : B.Nondegenerate) :
    2 * (sympBasis B).length = m :=
  le_antisymm (sympFam_two_mul_length_le hB (sympFam_sympBasis B hB))
    (length_two_mul_ge hB (sympFam_sympBasis B hB) (proj_sympBasis hB hBn))

theorem sympBasis_length_eq {B' : LinearMap.BilinForm (ZMod 2) (V2 m)} (hB : B.IsAlt)
    (hBn : B.Nondegenerate) (hB' : B'.IsAlt) (hB'n : B'.Nondegenerate) :
    (sympBasis B).length = (sympBasis B').length := by
  have h1 := sympBasis_length hB hBn
  have h2 := sympBasis_length hB' hB'n
  omega

/-! ### The isometry between two symplectic bases -/

/-- The linear map that sends the `Br`-basis `q.1` to the `Bc`-basis `q.2`. -/
def isomFun (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    (l : List ((V2 m × V2 m) × (V2 m × V2 m))) (u : V2 m) : V2 m :=
  (l.map fun q => Br u q.1.2 • q.2.1 + Br u q.1.1 • q.2.2).sum

theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → V2 m) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; abel

theorem list_sum_map_smul {α : Type*} (l : List α) (c : ZMod 2) (f : α → V2 m) :
    (l.map (fun a => c • f a)).sum = c • (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, smul_add]

theorem isomFun_add (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    (l : List ((V2 m × V2 m) × (V2 m × V2 m))) (u w : V2 m) :
    isomFun Br l (u + w) = isomFun Br l u + isomFun Br l w := by
  unfold isomFun
  have h : ∀ q ∈ l, (Br (u + w) q.1.2 • q.2.1 + Br (u + w) q.1.1 • q.2.2) =
      (Br u q.1.2 • q.2.1 + Br u q.1.1 • q.2.2) + (Br w q.1.2 • q.2.1 + Br w q.1.1 • q.2.2) := by
    intro q _
    simp only [map_add, LinearMap.add_apply, add_smul]
    abel
  rw [sum_map_congr l h, list_sum_map_add]

theorem isomFun_smul (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    (l : List ((V2 m × V2 m) × (V2 m × V2 m))) (c : ZMod 2) (u : V2 m) :
    isomFun Br l (c • u) = c • isomFun Br l u := by
  unfold isomFun
  have h : ∀ q ∈ l, (Br (c • u) q.1.2 • q.2.1 + Br (c • u) q.1.1 • q.2.2) =
      c • (Br u q.1.2 • q.2.1 + Br u q.1.1 • q.2.2) := by
    intro q _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul]
    rw [← smul_add]
  rw [sum_map_congr l h, list_sum_map_smul]

theorem isomFun_apply_sum (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    (Bc : LinearMap.BilinForm (ZMod 2) (V2 m))
    (l : List ((V2 m × V2 m) × (V2 m × V2 m))) (u z : V2 m) :
    Bc (isomFun Br l u) z =
      (l.map (fun q => Bc (Br u q.1.2 • q.2.1 + Br u q.1.1 • q.2.2) z)).sum := by
  unfold isomFun
  rw [bform_sum_left Bc, List.map_map]
  rfl

theorem isomFun_pairing_left (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    (Bc : LinearMap.BilinForm (ZMod 2) (V2 m))
    (l : List ((V2 m × V2 m) × (V2 m × V2 m))) (u z : V2 m) :
    Bc (isomFun Br l u) z =
      (l.map (fun q => Br u q.1.2 * Bc q.2.1 z + Br u q.1.1 * Bc q.2.2 z)).sum := by
  rw [isomFun_apply_sum]
  rw [sum_map_congr l (g := fun q => Br u q.1.2 * Bc q.2.1 z + Br u q.1.1 * Bc q.2.2 z) ?_]
  intro q _
  rw [map_add, LinearMap.add_apply, bform_smul_left, bform_smul_left]

theorem isomFun_pairing_right (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    (Bc : LinearMap.BilinForm (ZMod 2) (V2 m))
    (l : List ((V2 m × V2 m) × (V2 m × V2 m))) (u z : V2 m) :
    Bc z (isomFun Br l u) =
      (l.map (fun q => Br u q.1.2 * Bc z q.2.1 + Br u q.1.1 * Bc z q.2.2)).sum := by
  unfold isomFun
  rw [bform_sum_right Bc, List.map_map]
  rw [sum_map_congr l (g := fun q => Br u q.1.2 * Bc z q.2.1 + Br u q.1.1 * Bc z q.2.2) ?_]
  intro q _
  change Bc z (Br u q.1.2 • q.2.1 + Br u q.1.1 • q.2.2) = _
  rw [map_add, bform_smul_right, bform_smul_right]

theorem nodup_map_inj {α β : Type*} {l : List α} {f : α → β} (h : (l.map f).Nodup) :
    ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, List.nodup_cons] at h
    obtain ⟨hxt, hnd⟩ := h
    intro a ha b hb hab
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (hab ▸ List.mem_map_of_mem hb') hxt
    · exact absurd (hab.symm ▸ List.mem_map_of_mem ha') hxt
    · exact ih hnd a ha' b hb' hab

theorem isomFun_coeff (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    {Bc : LinearMap.BilinForm (ZMod 2) (V2 m)} (hBc : Bc.IsAlt)
    {l : List ((V2 m × V2 m) × (V2 m × V2 m))} (hc : SympFam Bc (l.map Prod.snd))
    (hnd : l.Nodup) {q : (V2 m × V2 m) × (V2 m × V2 m)} (hq : q ∈ l) (w : V2 m) :
    Bc q.2.1 (isomFun Br l w) = Br w q.1.1 ∧ Bc q.2.2 (isomFun Br l w) = Br w q.1.2 := by
  rcases hc with ⟨hndc, hnormc, horthc⟩
  have hq2 : q.2 ∈ l.map Prod.snd := List.mem_map_of_mem hq
  have hq21 : Bc q.2.2 q.2.1 = 1 := by
    rw [← LinearMap.BilinForm.IsAlt.neg_eq hBc q.2.1 q.2.2, hnormc q.2 hq2]
    exact zmod2_neg 1
  have hzero1 : ∀ r ∈ l, r ≠ q → Br w r.1.2 * Bc q.2.1 r.2.1 + Br w r.1.1 * Bc q.2.1 r.2.2 = 0 := by
    intro r hr hrq
    have hr2 : r.2 ∈ l.map Prod.snd := List.mem_map_of_mem hr
    have hne : q.2 ≠ r.2 := fun e => hrq (nodup_map_inj hndc r hr q hq e.symm)
    obtain ⟨a1, a2, a3, a4⟩ := horthc q.2 hq2 r.2 hr2 hne
    rw [a1, a2, mul_zero, mul_zero, add_zero]
  have hzero2 : ∀ r ∈ l, r ≠ q → Br w r.1.2 * Bc q.2.2 r.2.1 + Br w r.1.1 * Bc q.2.2 r.2.2 = 0 := by
    intro r hr hrq
    have hr2 : r.2 ∈ l.map Prod.snd := List.mem_map_of_mem hr
    have hne : q.2 ≠ r.2 := fun e => hrq (nodup_map_inj hndc r hr q hq e.symm)
    obtain ⟨a1, a2, a3, a4⟩ := horthc q.2 hq2 r.2 hr2 hne
    rw [a3, a4, mul_zero, mul_zero, add_zero]
  have hq1 : Br w q.1.2 * Bc q.2.1 q.2.1 + Br w q.1.1 * Bc q.2.1 q.2.2 = Br w q.1.1 := by
    rw [hBc q.2.1, hnormc q.2 hq2, mul_zero, mul_one, zero_add]
  have hq2' : Br w q.1.2 * Bc q.2.2 q.2.1 + Br w q.1.1 * Bc q.2.2 q.2.2 = Br w q.1.2 := by
    rw [hq21, hBc q.2.2, mul_one, mul_zero, add_zero]
  constructor
  · rw [isomFun_pairing_right,
      sum_map_eq_single hnd (f := fun r => Br w r.1.2 * Bc q.2.1 r.2.1 + Br w r.1.1 * Bc q.2.1 r.2.2)
        hq hzero1, hq1]
  · rw [isomFun_pairing_right,
      sum_map_eq_single hnd (f := fun r => Br w r.1.2 * Bc q.2.2 r.2.1 + Br w r.1.1 * Bc q.2.2 r.2.2)
        hq hzero2, hq2']

theorem isomFun_pairing (Br : LinearMap.BilinForm (ZMod 2) (V2 m))
    (Bc : LinearMap.BilinForm (ZMod 2) (V2 m)) (hBr : Br.IsAlt) (hBc : Bc.IsAlt)
    {l : List ((V2 m × V2 m) × (V2 m × V2 m))}
    (hr : SympFam Br (l.map Prod.fst)) (hc : SympFam Bc (l.map Prod.snd)) (hnd : l.Nodup)
    (hcr : ∀ u, proj Br (l.map Prod.fst) u = u)
    (hcc : ∀ u, proj Bc (l.map Prod.snd) u = u) (u w : V2 m) :
    Bc (isomFun Br l u) (isomFun Br l w) = Br u w := by
  have hexp : Br u w = (l.map (fun q => Br u q.1.2 * Br w q.1.1 + Br u q.1.1 * Br w q.1.2)).sum := by
    rw [bform_expand hBr hr hcr u w, List.map_map]
    rfl
  rw [hexp, isomFun_pairing_left]
  exact sum_map_congr l (fun q hq => by
    rw [(isomFun_coeff Br hBc hc hnd hq w).1, (isomFun_coeff Br hBc hc hnd hq w).2])

/-! ### The isometry search -/

/-- The candidate isometry between the two Gram forms, or `none` when the two symplectic bases
have different lengths. -/
def findIsom2 (m : ℕ) (Gc Gr : Fin m → Fin m → ZMod 2) : Option (V2 m → V2 m) :=
  let br := BD Gr
  let bc := BD Gc
  let lr := sympBasis br
  let lc := sympBasis bc
  if lr.length = lc.length then some (isomFun br (lr.zip lc)) else none

theorem findIsom2_spec {m : ℕ} {Gc Gr : Fin m → Fin m → ZMod 2} {T : V2 m → V2 m}
    (h : findIsom2 m Gc Gr = some T) (hGc : (BD Gc).Nondegenerate)
    (hGr : (BD Gr).Nondegenerate) :
    (∀ u w, BD Gc (T u) (T w) = BD Gr u w) ∧ Function.Bijective T ∧
      (∀ u w, T (u + w) = T u + T w) ∧
      (∀ (c : ZMod 2) (u : V2 m), T (c • u) = c • T u) := by
  unfold findIsom2 at h
  dsimp only at h
  split at h
  · rename_i hlen
    cases h
    have hlr : (sympBasis (BD Gr)).length ≤ (sympBasis (BD Gc)).length := by omega
    have hls : (sympBasis (BD Gc)).length ≤ (sympBasis (BD Gr)).length := by omega
    have hfst : ((sympBasis (BD Gr)).zip (sympBasis (BD Gc))).map Prod.fst = sympBasis (BD Gr) :=
      List.map_fst_zip hlr
    have hsnd : ((sympBasis (BD Gr)).zip (sympBasis (BD Gc))).map Prod.snd = sympBasis (BD Gc) :=
      List.map_snd_zip hls
    have hr : SympFam (BD Gr) (((sympBasis (BD Gr)).zip (sympBasis (BD Gc))).map Prod.fst) := by
      rw [hfst]; exact sympFam_sympBasis _ (BD_isAlt Gr)
    have hc : SympFam (BD Gc) (((sympBasis (BD Gr)).zip (sympBasis (BD Gc))).map Prod.snd) := by
      rw [hsnd]; exact sympFam_sympBasis _ (BD_isAlt Gc)
    have hnd : ((sympBasis (BD Gr)).zip (sympBasis (BD Gc))).Nodup := List.Nodup.of_map _ hr.1
    have hcr : ∀ u, proj (BD Gr) (((sympBasis (BD Gr)).zip (sympBasis (BD Gc))).map Prod.fst) u = u :=
      fun u => by rw [hfst]; exact proj_sympBasis (BD_isAlt Gr) hGr u
    have hcc : ∀ u, proj (BD Gc) (((sympBasis (BD Gr)).zip (sympBasis (BD Gc))).map Prod.snd) u = u :=
      fun u => by rw [hsnd]; exact proj_sympBasis (BD_isAlt Gc) hGc u
    have hiso := isomFun_pairing (BD Gr) (BD Gc) (BD_isAlt Gr) (BD_isAlt Gc) hr hc hnd hcr hcc
    refine ⟨fun u w => hiso u w, ?_, fun u w => isomFun_add _ _ u w, fun c u => isomFun_smul _ _ c u⟩
    have hinj : Function.Injective
        (isomFun (BD Gr) ((sympBasis (BD Gr)).zip (sympBasis (BD Gc)))) := by
      intro u v huv
      have hzero : u - v = 0 := by
        refine hGr.1 (u - v) ?_
        intro z
        rw [map_sub, LinearMap.sub_apply,
          show BD Gr u z = BD Gc (isomFun (BD Gr) ((sympBasis (BD Gr)).zip (sympBasis (BD Gc))) u)
            (isomFun (BD Gr) ((sympBasis (BD Gr)).zip (sympBasis (BD Gc))) z) from (hiso u z).symm,
          show BD Gr v z = BD Gc (isomFun (BD Gr) ((sympBasis (BD Gr)).zip (sympBasis (BD Gc))) v)
            (isomFun (BD Gr) ((sympBasis (BD Gr)).zip (sympBasis (BD Gc))) z) from (hiso v z).symm,
          huv, sub_self]
      exact sub_eq_zero.1 hzero
    exact ⟨hinj, Finite.injective_iff_surjective.1 hinj⟩
  · exact absurd h (by simp)

theorem findIsom2_isSome {m : ℕ} {Gc Gr : Fin m → Fin m → ZMod 2}
    (hGc : (BD Gc).Nondegenerate) (hGr : (BD Gr).Nondegenerate) :
    ∃ T, findIsom2 m Gc Gr = some T := by
  have hlen : (sympBasis (BD Gr)).length = (sympBasis (BD Gc)).length :=
    sympBasis_length_eq (BD_isAlt Gr) hGr (BD_isAlt Gc) hGc
  unfold findIsom2
  rw [if_pos hlen]
  exact ⟨_, rfl⟩

end Y2Coord

end GaloisGroups.E2E.OuterSubs

import Mathlib
import GaloisGroups.ResolventPoint

/-!
# The separating integer `c` (Lemma 2.5, Section 3.3)

For a finite set `T` of elements of a field `L` and integers `c` and `d`, put
`φ_c(T) = ∑_{α ∈ T} ∑_{j=1}^{d} c^j α^j` (`phi d c T`). The proof of Lemma 2.5 uses `d = 2t` for
`t`-sets, and Section 3.3 uses `d = 2n`.

* `mem_iff_mem_of_powerSum_eq`, `exists_powerSum_ne`: two distinct finsets of the same size differ
  in some power sum `p_j(T) = ∑_{α ∈ T} α^j` with `1 ≤ j ≤ |T ∪ T'|`, in particular `j ≤ 2t`. The
  proof evaluates `X ∏_{u ≠ x} (X - u)` and works over every field.
* `phiPoly`, `eval_phiPoly`, `coeff_phiPoly`: `φ_c(T)` as a polynomial in `c` with coefficients
  `p_j(T)`.
* `exists_separating_nat`: for a finite family of distinct `t`-sets, indexed by `X`, and `d ≥ 2t`,
  some integer `1 ≤ c ≤ d·C(|X|, 2) + 1` makes `φ_c` injective on the family; this is the bound
  `c ≤ 2t·C(|Ω_t|, 2) + 1` of the paper, from `GaloisGroups.exists_nat_not_root`.
* `map_phi`, `phi_smul`: `σ(φ_c(T)) = φ_c(σ(T))` for every field homomorphism `σ`, in particular
  for the elements of a Galois group acting on finsets.
-/

namespace GaloisGroups

open Polynomial

section PowerSums

variable {L : Type*} [Field L] [DecidableEq L]

/-- If the power sums `p_1, …, p_N` of `T` and `T'` agree, where `N = |T ∪ T'|`, then `T` and `T'`
contain the same nonzero elements. -/
theorem mem_iff_mem_of_powerSum_eq {T T' : Finset L}
    (h : ∀ j ∈ Finset.Icc 1 (T ∪ T').card, ∑ a ∈ T, a ^ j = ∑ a ∈ T', a ^ j) {x : L}
    (hx : x ≠ 0) : x ∈ T ↔ x ∈ T' := by
  set U := T ∪ T' with hU
  by_cases hxU : x ∉ U
  · rw [Finset.mem_union, not_or] at hxU
    exact iff_of_false hxU.1 hxU.2
  rw [not_not] at hxU
  set N := U.card with hN
  have hN1 : 1 ≤ N := Finset.card_pos.2 ⟨x, hxU⟩
  -- the weights `w a = [a ∈ T] - [a ∈ T']`
  set w : L → L := fun a => (if a ∈ T then 1 else 0) - (if a ∈ T' then 1 else 0) with hw
  have hsum : ∀ j ∈ Finset.Icc 1 N, ∑ a ∈ U, w a * a ^ j = 0 := by
    intro j hj
    have h1 : ∀ a, w a * a ^ j = (if a ∈ T then a ^ j else 0) - (if a ∈ T' then a ^ j else 0) := by
      intro a
      simp only [hw, sub_mul, ite_mul, one_mul, zero_mul]
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem,
      Finset.inter_eq_right.2 Finset.subset_union_left,
      Finset.inter_eq_right.2 Finset.subset_union_right, h j hj, sub_self]
  -- the polynomial `P = X ∏_{u ∈ U, u ≠ x} (X - u)`
  set Q : L[X] := ∏ u ∈ U.erase x, (X - C u) with hQ
  set P : L[X] := X * Q with hP
  have hQmonic : Q.Monic := monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
  have hQdeg : Q.natDegree = N - 1 := by
    rw [hQ, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
    simp [Finset.card_erase_of_mem hxU, hN]
  have hPdeg : P.natDegree = N := by
    rw [hP, monic_X.natDegree_mul hQmonic, natDegree_X, hQdeg]
    omega
  have hP0 : P.coeff 0 = 0 := by rw [hP, coeff_X_mul_zero]
  have hevalP : ∀ a, P.eval a = a * ∏ u ∈ U.erase x, (a - u) := by
    intro a
    simp [hP, hQ, eval_prod]
  -- `∑_{a ∈ U} w a P(a) = 0`, expanding `P` in monomials
  have hzero : ∑ a ∈ U, w a * P.eval a = 0 := by
    have hlt : P.natDegree < N + 1 := by omega
    calc ∑ a ∈ U, w a * P.eval a
        = ∑ a ∈ U, ∑ i ∈ Finset.range (N + 1), P.coeff i * (w a * a ^ i) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [eval_eq_sum_range' hlt, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i ∈ Finset.range (N + 1), P.coeff i * ∑ a ∈ U, w a * a ^ i := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
      _ = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rcases Nat.eq_zero_or_pos i with rfl | hi0
          · rw [hP0, zero_mul]
          · rw [hsum i (Finset.mem_Icc.2 ⟨hi0, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)⟩),
              mul_zero]
  -- only the term `a = x` survives
  have hsingle : ∑ a ∈ U, w a * P.eval a = w x * P.eval x := by
    refine Finset.sum_eq_single_of_mem x hxU fun a ha hax => ?_
    rw [hevalP, Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hax, ha⟩) (sub_self a), mul_zero,
      mul_zero]
  have hPx : P.eval x ≠ 0 := by
    rw [hevalP]
    refine mul_ne_zero hx (Finset.prod_ne_zero_iff.2 fun u hu => ?_)
    exact sub_ne_zero.2 (Finset.ne_of_mem_erase hu).symm
  have hwx : w x = 0 := by
    have := hsingle ▸ hzero
    exact (mul_eq_zero.1 this).resolve_right hPx
  simp only [hw] at hwx
  by_cases h1 : x ∈ T <;> by_cases h2 : x ∈ T' <;> simp_all

/-- **Distinct sets of the same size differ in a power sum** `p_j` with `1 ≤ j ≤ |T ∪ T'|`; for
`t`-sets, `j ≤ 2t` (proof of Lemma 2.5). -/
theorem exists_powerSum_ne {T T' : Finset L} (hT : T.card = T'.card) (hne : T ≠ T') :
    ∃ j ∈ Finset.Icc 1 (T ∪ T').card, ∑ a ∈ T, a ^ j ≠ ∑ a ∈ T', a ^ j := by
  by_contra hcon
  push Not at hcon
  apply hne
  have key := fun x (hx : x ≠ 0) => mem_iff_mem_of_powerSum_eq hcon hx
  have herase : T.erase 0 = T'.erase 0 := by
    ext y
    by_cases hy : y = 0
    · simp [hy]
    · simp [Finset.mem_erase, hy, key y hy]
  ext x
  by_cases hx : x = 0
  · subst hx
    constructor
    · intro h0
      by_contra h0'
      have h := Finset.card_erase_add_one h0
      rw [herase, Finset.erase_eq_of_notMem h0'] at h
      omega
    · intro h0
      by_contra h0'
      have h := Finset.card_erase_add_one h0
      rw [← herase, Finset.erase_eq_of_notMem h0'] at h
      omega
  · exact key x hx

end PowerSums

section Phi

variable {L : Type*} [Field L]

/-- `φ_c(T) = ∑_{α ∈ T} ∑_{j=1}^{d} c^j α^j`. -/
def phi (d : ℕ) (c : L) (T : Finset L) : L :=
  ∑ a ∈ T, ∑ j ∈ Finset.Icc 1 d, c ^ j * a ^ j

/-- `φ_c(T)` as a polynomial in `c`: `∑_{j=1}^{d} p_j(T) c^j`. -/
noncomputable def phiPoly (d : ℕ) (T : Finset L) : L[X] :=
  ∑ j ∈ Finset.Icc 1 d, C (∑ a ∈ T, a ^ j) * X ^ j

theorem eval_phiPoly (d : ℕ) (c : L) (T : Finset L) : (phiPoly d T).eval c = phi d c T := by
  simp only [phiPoly, phi, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem coeff_phiPoly (d : ℕ) (T : Finset L) (n : ℕ) :
    (phiPoly d T).coeff n = if n ∈ Finset.Icc 1 d then ∑ a ∈ T, a ^ n else 0 := by
  simp only [phiPoly, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]

/-- For distinct sets of the same size `t` and `d ≥ 2t`, `φ_c(T) - φ_c(T')` is a nonzero polynomial
in `c` of degree at most `d`. -/
theorem phiPoly_sub_ne_zero [DecidableEq L] {T T' : Finset L} {t d : ℕ} (hT : T.card = t)
    (hT' : T'.card = t) (hd : 2 * t ≤ d) (hne : T ≠ T') :
    phiPoly d T - phiPoly d T' ≠ 0 ∧ (phiPoly d T - phiPoly d T').natDegree ≤ d := by
  refine ⟨fun h0 => ?_, ?_⟩
  · obtain ⟨j, hj, hpj⟩ := exists_powerSum_ne (hT.trans hT'.symm) hne
    have hjd : j ∈ Finset.Icc 1 d := by
      rw [Finset.mem_Icc] at hj ⊢
      exact ⟨hj.1, hj.2.trans ((Finset.card_union_le T T').trans (by omega))⟩
    have h := congrArg (fun P : L[X] => P.coeff j) h0
    simp only [coeff_sub, coeff_phiPoly, hjd, ↓reduceIte, coeff_zero] at h
    exact hpj (sub_eq_zero.1 h)
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    have hnd : n ∉ Finset.Icc 1 d := by
      rw [Finset.mem_Icc]
      omega
    simp only [coeff_sub, coeff_phiPoly, hnd, ↓reduceIte, sub_zero]

/-- **The separating integer** (proof of Lemma 2.5). Let `ν : X → Finset L` be an injective family of
`t`-sets and `d ≥ 2t`. Some integer `1 ≤ c ≤ d·C(|X|, 2) + 1` makes `x ↦ φ_c(ν x)` injective. -/
theorem exists_separating_nat [CharZero L] {X : Type*} [Fintype X] (ν : X → Finset L)
    (hν : Function.Injective ν) {t d : ℕ} (hcard : ∀ x, (ν x).card = t) (hd : 2 * t ≤ d) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ d * (Fintype.card X).choose 2 + 1 ∧
      Function.Injective fun x => phi d (c : L) (ν x) := by
  classical
  set D : X → X → L[X] := fun x y => phiPoly d (ν x) - phiPoly d (ν y) with hD
  have hDne : ∀ x y, x ≠ y → D x y ≠ 0 ∧ (D x y).natDegree ≤ d := fun x y hxy =>
    phiPoly_sub_ne_zero (hcard x) (hcard y) hd (hν.ne hxy)
  -- one difference polynomial for each unordered pair
  set Z : Finset (Sym2 X) := (Finset.univ : Finset X).offDiag.image (Function.uncurry Sym2.mk)
    with hZ
  set S : Finset L[X] := Z.image fun z => D (Quot.out z).1 (Quot.out z).2 with hS
  have hout : ∀ x y : X, Quot.out (s(x, y)) = (x, y) ∨ Quot.out (s(x, y)) = (y, x) := by
    intro x y
    have h : s((Quot.out (s(x, y))).1, (Quot.out (s(x, y))).2) = s((x, y).1, (x, y).2) :=
      Quot.out_eq _
    rcases Sym2.mk_eq_mk_iff.1 h with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
  have hSprop : ∀ P ∈ S, P ≠ 0 ∧ P.natDegree ≤ d := by
    intro P hP
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.1 hz
    have hne : x ≠ y := (Finset.mem_offDiag.1 hxy).2.2
    rcases hout x y with h | h
    · simp only [Function.uncurry_apply_pair, h]
      exact hDne x y hne
    · simp only [Function.uncurry_apply_pair, h]
      exact hDne y x hne.symm
  have hScard : S.card ≤ (Fintype.card X).choose 2 := by
    calc S.card ≤ Z.card := Finset.card_image_le
      _ = (Fintype.card X).choose 2 := by rw [hZ, Sym2.card_image_offDiag, Finset.card_univ]
  obtain ⟨c, hc, hroot⟩ := exists_nat_not_root S d hSprop
  rw [Finset.mem_Icc] at hc
  refine ⟨c, hc.1, hc.2.trans (by have := Nat.mul_le_mul_left d hScard; omega), ?_⟩
  intro x y hxy
  by_contra hne
  have hmem : D (Quot.out (s(x, y))).1 (Quot.out (s(x, y))).2 ∈ S :=
    Finset.mem_image.2 ⟨s(x, y), Finset.mem_image.2 ⟨(x, y), Finset.mem_offDiag.2
      ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, rfl⟩, rfl⟩
  have hev := hroot _ hmem
  have hxy' : phi d (c : L) (ν x) = phi d (c : L) (ν y) := hxy
  rcases hout x y with h | h
  · rw [h] at hev
    apply hev
    simp only [hD, eval_sub, eval_phiPoly, hxy', sub_self]
  · rw [h] at hev
    apply hev
    simp only [hD, eval_sub, eval_phiPoly, hxy', sub_self]

/-- `φ_c` commutes with field homomorphisms. -/
theorem map_phi {L' : Type*} [Field L'] [DecidableEq L'] (σ : L →+* L') (d c : ℕ)
    (T : Finset L) : σ (phi d (c : L) T) = phi d (c : L') (T.image σ) := by
  rw [phi, phi, Finset.sum_image fun a _ b _ h => σ.injective h, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_mul, map_pow, map_pow, map_natCast]

open scoped Pointwise in
/-- `φ_c` is equivariant for a Galois group acting on finsets. -/
theorem phi_smul {K : Type*} [Field K] [Algebra K L] [DecidableEq L] (σ : L ≃ₐ[K] L)
    (d c : ℕ) (T : Finset L) : σ (phi d (c : L) T) = phi d (c : L) (σ • T) := by
  have h := map_phi (σ : L →+* L) d c T
  rw [RingHom.coe_coe] at h
  rw [h, Finset.smul_finset_def]
  rfl

end Phi

end GaloisGroups

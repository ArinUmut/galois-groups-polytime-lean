import Mathlib.Algebra.Group.Graph
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic

/-!
# Socle certification: Goursat lifting and the numerical cores

`GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SocleCert`

This module formalizes the group-theoretic and numerical statements behind socle
certification: the Goursat lifting step of `prop:rd-affine`
(`research/paper_m8/sec_reduction.tex`) and the order estimates it uses, the numeric cores of
the alternating branches of `lem:rd-socle-cert`, and the affine-plane combinatorics of the
`2`-subspace actions over `F₂`, together with the corresponding items `V4 B-01` and `V4 B-02`
of the adversarial review.

## Main results

* `pointKernel`: `N₁ = {s : S | (s, 1) ∈ L} = L ⊓ (⊤ × ⊥)`, the kernel of the projection of
  `L ≤ S × B` to `B`.
* `pointKernel_normal`, `pointKernel_eq_bot_or_top`: `N₁` is normal in `S`, so for simple `S`
  it is `⊥` or `⊤`; `prod_top_bot_le_of_pointKernel_eq_top` is the first Goursat alternative.
* `goursat_lifting`: Goursat's tensor lifting.  If `L ≤ S × B` projects onto a simple `S`,
  then either `⊤ × ⊥ ≤ L`, or `L` is a subgroup of `B` (the second projection is injective on
  `L`) on which `S` is a quotient, `∃ f : L →* S, Surjective f`.  This is the paper's
  conclusion that `S` is a quotient of a subgroup of `PGL_b(Q)`.
* `graphHom`, `graphHom_graph`, `graphHom_injective`, `goursat_graph`: if both kernels of
  `L ≤ S × B` are trivial, then `L` is the graph of an injective homomorphism
  `φ : S →* B`.  The extra hypothesis is needed: `S = A₅`, `B = SL₂(5)` and
  `L = {(s, b) | b mod ±1 = s}` has trivial `N₁` and no embedding `S → B`.
* `six_mul_lt_of_sq_add_sq_add_two_lt_seven_mul`: the quadratic convexity theorem
  `a'^2 + b^2 + 2 > 7 a' b` with `2 ≤ b ≤ a'` forces `a' > 6 b`.
* `sq_add_sq_add_one_gt_seven_mul_imp`: the paper's form `a'^2 + b^2 + 1 > 7 a' b` with
  `1 ≤ b ≤ a'` forces `a' > 6 b`.
* `seven_mul_sub_sq_gt_six_mul`, `six_mul_le_six_mul_mul`, `six_mul_lt_seven_mul_sub_sq`:
  the factors of `Q^{7a'b - b^2} > Q^{6a'b} ≥ Q^{6a'}` for `1 ≤ b < a'`.
* `two_mul_add_two_pow_nine_lt_two_pow_seven_mul`: `(2k+2)^9 < 2^(7k)` for `k ≥ 10`.
* `pow_nine_gt_four_pow`: `n ≥ 2^k/(2k+2)` (written `2^k ≤ n (2k+2)`) gives `n^9 > 4^k`.
* `centralBinom_div_two_pow_nine_gt`: for `a ≥ 5` the count `n = binom(2a,a)/2` in the
  `b = 2` case satisfies `n^9 > 4^(2a)`.
* `doubleFactorial_odd_pow_nine_gt_four_pow`: `((2b-1)!!)^9 > 4^(2b)` for `b ≥ 3`.
* `pow_nine_gt_four_pow_two_mul`: `n ≥ (2b-1)!!`, `b ≥ 3` give `n^9 > 4^(2b)`, the core
  (`a = 2`) case of the `b ≥ 3` partition count.
* `add_self_eq_zero`: in a `ZMod 2`-module every element satisfies `v + v = 0`.
* `affineFourth_ne`: `x + y + z` differs from the three points of a `3`-subset.
* `IsAffine`, `affineFourth_mem`: every affine subspace `c + W` through `x`, `y`, `z` also
  contains `x + y + z`; this is the uniqueness of the affine plane through a `3`-subset.
* `affinePlaneSpan`, `affinePlane_subset_of_mem`: the plane `x + span{y-x, z-x}` is contained
  in every affine subspace through `x`, `y`, `z`, so it is the least one.
* `map_affineFourth`, `affine_map_eq_fourth`: an affine map `v ↦ L v + c₀` sends the fourth
  point to the fourth point of the images; if it fixes `x`, `y`, `z` it fixes `x + y + z`.

## References

* `research/paper_m8/sec_reduction.tex`, `prop:rd-affine` (the lifting step and
  `eq:rd-affine-order`), `lem:rd-socle-cert`.
* `research/paper_m8/ADVERSARIAL_REVIEW_V4_EXTERNAL.md`, items `B-01`, `B-02`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.Dispatch

/-! ## 1. Goursat's tensor lifting for a simple first factor -/

section Goursat

variable {S B : Type*} [Group S] [Group B]

/-- The first-coordinate kernel `N₁ = {s : S | (s, 1) ∈ L} = L ⊓ (⊤ × ⊥)` of a subgroup
`L ≤ S × B`. -/
def pointKernel (L : Subgroup (S × B)) : Subgroup S where
  carrier := {s | (s, 1) ∈ L}
  one_mem' := L.one_mem
  mul_mem' := by
    intro s t hs ht
    change (s * t, 1) ∈ L
    have h : (s, 1) * (t, 1) ∈ L := L.mul_mem hs ht
    simpa using h
  inv_mem' := by
    intro s hs
    change (s⁻¹, 1) ∈ L
    have h : (s, 1)⁻¹ ∈ L := L.inv_mem hs
    simpa using h

/-- Membership in the first-coordinate kernel. -/
theorem mem_pointKernel {L : Subgroup (S × B)} {s : S} : s ∈ pointKernel L ↔ (s, 1) ∈ L :=
  Iff.rfl

/-- `N₁` is exactly the intersection `L ⊓ (⊤ × ⊥)`, read on the first coordinate. -/
theorem mem_pointKernel_iff_mem_inf {L : Subgroup (S × B)} {s : S} :
    s ∈ pointKernel L ↔ (s, 1) ∈ L ⊓ Subgroup.prod (⊤ : Subgroup S) (⊥ : Subgroup B) := by
  rw [Subgroup.mem_inf, mem_pointKernel, Subgroup.mem_prod]
  simp

/-- Every element of `S` is the first coordinate of an element of `L` when `L` projects onto
`S`. -/
theorem exists_snd_of_proj_eq_top {L : Subgroup (S × B)} (hL : L.map (MonoidHom.fst S B) = ⊤)
    (t : S) : ∃ b : B, (t, b) ∈ L := by
  have h : t ∈ L.map (MonoidHom.fst S B) := by rw [hL]; exact Subgroup.mem_top t
  rw [Subgroup.mem_map] at h
  obtain ⟨⟨t', b⟩, hb, hst⟩ := h
  have hst' : t' = t := hst
  subst hst'
  exact ⟨b, hb⟩

/-- `N₁` is normal in `S` as soon as `L` projects onto `S`: conjugating `(s, 1)` by a lift
`(t, b) ∈ L` of `t` stays in `L`. -/
theorem pointKernel_normal (L : Subgroup (S × B)) (hL : L.map (MonoidHom.fst S B) = ⊤) :
    (pointKernel L).Normal := by
  refine ⟨fun s hs t => ?_⟩
  obtain ⟨b, hb⟩ := exists_snd_of_proj_eq_top hL t
  have hconj : (t, b) * (s, 1) * (t, b)⁻¹ ∈ L := L.mul_mem (L.mul_mem hb hs) (L.inv_mem hb)
  change (t * s * t⁻¹, 1) ∈ L
  simpa [mul_assoc] using hconj

/-- For simple `S`, the kernel `N₁` is trivial or everything. -/
theorem pointKernel_eq_bot_or_top [IsSimpleGroup S] (L : Subgroup (S × B))
    (hL : L.map (MonoidHom.fst S B) = ⊤) : pointKernel L = ⊥ ∨ pointKernel L = ⊤ :=
  (pointKernel_normal L hL).eq_bot_or_eq_top (pointKernel L)

/-- If `N₁ = ⊤`, then `L` contains `⊤ × ⊥`: the first Goursat alternative. -/
theorem prod_top_bot_le_of_pointKernel_eq_top (L : Subgroup (S × B))
    (h : pointKernel L = ⊤) : Subgroup.prod (⊤ : Subgroup S) (⊥ : Subgroup B) ≤ L := by
  rintro ⟨s, b⟩ hmem
  have hb : b = 1 := by
    have h2 : b ∈ (⊥ : Subgroup B) := (Subgroup.mem_prod.mp hmem).2
    exact Subgroup.mem_bot.mp h2
  subst hb
  have hs : s ∈ pointKernel L := by rw [h]; exact Subgroup.mem_top s
  exact hs

/-- If `N₁ = ⊥` then the second projection is injective on `L`. -/
theorem snd_injective_of_pointKernel_eq_bot (L : Subgroup (S × B)) (h : pointKernel L = ⊥) :
    Function.Injective fun x : L => x.1.2 := by
  rintro ⟨⟨s, b⟩, hx⟩ ⟨⟨s', b'⟩, hx'⟩ hbb
  simp only at hbb
  have hmem : (s⁻¹ * s', 1) ∈ L := by
    have h1 : (s, b)⁻¹ * (s', b') ∈ L := L.mul_mem (L.inv_mem hx) hx'
    simpa [hbb, mul_assoc] using h1
  have hker : s⁻¹ * s' ∈ pointKernel L := hmem
  rw [h] at hker
  have h1 : s⁻¹ * s' = 1 := by simpa using hker
  rw [inv_mul_eq_one] at h1
  exact Subtype.ext (Prod.ext h1 hbb)

/-- **Goursat's tensor lifting, simple case.**  If `L ≤ S × B` projects onto a simple group
`S`, then either `⊤ × ⊥ ≤ L`, or `L` is a subgroup of `B` (the second projection is injective)
of which `S` is a quotient.  Composing with the isomorphism `L ≃ π_B(L)` this says that `S` is
a quotient of a subgroup of `B`, which is the form used in `prop:rd-affine`. -/
theorem goursat_lifting [IsSimpleGroup S] (L : Subgroup (S × B))
    (hL : L.map (MonoidHom.fst S B) = ⊤) :
    Subgroup.prod (⊤ : Subgroup S) (⊥ : Subgroup B) ≤ L ∨
      ∃ f : L →* S, Function.Surjective f ∧ Function.Injective fun x : L => x.1.2 := by
  rcases pointKernel_eq_bot_or_top L hL with h | h
  · refine Or.inr ⟨(MonoidHom.fst S B).comp L.subtype, ?_,
      snd_injective_of_pointKernel_eq_bot L h⟩
    intro s
    obtain ⟨b, hb⟩ := exists_snd_of_proj_eq_top hL s
    exact ⟨⟨(s, b), hb⟩, rfl⟩
  · exact Or.inl (prod_top_bot_le_of_pointKernel_eq_top L h)

/-- The homomorphism `S →* B` attached to a subgroup `L ≤ S × B` whose second coordinates are
unique on `L`. -/
noncomputable def graphHom (L : Subgroup (S × B)) (hex : ∀ s : S, ∃ b : B, (s, b) ∈ L)
    (huniq : ∀ (s : S) (b b' : B), (s, b) ∈ L → (s, b') ∈ L → b = b') : S →* B where
  toFun s := Classical.choose (hex s)
  map_one' := by
    exact (huniq 1 _ 1 (Classical.choose_spec (hex 1)) L.one_mem)
  map_mul' s t := by
    have hs := Classical.choose_spec (hex s)
    have ht := Classical.choose_spec (hex t)
    have hst := Classical.choose_spec (hex (s * t))
    exact (huniq (s * t) _ _ hst (L.mul_mem hs ht))

/-- The value of `graphHom` is a point of `L`. -/
theorem graphHom_mem (L : Subgroup (S × B)) (hex : ∀ s : S, ∃ b : B, (s, b) ∈ L)
    (huniq : ∀ (s : S) (b b' : B), (s, b) ∈ L → (s, b') ∈ L → b = b') (s : S) :
    (s, graphHom L hex huniq s) ∈ L :=
  Classical.choose_spec (hex s)

/-- `L` is the graph of `graphHom` when the second coordinate is unique on `L`. -/
theorem graphHom_graph (L : Subgroup (S × B)) (hex : ∀ s : S, ∃ b : B, (s, b) ∈ L)
    (huniq : ∀ (s : S) (b b' : B), (s, b) ∈ L → (s, b') ∈ L → b = b') :
    L = (graphHom L hex huniq).graph := by
  ext ⟨s, b⟩
  rw [MonoidHom.mem_graph]
  constructor
  · intro hb
    exact (huniq s b _ hb (graphHom_mem L hex huniq s)).symm
  · intro hb
    have hpair : (s, b) = (s, graphHom L hex huniq s) := by rw [hb]
    rw [hpair]
    exact graphHom_mem L hex huniq s

/-- `graphHom` is injective when the first-coordinate kernel is trivial. -/
theorem graphHom_injective (L : Subgroup (S × B)) (hex : ∀ s : S, ∃ b : B, (s, b) ∈ L)
    (huniq : ∀ (s : S) (b b' : B), (s, b) ∈ L → (s, b') ∈ L → b = b')
    (h : pointKernel L = ⊥) : Function.Injective (graphHom L hex huniq) := by
  intro s t hst
  have hs := graphHom_mem L hex huniq s
  have ht := graphHom_mem L hex huniq t
  have hmem : (s⁻¹ * t, 1) ∈ L := by
    have h1 : (s, graphHom L hex huniq s)⁻¹ * (t, graphHom L hex huniq t) ∈ L :=
      L.mul_mem (L.inv_mem hs) ht
    have heq : (graphHom L hex huniq s)⁻¹ * graphHom L hex huniq t = 1 := by
      rw [hst, inv_mul_cancel]
    simpa [heq, mul_assoc] using h1
  have hker : s⁻¹ * t ∈ pointKernel L := hmem
  rw [h] at hker
  have h1 : s⁻¹ * t = 1 := by simpa using hker
  rwa [inv_mul_eq_one] at h1

/-- **Goursat, graph form.**  If `L ≤ S × B` projects onto the simple group `S` and both the
first- and the second-coordinate kernels of `L` are trivial, then `L` is the graph of an
injective homomorphism `φ : S →* B`. -/
theorem goursat_graph [IsSimpleGroup S] (L : Subgroup (S × B))
    (hL : L.map (MonoidHom.fst S B) = ⊤) (h1 : pointKernel L = ⊥)
    (h2 : L ⊓ Subgroup.prod (⊥ : Subgroup S) (⊤ : Subgroup B) = ⊥) :
    ∃ φ : S →* B, Function.Injective φ ∧ L = φ.graph := by
  classical
  have hex : ∀ s : S, ∃ b : B, (s, b) ∈ L := exists_snd_of_proj_eq_top hL
  have huniq : ∀ (s : S) (b b' : B), (s, b) ∈ L → (s, b') ∈ L → b = b' := by
    intro s b b' hb hb'
    have hmem : (1, b⁻¹ * b') ∈ L := by
      have hh : (s, b)⁻¹ * (s, b') ∈ L := L.mul_mem (L.inv_mem hb) hb'
      simpa [mul_assoc] using hh
    have hmem2 : (1, b⁻¹ * b') ∈ L ⊓ Subgroup.prod (⊥ : Subgroup S) (⊤ : Subgroup B) :=
      ⟨hmem, Subgroup.mem_prod.mpr ⟨Subgroup.mem_bot.mpr rfl, Subgroup.mem_top _⟩⟩
    rw [h2] at hmem2
    have hpair : (1, b⁻¹ * b') = (1, 1) := by simpa using hmem2
    have hval : b⁻¹ * b' = 1 := congrArg Prod.snd hpair
    rwa [inv_mul_eq_one] at hval
  exact ⟨graphHom L hex huniq, graphHom_injective L hex huniq h1, graphHom_graph L hex huniq⟩

end Goursat

/-! ## 2. Quadratic convexity of the order estimate -/

section Quadratic

/-- **Quadratic convexity.**  For integers `2 ≤ b ≤ a'`, the order inequality
`a'^2 + b^2 + 2 > 7 a' b` forces `a' > 6 b`.  This is the key step of `prop:rd-affine`
that lets the larger tensor factor be named. -/
theorem six_mul_lt_of_sq_add_sq_add_two_lt_seven_mul (a' b : ℤ) (hb : 2 ≤ b) (hba : b ≤ a')
    (h : a'^2 + b^2 + 2 > 7*a'*b) : 6*b < a' := by
  by_contra hle
  have hle' : a' ≤ 6*b := by omega
  have h1 : 0 ≤ (a' - b) * (6*b - a') := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg b]

/-- The paper's form of the same convexity step: `a'^2 + b^2 + 1 > 7 a' b` with `1 ≤ b ≤ a'`
forces `a' > 6 b` (`eq:rd-affine-order`). -/
theorem sq_add_sq_add_one_gt_seven_mul_imp (a' b : ℤ) (hb : 1 ≤ b) (hba : b ≤ a')
    (h : a'^2 + b^2 + 1 > 7*a'*b) : 6*b < a' := by
  by_contra hle
  have hle' : a' ≤ 6*b := by omega
  have h1 : 0 ≤ (a' - b) * (6*b - a') := mul_nonneg (by omega) (by omega)
  nlinarith [sq_nonneg b]

/-- `7 a' b - b^2 > 6 a' b` for `1 ≤ b < a'`, i.e. the exponent estimate
`Q^{7a'b - b^2} > Q^{6a'b}`. -/
theorem seven_mul_sub_sq_gt_six_mul (a' b : ℤ) (hb : 1 ≤ b) (hba : b < a') :
    6*a'*b < 7*a'*b - b^2 := by
  nlinarith [mul_pos (show (0:ℤ) < b by omega) (show (0:ℤ) < a' - b by omega)]

/-- `6 a' b ≥ 6 a'` for `a' ≥ 0`, `b ≥ 1`, i.e. the exponent estimate `Q^{6a'b} ≥ Q^{6a'}`. -/
theorem six_mul_le_six_mul_mul (a' b : ℤ) (ha : 0 ≤ a') (hb : 1 ≤ b) : 6*a' ≤ 6*a'*b := by
  nlinarith [mul_nonneg ha (show (0:ℤ) ≤ b - 1 by omega)]

/-- The chained order estimate `7 a' b - b^2 > 6 a'` of `eq:rd-affine-h`. -/
theorem six_mul_lt_seven_mul_sub_sq (a' b : ℤ) (ha : 0 ≤ a') (hb : 1 ≤ b) (hba : b < a') :
    6*a' < 7*a'*b - b^2 := by
  have h1 := seven_mul_sub_sq_gt_six_mul a' b hb hba
  have h2 := six_mul_le_six_mul_mul a' b ha hb
  linarith

end Quadratic

/-! ## 3. The numeric cores of the alternating branches -/

section Powers

/-- The doubling estimate `(2k+2)^9 < 2^(7k)` for `k ≥ 10`, proved by induction from `k = 10`
with `(2k+4) * 11 ≤ (2k+2) * 12` and `12^9 ≤ 128 * 11^9`. -/
theorem two_mul_add_two_pow_nine_lt_two_pow_seven_mul (k : ℕ) (hk : 10 ≤ k) :
    (2*k+2)^9 < 2^(7*k) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have haux : (2*(k+1)+2)^9 ≤ 128 * (2*k+2)^9 := by
      have h1 : (2*(k+1)+2) * 11 ≤ (2*k+2) * 12 := by omega
      have h2 : (12:ℕ)^9 ≤ 128 * 11^9 := by norm_num
      have h3 : ((2*(k+1)+2) * 11)^9 ≤ ((2*k+2) * 12)^9 := Nat.pow_le_pow_left h1 9
      rw [mul_pow, mul_pow] at h3
      have h4 : (2*k+2)^9 * (12:ℕ)^9 ≤ (2*k+2)^9 * (128 * 11^9) :=
        Nat.mul_le_mul_left _ h2
      have h5 : (2*(k+1)+2)^9 * 11^9 ≤ 128 * (2*k+2)^9 * 11^9 := by
        calc (2*(k+1)+2)^9 * 11^9 ≤ (2*k+2)^9 * 12^9 := h3
          _ ≤ (2*k+2)^9 * (128 * 11^9) := h4
          _ = 128 * (2*k+2)^9 * 11^9 := by ring
      exact Nat.le_of_mul_le_mul_right h5 (by norm_num)
    calc (2*(k+1)+2)^9 ≤ 128 * (2*k+2)^9 := haux
      _ < 128 * 2^(7*k) := (Nat.mul_lt_mul_left (by norm_num)).mpr ih
      _ = 2^(7*(k+1)) := by
          rw [show (128:ℕ) = 2^7 by norm_num, ← pow_add]
          congr 1
          ring

/-- The transfer step: a lower bound `n ≥ 2^k/(2k+2)`, written `2^k ≤ n * (2k+2)`, gives
`n^9 > 4^k` for `k ≥ 10`. -/
theorem pow_nine_gt_four_pow {n k : ℕ} (hk : 10 ≤ k) (hn : 2^k ≤ n * (2*k+2)) :
    n^9 > 4^k := by
  have hlt := two_mul_add_two_pow_nine_lt_two_pow_seven_mul k hk
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0, zero_mul] at hn
      exact absurd hn (Nat.pow_pos (by norm_num)).not_ge
    · exact hpos
  have h1 : (2:ℕ)^(9*k) ≤ n^9 * (2*k+2)^9 := by
    have h := Nat.pow_le_pow_left hn 9
    rw [mul_pow, ← pow_mul] at h
    rw [show k * 9 = 9 * k by ring] at h
    exact h
  have h2 : n^9 * (2*k+2)^9 < n^9 * 2^(7*k) :=
    Nat.mul_lt_mul_of_pos_left hlt (pow_pos hnpos 9)
  have h3 : (2:ℕ)^(9*k) < n^9 * 2^(7*k) := lt_of_le_of_lt h1 h2
  have h4 : (4:ℕ)^k * 2^(7*k) = 2^(9*k) := by
    have h4a : (4:ℕ)^k = 2^(2*k) := by
      rw [show (4:ℕ) = 2^2 by norm_num, pow_mul]
    have h4b : (2:ℕ)^(9*k) = 2^(2*k) * 2^(7*k) := by
      rw [show 9*k = 2*k+7*k by ring, pow_add]
    rw [h4a, h4b]
  rw [← h4] at h3
  exact Nat.lt_of_mul_lt_mul_right h3

/-- The `b = 2` case of the count: for `a ≥ 5` the number `n = binom(2a,a)/2 = centralBinom a / 2`
satisfies `n^9 > 4^(2a)`. -/
theorem centralBinom_div_two_pow_nine_gt (a : ℕ) (ha : 5 ≤ a) :
    (Nat.centralBinom a / 2)^9 > 4^(2*a) := by
  have hk : 10 ≤ 2*a := by omega
  have h2dvd : 2 ∣ Nat.centralBinom a := Nat.two_dvd_centralBinom_of_one_le (by omega)
  have hsplit : Nat.centralBinom a = 2 * (Nat.centralBinom a / 2) := by
    rw [mul_comm]
    exact (Nat.div_mul_cancel h2dvd).symm
  have h4 : 4^a ≤ (2*a+1) * Nat.centralBinom a :=
    Nat.four_pow_le_two_mul_add_one_mul_centralBinom a
  have hpow : (2:ℕ)^(2*a) = 4^a := by
    rw [show (4:ℕ) = 2^2 by norm_num, pow_mul]
  refine pow_nine_gt_four_pow hk ?_
  rw [hpow]
  have hmid : (2*a+1) * Nat.centralBinom a = (2*a+1) * (2 * (Nat.centralBinom a / 2)) := by
    conv_lhs => rw [hsplit]
  calc 4^a ≤ (2*a+1) * Nat.centralBinom a := h4
    _ = (2*a+1) * (2 * (Nat.centralBinom a / 2)) := hmid
    _ = Nat.centralBinom a / 2 * (2*(2*a)+2) := by ring

/-- `((2b-1)!!)^9 > 4^(2b)` for `b ≥ 3`, by induction with the step
`(2b+1)!! = (2b+1) · (2b-1)!!` and `(2b+1)^9 ≥ 7^9 ≥ 16`. -/
theorem doubleFactorial_odd_pow_nine_gt_four_pow {b : ℕ} (hb : 3 ≤ b) :
    (Nat.doubleFactorial (2*b-1))^9 > 4^(2*b) := by
  induction b, hb using Nat.le_induction with
  | base => norm_num [Nat.doubleFactorial]
  | succ b hb ih =>
    have hstep : Nat.doubleFactorial (2*(b+1)-1) = (2*b+1) * Nat.doubleFactorial (2*b-1) := by
      have h2b : 2*b-1+2 = 2*b+1 := by omega
      rw [show 2*(b+1)-1 = 2*b+1 by omega, ← h2b, Nat.doubleFactorial_add_two]
    rw [hstep, mul_pow]
    have hgoal : 4^(2*(b+1)) = 16 * 4^(2*b) := by
      rw [show 2*(b+1) = 2*b+2 by omega, pow_add]
      ring
    rw [hgoal]
    have ha : 16 ≤ (2*b+1)^9 := by
      have h1 : (7:ℕ)^9 ≤ (2*b+1)^9 := Nat.pow_le_pow_left (by omega) 9
      have h2 : (16:ℕ) ≤ 7^9 := by norm_num
      exact le_trans h2 h1
    have h16 : 16 * 4^(2*b) < 16 * (Nat.doubleFactorial (2*b-1))^9 :=
      (Nat.mul_lt_mul_left (by norm_num)).mpr ih
    have hle : 16 * (Nat.doubleFactorial (2*b-1))^9 ≤
        (2*b+1)^9 * (Nat.doubleFactorial (2*b-1))^9 := Nat.mul_le_mul_right _ ha
    exact lt_of_lt_of_le h16 hle

/-- The `b ≥ 3` core case `a = 2` of the uniform-partition count: `n ≥ (2b-1)!!` gives
`n^9 > 4^(2b)`.  For `a > 2` the count `n` itself grows with `a`, so this is the binding case
formalized here. -/
theorem pow_nine_gt_four_pow_two_mul {n b : ℕ} (hb : 3 ≤ b)
    (hn : Nat.doubleFactorial (2*b-1) ≤ n) : n^9 > 4^(2*b) := by
  have h1 : (Nat.doubleFactorial (2*b-1))^9 ≤ n^9 := Nat.pow_le_pow_left hn 9
  have h2 := doubleFactorial_odd_pow_nine_gt_four_pow hb
  omega

end Powers

/-! ## 4. Affine planes over `F₂` and the `2`-subspace actions -/

section Affine

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

/-- In a `ZMod 2`-module every element is its own negative, so `v + v = 0`. -/
theorem add_self_eq_zero (v : V) : v + v = 0 := by
  have h : (2 : ZMod 2) • v = 0 := by
    rw [show (2 : ZMod 2) = 0 by decide, zero_smul]
  have h' : (2 : ZMod 2) • v = v + v := by
    rw [show (2 : ZMod 2) = 1 + 1 by decide, add_smul, one_smul]
  rwa [h'] at h

/-- In characteristic two, `u + v = 0` forces `u = v`. -/
theorem eq_of_add_eq_zero {u v : V} (h : u + v = 0) : u = v := by
  calc u = -v := eq_neg_of_add_eq_zero_left h
    _ = v := (eq_neg_of_add_eq_zero_right (add_self_eq_zero v)).symm

/-- The fourth point `x + y + z` of the affine plane through `x`, `y`, `z`. -/
def affineFourth (x y z : V) : V := x + y + z

/-- The fourth point differs from the three given ones. -/
theorem affineFourth_ne {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    affineFourth x y z ≠ x ∧ affineFourth x y z ≠ y ∧ affineFourth x y z ≠ z := by
  have hx : affineFourth x y z ≠ x := by
    intro h
    have h' : x + (y + z) = x + 0 := by rw [add_zero, ← add_assoc]; exact h
    exact hyz (eq_of_add_eq_zero (add_left_cancel h'))
  have hy : affineFourth x y z ≠ y := by
    intro h
    simp only [affineFourth] at h
    have h' : y + (x + z) = y + 0 := by
      rw [add_zero]
      rw [show y + (x + z) = x + y + z from by abel, h]
    exact hxz (eq_of_add_eq_zero (add_left_cancel h'))
  have hz : affineFourth x y z ≠ z := by
    intro h
    simp only [affineFourth] at h
    have h' : z + (x + y) = z + 0 := by
      rw [add_zero]
      rw [show z + (x + y) = x + y + z from by abel, h]
    exact hxy (eq_of_add_eq_zero (add_left_cancel h'))
  exact ⟨hx, hy, hz⟩

/-- A subset of `V` is affine when it is a coset `c + W` of a submodule. -/
def IsAffine (A : Set V) : Prop := ∃ (W : Submodule (ZMod 2) V) (c : V), A = {v | v - c ∈ W}

/-- In characteristic two, `(x - c) + (y - c) + (z - c) = x + y + z - c`. -/
theorem sub_add_sub_add_sub {c x y z : V} :
    (x - c) + (y - c) + (z - c) = x + y + z - c := by
  have hneg : -c = c := (eq_neg_of_add_eq_zero_left (add_self_eq_zero c)).symm
  have hcc : c + c + c = c := by rw [add_self_eq_zero c, zero_add]
  calc (x - c) + (y - c) + (z - c) = x + y + z + (c + c + c) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg]; abel
    _ = x + y + z + c := by rw [hcc]
    _ = x + y + z - c := by rw [sub_eq_add_neg, hneg]

/-- **Uniqueness of the affine plane through a `3`-subset.**  Every affine subspace that
contains `x`, `y` and `z` also contains `x + y + z`. -/
theorem affineFourth_mem {A : Set V} (hA : IsAffine A) {x y z : V}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) : affineFourth x y z ∈ A := by
  obtain ⟨W, c, rfl⟩ := hA
  simp only [Set.mem_ofPred_eq] at hx hy hz ⊢
  have hsum : (x - c) + (y - c) + (z - c) ∈ W := W.add_mem (W.add_mem hx hy) hz
  rwa [sub_add_sub_add_sub] at hsum

/-- The direction space `span{y - x, z - x}` of the affine plane through `x`, `y`, `z`. -/
def affinePlaneSpan (x y z : V) : Submodule (ZMod 2) V :=
  Submodule.span (ZMod 2) {y - x, z - x}

/-- The affine plane `x + span{y-x, z-x}` is affine. -/
theorem affinePlane_isAffine (x y z : V) : IsAffine {v | v - x ∈ affinePlaneSpan x y z} :=
  ⟨affinePlaneSpan x y z, x, rfl⟩

/-- The three points lie in their affine plane. -/
theorem mem_affinePlane (x y z : V) : x ∈ {v | v - x ∈ affinePlaneSpan x y z} ∧
    y ∈ {v | v - x ∈ affinePlaneSpan x y z} ∧ z ∈ {v | v - x ∈ affinePlaneSpan x y z} := by
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp only [Set.mem_ofPred_eq]
    exact Submodule.subset_span (by simp)
  · simp only [Set.mem_ofPred_eq]
    exact Submodule.subset_span (by simp)

/-- The fourth point lies in the affine plane. -/
theorem affineFourth_mem_plane (x y z : V) :
    affineFourth x y z ∈ {v | v - x ∈ affinePlaneSpan x y z} := by
  simp only [Set.mem_ofPred_eq, affineFourth]
  have : x + y + z - x = (y - x) + (z - x) := by
    have hneg : -x = x := (eq_neg_of_add_eq_zero_left (add_self_eq_zero x)).symm
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, hneg]; abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.subset_span (by simp))
    (Submodule.subset_span (by simp))

/-- **Leastness.**  The affine plane `x + span{y-x, z-x}` is contained in every affine subspace
that contains `x`, `y` and `z`: the plane is determined by the `3`-subset. -/
theorem affinePlane_subset_of_mem {A : Set V} (hA : IsAffine A) {x y z : V}
    (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    {v | v - x ∈ affinePlaneSpan x y z} ⊆ A := by
  obtain ⟨W, c, hA'⟩ := hA
  subst hA'
  intro v hv
  simp only [Set.mem_ofPred_eq] at hv hx hy hz ⊢
  have hyx : y - x ∈ W := by
    have : y - x = (y - c) - (x - c) := by abel
    rw [this]
    exact W.sub_mem hy hx
  have hzx : z - x ∈ W := by
    have : z - x = (z - c) - (x - c) := by abel
    rw [this]
    exact W.sub_mem hz hx
  have hspan : affinePlaneSpan x y z ≤ W :=
    Submodule.span_le.mpr (by rintro w (rfl | rfl) <;> assumption)
  have : v - c = (v - x) + (x - c) := by abel
  rw [this]
  exact W.add_mem (hspan hv) hx

/-- An affine map `v ↦ L v + c₀` carries the fourth point to the fourth point of the images. -/
theorem map_affineFourth (L : V →ₗ[ZMod 2] V) (c₀ x y z : V) :
    L (affineFourth x y z) + c₀ = affineFourth (L x + c₀) (L y + c₀) (L z + c₀) := by
  have hc : c₀ + c₀ + c₀ = c₀ := by rw [add_self_eq_zero c₀, zero_add]
  unfold affineFourth
  rw [map_add, map_add]
  calc L x + L y + L z + c₀ = L x + L y + L z + (c₀ + c₀ + c₀) := by rw [hc]
    _ = L x + c₀ + (L y + c₀) + (L z + c₀) := by abel

/-- An affine map that fixes `x`, `y`, `z` fixes the fourth point `x + y + z`. -/
theorem affine_map_eq_fourth (L : V →ₗ[ZMod 2] V) (c₀ : V) {x y z : V}
    (hx : L x + c₀ = x) (hy : L y + c₀ = y) (hz : L z + c₀ = z) :
    L (affineFourth x y z) + c₀ = affineFourth x y z := by
  rw [map_affineFourth, hx, hy, hz]

end Affine

end GaloisGroups.E2E.Primitive.PaperCore.Dispatch

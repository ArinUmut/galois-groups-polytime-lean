import Mathlib

/-!
# Projective and affine spaces from their lines (Lemmas 4.6 and 4.7)

Let `V` be a vector space over a division ring `K`. A point `c` of the projective space `ℙ K V` lies
on the line through `a` and `b` if `c ⊆ a + b` as subspaces of `V` (`OnLine a b c`).

* Linear space axioms: `onLine_left`, `onLine_right`, and `onLine_unique` (two distinct points lie
  on exactly one line); `exists_third_point` (every line has at least three points).
* `veblen_young`: if the lines `ac` and `bd` meet, then the lines `ab` and `cd` meet.
* `card_line`: over a finite field with `q` elements a line has `q + 1` points; `card_affine_line`:
  an affine line has `q` points.
* `projF2Equiv`, `onLine_F2`, `onLine_F2_rep`: over `ZMod 2` the points are the nonzero vectors, and
  the line through two points `x` and `y` consists of `x`, `y` and `x + y`.
* Projective closure of an affine space. In `ℙ K (K × V)` put `affPt x = [1 : x]` and
  `infPt v = [0 : v]`. Then `affPt` is injective (`affPt_injective`); every point is an affine point
  or a point at infinity, and not both (`affPt_or_infPt`, `affPt_ne_infPt`); three affine points are
  collinear in `V` if and only if their images are collinear (`onLine_affPt_iff`); and the line
  through `[1 : x]` and `[1 : y]` consists of the points `[1 : x + s (y - x)]` and the single point
  at infinity `[0 : y - x]` (`onLine_affine_line`). Two directions give the same point at infinity
  if and only if they are proportional (`infPt_eq_iff`), so the points at infinity are the parallel
  classes of lines.
* Recognition over `𝔽₂`. A *projective triple system* (`IsProjectiveTriple`) is a third-point map
  `t : Ω → Ω → Ω` (the line through `x ≠ y` is `{x, y, t x y}`) satisfying the axioms of a Steiner
  triple system and the Veblen–Young axiom. `isProjectiveTriple_iff`: this holds if and only if `t` is
  `(x, y) ↦ x + y` on the nonzero vectors of a `ZMod 2`-vector space, up to a bijection; the vector
  space is `Option Ω` with zero `none` and addition given by `t` (`IsProjectiveTriple.addCommGroup`,
  `IsProjectiveTriple.module`). `isProjectiveTriple_iff_projective`: equivalently, there is a
  bijection `Ω ≃ ℙ (ZMod 2) V` that maps the lines `{x, y, t x y}` onto the projective lines.
-/

namespace GaloisGroups

open Projectivization

open scoped LinearAlgebra.Projectivization

section Projective

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The point `c` lies on the line through `a` and `b`. -/
def OnLine (a b c : ℙ K V) : Prop := c.submodule ≤ a.submodule ⊔ b.submodule

theorem mem_span_sup_iff {u v w : V} :
    w ∈ (K ∙ u) ⊔ (K ∙ v) ↔ ∃ s t : K, s • u + t • v = w := by
  rw [Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, rfl⟩
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨s, t, rfl⟩
  · rintro ⟨s, t, rfl⟩
    exact ⟨s • u, Submodule.mem_span_singleton.2 ⟨s, rfl⟩,
      t • v, Submodule.mem_span_singleton.2 ⟨t, rfl⟩, rfl⟩

theorem onLine_iff {a b c : ℙ K V} :
    OnLine a b c ↔ ∃ s t : K, s • a.rep + t • b.rep = c.rep := by
  rw [OnLine, submodule_eq c, submodule_eq a, submodule_eq b,
    Submodule.span_singleton_le_iff_mem, mem_span_sup_iff]

theorem onLine_mk_iff {u v w : V} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    OnLine (mk K u hu) (mk K v hv) (mk K w hw) ↔ ∃ s t : K, s • u + t • v = w := by
  rw [OnLine, submodule_mk, submodule_mk, submodule_mk, Submodule.span_singleton_le_iff_mem,
    mem_span_sup_iff]

theorem onLine_left (a b : ℙ K V) : OnLine a b a := le_sup_left

theorem onLine_right (a b : ℙ K V) : OnLine a b b := le_sup_right

/-- Representatives of distinct points are linearly independent. -/
theorem eq_zero_of_ne {a b : ℙ K V} (hab : a ≠ b) {s t : K} (h : s • a.rep + t • b.rep = 0) :
    s = 0 ∧ t = 0 :=
  LinearIndependent.pair_iff.1 (linearIndependent_pair_iff_ne.2 hab) s t h

/-- **Every line has a third point**: `[a + b]` lies on the line through `a ≠ b` and differs from
both. -/
theorem exists_third_point {a b : ℙ K V} (hab : a ≠ b) :
    ∃ c, OnLine a b c ∧ c ≠ a ∧ c ≠ b := by
  have hne : a.rep + b.rep ≠ 0 := by
    intro h
    have h1 : (1 : K) • a.rep + (1 : K) • b.rep = 0 := by rw [one_smul, one_smul]; exact h
    exact one_ne_zero (eq_zero_of_ne hab h1).1
  refine ⟨mk K (a.rep + b.rep) hne, ?_, ?_, ?_⟩
  · rw [OnLine, submodule_mk, Submodule.span_singleton_le_iff_mem, submodule_eq a, submodule_eq b,
      mem_span_sup_iff]
    exact ⟨1, 1, by rw [one_smul, one_smul]⟩
  · intro h
    have h' : mk K (a.rep + b.rep) hne = mk K a.rep a.rep_ne_zero := h.trans (mk_rep a).symm
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff K _ _ hne a.rep_ne_zero).1 h'
    have h2 : (1 - (u : K)) • a.rep + (1 : K) • b.rep = 0 := by
      rw [sub_smul, one_smul, one_smul, ← Units.smul_def, hu]; abel
    exact one_ne_zero (eq_zero_of_ne hab h2).2
  · intro h
    have h' : mk K (a.rep + b.rep) hne = mk K b.rep b.rep_ne_zero := h.trans (mk_rep b).symm
    obtain ⟨u, hu⟩ := (mk_eq_mk_iff K _ _ hne b.rep_ne_zero).1 h'
    have h2 : (1 : K) • a.rep + (1 - (u : K)) • b.rep = 0 := by
      rw [sub_smul, one_smul, one_smul, ← Units.smul_def, hu]; abel
    exact one_ne_zero (eq_zero_of_ne hab h2).1

/-- The line through two distinct points is a plane of `V`. -/
theorem finrank_sup_eq_two {a b : ℙ K V} (hab : a ≠ b) :
    Module.finrank K ↥(a.submodule ⊔ b.submodule) = 2 := by
  have hli := linearIndependent_pair_iff_ne.2 hab
  have h1 : a.submodule ⊔ b.submodule = Submodule.span K (Set.range ![a.rep, b.rep]) := by
    rw [Matrix.range_cons_cons_empty, Submodule.span_insert, submodule_eq a, submodule_eq b]
  rw [h1, finrank_span_eq_card hli, Fintype.card_fin]

/-- **Two distinct points lie on exactly one line**: if `a ≠ b` both lie on the line `cd`, then the
lines `ab` and `cd` have the same points. -/
theorem onLine_unique {a b c d : ℙ K V} (hab : a ≠ b) (hcd : c ≠ d)
    (ha : OnLine c d a) (hb : OnLine c d b) (p : ℙ K V) : OnLine a b p ↔ OnLine c d p := by
  have hle : a.submodule ⊔ b.submodule ≤ c.submodule ⊔ d.submodule := sup_le ha hb
  have heq : a.submodule ⊔ b.submodule = c.submodule ⊔ d.submodule :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_sup_eq_two hab, finrank_sup_eq_two hcd])
  unfold OnLine
  rw [heq]

/-- **Veblen–Young axiom.** If the lines `ac` and `bd` meet, then the lines `ab` and `cd` meet. -/
theorem veblen_young {a b c d : ℙ K V} (hab : a ≠ b) (hcd : c ≠ d)
    (h : ∃ p, OnLine a c p ∧ OnLine b d p) : ∃ p, OnLine a b p ∧ OnLine c d p := by
  obtain ⟨p, hp1, hp2⟩ := h
  obtain ⟨α, γ, h1⟩ := onLine_iff.1 hp1
  obtain ⟨β, δ, h2⟩ := onLine_iff.1 hp2
  have h12 : α • a.rep + γ • c.rep = β • b.rep + δ • d.rep := h1.trans h2.symm
  by_cases hq : α • a.rep - β • b.rep = 0
  · exfalso
    have hab' : α • a.rep + (-β) • b.rep = 0 := by rw [neg_smul, ← sub_eq_add_neg]; exact hq
    obtain ⟨hα, hβ⟩ := eq_zero_of_ne hab hab'
    have hβ' : β = 0 := neg_eq_zero.1 hβ
    rw [hα, hβ', zero_smul, zero_smul, zero_add, zero_add] at h12
    have hcd' : γ • c.rep + (-δ) • d.rep = 0 := by rw [h12, neg_smul, add_neg_cancel]
    obtain ⟨hγ, -⟩ := eq_zero_of_ne hcd hcd'
    apply p.rep_ne_zero
    rw [← h1, hα, hγ, zero_smul, zero_smul, add_zero]
  · refine ⟨mk K (α • a.rep - β • b.rep) hq, ?_, ?_⟩
    · rw [OnLine, submodule_mk, Submodule.span_singleton_le_iff_mem, submodule_eq a,
        submodule_eq b, mem_span_sup_iff]
      exact ⟨α, -β, by rw [neg_smul, ← sub_eq_add_neg]⟩
    · rw [OnLine, submodule_mk, Submodule.span_singleton_le_iff_mem, submodule_eq c,
        submodule_eq d, mem_span_sup_iff]
      refine ⟨-γ, δ, ?_⟩
      rw [neg_smul]
      calc -(γ • c.rep) + δ • d.rep = (β • b.rep + δ • d.rep) - β • b.rep - γ • c.rep := by abel
        _ = (α • a.rep + γ • c.rep) - β • b.rep - γ • c.rep := by rw [h12]
        _ = α • a.rep - β • b.rep := by abel


/-! ### Number of points on a line -/

theorem add_smul_ne_zero {a b : ℙ K V} (hab : a ≠ b) (s : K) : a.rep + s • b.rep ≠ 0 := by
  intro h
  have h1 : (1 : K) • a.rep + s • b.rep = 0 := by rw [one_smul]; exact h
  exact one_ne_zero (eq_zero_of_ne hab h1).1

/-- Parametrization of the line through `a ≠ b`: `none ↦ b` and `some s ↦ [a + s b]`. -/
noncomputable def linePoint {a b : ℙ K V} (hab : a ≠ b) : Option K → {c : ℙ K V // OnLine a b c}
  | none => ⟨b, onLine_right a b⟩
  | some s => ⟨mk K (a.rep + s • b.rep) (add_smul_ne_zero hab s), by
      rw [OnLine, submodule_mk, Submodule.span_singleton_le_iff_mem, submodule_eq a,
        submodule_eq b, mem_span_sup_iff]
      exact ⟨1, s, by rw [one_smul]⟩⟩

theorem linePoint_bijective {a b : ℙ K V} (hab : a ≠ b) : Function.Bijective (linePoint hab) := by
  constructor
  · intro o o' h
    have hv := congrArg Subtype.val h
    rcases o with _ | s <;> rcases o' with _ | s'
    · rfl
    · exfalso
      have h1 : mk K b.rep b.rep_ne_zero = mk K (a.rep + s' • b.rep) (add_smul_ne_zero hab s') :=
        (mk_rep b).trans hv
      obtain ⟨u, hu⟩ := (mk_eq_mk_iff K _ _ _ _).1 h1
      have h2 : (u : K) • a.rep + ((u : K) * s' - 1) • b.rep = 0 := by
        calc (u : K) • a.rep + ((u : K) * s' - 1) • b.rep
            = (u : K) • (a.rep + s' • b.rep) - b.rep := by
              rw [sub_smul, one_smul, mul_smul, smul_add]; abel
          _ = 0 := by rw [← Units.smul_def, hu, sub_self]
      exact u.ne_zero (eq_zero_of_ne hab h2).1
    · exfalso
      have h1 : mk K (a.rep + s • b.rep) (add_smul_ne_zero hab s) = mk K b.rep b.rep_ne_zero :=
        hv.trans (mk_rep b).symm
      obtain ⟨u, hu⟩ := (mk_eq_mk_iff K _ _ _ _).1 h1
      have h2 : (1 : K) • a.rep + (s - (u : K)) • b.rep = 0 := by
        rw [one_smul, sub_smul, ← Units.smul_def, hu]; abel
      exact one_ne_zero (eq_zero_of_ne hab h2).1
    · have h1 : mk K (a.rep + s • b.rep) (add_smul_ne_zero hab s) =
          mk K (a.rep + s' • b.rep) (add_smul_ne_zero hab s') := hv
      obtain ⟨u, hu⟩ := (mk_eq_mk_iff K _ _ _ _).1 h1
      have h2 : ((u : K) - 1) • a.rep + ((u : K) * s' - s) • b.rep = 0 := by
        rw [sub_smul, sub_smul, one_smul, mul_smul]
        calc (u : K) • a.rep - a.rep + ((u : K) • s' • b.rep - s • b.rep)
            = (u : K) • (a.rep + s' • b.rep) - (a.rep + s • b.rep) := by rw [smul_add]; abel
          _ = 0 := by rw [← Units.smul_def, hu, sub_self]
      obtain ⟨hu1, hs⟩ := eq_zero_of_ne hab h2
      rw [sub_eq_zero.1 hu1, one_mul] at hs
      rw [sub_eq_zero.1 hs]
  · rintro ⟨c, hc⟩
    obtain ⟨α, β, h⟩ := onLine_iff.1 hc
    by_cases hα : α = 0
    · rw [hα, zero_smul, zero_add] at h
      have hβ : β ≠ 0 := by
        rintro rfl
        rw [zero_smul] at h
        exact c.rep_ne_zero h.symm
      refine ⟨none, Subtype.ext ?_⟩
      show b = c
      rw [← mk_rep b, ← mk_rep c, mk_eq_mk_iff']
      refine ⟨β⁻¹, ?_⟩
      rw [← h, smul_smul, inv_mul_cancel₀ hβ, one_smul]
    · refine ⟨some (α⁻¹ * β), Subtype.ext ?_⟩
      show mk K (a.rep + (α⁻¹ * β) • b.rep) _ = c
      rw [← mk_rep c, mk_eq_mk_iff']
      refine ⟨α⁻¹, ?_⟩
      rw [← h, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- A projective line over a field with `q` elements has `q + 1` points. -/
theorem card_line [Finite K] {a b : ℙ K V} (hab : a ≠ b) :
    Nat.card {c : ℙ K V // OnLine a b c} = Nat.card K + 1 := by
  rw [← Nat.card_eq_of_bijective _ (linePoint_bijective hab), Finite.card_option]

end Projective

/-! ### The case of `ZMod 2` -/

section F2

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

theorem zmod2_units_smul (u : (ZMod 2)ˣ) (w : W) : u • w = w := by
  have h01 : ∀ e : ZMod 2, e ≠ 0 → e = 1 := by decide
  rw [Units.smul_def, h01 _ u.ne_zero, one_smul]

theorem mk_eq_mk_F2 {v w : W} (hv : v ≠ 0) (hw : w ≠ 0) :
    mk (ZMod 2) v hv = mk (ZMod 2) w hw ↔ v = w := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [← hu, zmod2_units_smul]
  · rintro rfl
    exact ⟨1, one_smul _ _⟩

/-- Over `ZMod 2`, the points of the projective space are the nonzero vectors. -/
noncomputable def projF2Equiv : {w : W // w ≠ 0} ≃ ℙ (ZMod 2) W where
  toFun w := mk (ZMod 2) w.1 w.2
  invFun p := ⟨p.rep, p.rep_ne_zero⟩
  left_inv w := Subtype.ext ((mk_eq_mk_F2 _ w.2).1 (mk_rep _))
  right_inv p := mk_rep p

/-- Over `ZMod 2`, the line through `x` and `y` consists of `x`, `y` and `x + y`. -/
theorem onLine_F2 {x y z : W} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    OnLine (mk (ZMod 2) x hx) (mk (ZMod 2) y hy) (mk (ZMod 2) z hz) ↔
      z = x ∨ z = y ∨ z = x + y := by
  rw [onLine_mk_iff]
  have h01 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  constructor
  · rintro ⟨s, t, rfl⟩
    rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl
    · exact (hz (by simp)).elim
    · right; left; simp
    · left; simp
    · right; right; simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
    · exact ⟨1, 1, by simp⟩

/-- Over `ZMod 2`, the representative of `[v]` is `v`. -/
theorem rep_mk_F2 {v : W} (hv : v ≠ 0) : (mk (ZMod 2) v hv).rep = v :=
  (mk_eq_mk_F2 _ hv).1 (mk_rep _)

theorem projF2Equiv_rep (w : {w : W // w ≠ 0}) : (projF2Equiv w).rep = w.1 := rep_mk_F2 w.2

theorem eq_of_rep_eq_F2 {p q : ℙ (ZMod 2) W} (h : p.rep = q.rep) : p = q := by
  rw [← mk_rep p, ← mk_rep q]
  exact (mk_eq_mk_F2 _ _).2 h

/-- Over `ZMod 2`, in terms of representatives: `r` lies on the line through `p` and `q` if and
only if its representative is that of `p`, that of `q`, or their sum. -/
theorem onLine_F2_rep (p q r : ℙ (ZMod 2) W) :
    OnLine p q r ↔ r.rep = p.rep ∨ r.rep = q.rep ∨ r.rep = p.rep + q.rep := by
  rw [onLine_iff]
  have h01 : ∀ e : ZMod 2, e = 0 ∨ e = 1 := by decide
  constructor
  · rintro ⟨s, t, h⟩
    rcases h01 s with rfl | rfl <;> rcases h01 t with rfl | rfl
    · exact (r.rep_ne_zero (by rw [← h]; simp)).elim
    · right; left; rw [← h]; simp
    · left; rw [← h]; simp
    · right; right; rw [← h]; simp
  · rintro (h | h | h)
    · exact ⟨1, 0, by rw [h]; simp⟩
    · exact ⟨0, 1, by rw [h]; simp⟩
    · exact ⟨1, 1, by rw [h]; simp⟩

end F2

/-! ### Projective closure of an affine space -/

section Affine

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

omit [Module K V] in
theorem pair_one_ne_zero (x : V) : ((1 : K), x) ≠ 0 :=
  fun h => one_ne_zero (congrArg Prod.fst h)

omit [Module K V] in
theorem pair_zero_ne_zero {v : V} (hv : v ≠ 0) : ((0 : K), v) ≠ 0 :=
  fun h => hv (congrArg Prod.snd h)

variable (K) in
/-- The affine point `x ∈ V` as the projective point `[1 : x]` of `ℙ K (K × V)`. -/
def affPt (x : V) : ℙ K (K × V) := mk K ((1 : K), x) (pair_one_ne_zero x)

variable (K) in
/-- The point at infinity `[0 : v]` of a direction `v ≠ 0`. -/
def infPt {v : V} (hv : v ≠ 0) : ℙ K (K × V) := mk K ((0 : K), v) (pair_zero_ne_zero hv)

theorem affPt_injective : Function.Injective (affPt K (V := V)) := by
  intro x y h
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff K _ _ _ _).1 h
  simp only [Units.smul_def, Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk.injEq] at hu
  rw [hu.1, one_smul] at hu
  exact hu.2.symm

theorem affPt_ne_infPt (x : V) {v : V} (hv : v ≠ 0) : affPt K x ≠ infPt K hv := by
  intro h
  obtain ⟨u, hu⟩ := (mk_eq_mk_iff K _ _ _ _).1 h
  simp only [Units.smul_def, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq] at hu
  exact zero_ne_one hu.1

/-- Every point of `ℙ K (K × V)` is an affine point `[1 : x]` or a point at infinity `[0 : v]`. -/
theorem affPt_or_infPt (p : ℙ K (K × V)) :
    (∃ x, p = affPt K x) ∨ ∃ (v : V) (hv : v ≠ 0), p = infPt K hv := by
  induction p using Projectivization.ind with
  | h w hw =>
    obtain ⟨l, v⟩ := w
    by_cases hl : l = 0
    · subst hl
      have hv : v ≠ 0 := fun h => hw (by rw [h]; rfl)
      exact Or.inr ⟨v, hv, rfl⟩
    · refine Or.inl ⟨l⁻¹ • v, ?_⟩
      rw [affPt, mk_eq_mk_iff]
      refine ⟨Units.mk0 l hl, ?_⟩
      simp [Units.smul_def, smul_smul, mul_inv_cancel₀ hl]

/-- Three affine points are collinear in `V` if and only if their images in `ℙ K (K × V)` are
collinear. -/
theorem onLine_affPt_iff {x y z : V} :
    OnLine (affPt K x) (affPt K y) (affPt K z) ↔ ∃ s : K, z = x + s • (y - x) := by
  rw [affPt, affPt, affPt, onLine_mk_iff]
  constructor
  · rintro ⟨s, t, h⟩
    simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    refine ⟨t, ?_⟩
    rw [← h2, eq_sub_of_add_eq h1, sub_smul, one_smul, smul_sub]
    abel
  · rintro ⟨s, rfl⟩
    refine ⟨1 - s, s, Prod.ext ?_ ?_⟩
    · simp
    · simp only [Prod.snd_add, Prod.smul_snd]
      rw [sub_smul, one_smul, smul_sub]
      abel

/-- Two directions give the same point at infinity if and only if they are proportional. -/
theorem infPt_eq_iff {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    infPt K hv = infPt K hw ↔ ∃ s : K, s ≠ 0 ∧ s • w = v := by
  rw [infPt, infPt, mk_eq_mk_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨u, u.ne_zero, ?_⟩
    simp only [Units.smul_def, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq] at hu
    exact hu.2
  · rintro ⟨s, hs, rfl⟩
    refine ⟨Units.mk0 s hs, ?_⟩
    simp [Units.smul_def]

/-- **The projective line through two affine points.** For `x ≠ y`, the points of the line through
`[1 : x]` and `[1 : y]` are the points `[1 : x + s (y - x)]` and the point at infinity
`[0 : y - x]`. -/
theorem onLine_affine_line {x y : V} (hxy : x ≠ y) (p : ℙ K (K × V)) :
    OnLine (affPt K x) (affPt K y) p ↔
      (∃ s : K, p = affPt K (x + s • (y - x))) ∨ p = infPt K (sub_ne_zero.2 hxy.symm) := by
  rcases affPt_or_infPt p with ⟨z, rfl⟩ | ⟨w, hw, rfl⟩
  · rw [onLine_affPt_iff]
    constructor
    · rintro ⟨s, rfl⟩
      exact Or.inl ⟨s, rfl⟩
    · rintro (⟨s, hs⟩ | h)
      · exact ⟨s, affPt_injective hs⟩
      · exact absurd h (affPt_ne_infPt z _)
  · have key : OnLine (affPt K x) (affPt K y) (infPt K hw) ↔ ∃ t : K, t • (y - x) = w := by
      rw [affPt, affPt, infPt, onLine_mk_iff]
      constructor
      · rintro ⟨s, t, h⟩
        simp only [Prod.smul_mk, smul_eq_mul, mul_one, Prod.mk_add_mk, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        refine ⟨t, ?_⟩
        rw [← h2, eq_neg_of_add_eq_zero_left h1, neg_smul, smul_sub]
        abel
      · rintro ⟨t, rfl⟩
        refine ⟨-t, t, Prod.ext (by simp) ?_⟩
        simp only [Prod.snd_add, Prod.smul_snd]
        rw [neg_smul, smul_sub]
        abel
    rw [key]
    constructor
    · rintro ⟨t, ht⟩
      right
      rw [infPt_eq_iff]
      refine ⟨t, ?_, ht⟩
      rintro rfl
      rw [zero_smul] at ht
      exact hw ht.symm
    · rintro (⟨s, hs⟩ | h)
      · exact absurd hs.symm (affPt_ne_infPt _ hw)
      · obtain ⟨t, -, ht⟩ := (infPt_eq_iff hw _).1 h
        exact ⟨t, ht⟩


/-- An affine line over a field with `q` elements has `q` points. -/
theorem card_affine_line [Finite K] {x y : V} (hxy : x ≠ y) :
    Nat.card (Set.range fun s : K => x + s • (y - x)) = Nat.card K := by
  apply Nat.card_range_of_injective
  intro s s' h
  have h' : x + s • (y - x) = x + s' • (y - x) := h
  exact smul_left_injective K (sub_ne_zero.2 hxy.symm) (add_left_cancel h')

end Affine

/-! ### Projective triple systems -/

section TripleSystem

universe u

variable {Ω : Type u}

/-- The line through `x` and `y` for the third-point map `t`. -/
def tline (t : Ω → Ω → Ω) (x y : Ω) : Set Ω := {x, y, t x y}

/-- A projective triple system: a Steiner triple system, given by its third-point map, satisfying
the Veblen–Young axiom. -/
structure IsProjectiveTriple (t : Ω → Ω → Ω) : Prop where
  ne_left : ∀ x y, x ≠ y → t x y ≠ x
  ne_right : ∀ x y, x ≠ y → t x y ≠ y
  comm : ∀ x y, t x y = t y x
  third : ∀ x y, x ≠ y → t x (t x y) = y
  veblen : ∀ a b c d, a ≠ b → c ≠ d → a ≠ c → b ≠ d →
    (∃ p, p ∈ tline t a c ∧ p ∈ tline t b d) → ∃ p, p ∈ tline t a b ∧ p ∈ tline t c d

variable {t : Ω → Ω → Ω}

theorem IsProjectiveTriple.third' (h : IsProjectiveTriple t) {x y : Ω} (hxy : x ≠ y) :
    t y (t x y) = x := by
  rw [h.comm x y]; exact h.third y x (Ne.symm hxy)

theorem IsProjectiveTriple.third_left (h : IsProjectiveTriple t) {x y : Ω} (hxy : x ≠ y) :
    t (t x y) x = y := by
  rw [h.comm]; exact h.third x y hxy

theorem IsProjectiveTriple.third_right (h : IsProjectiveTriple t) {x y : Ω} (hxy : x ≠ y) :
    t (t x y) y = x := by
  rw [h.comm]; exact h.third' hxy

/-- **The Fano condition.** For non-collinear points `x, y, z`, the line through `t x y` and `z`
and the line through `x` and `t y z` have the same third point. The proof uses the
Veblen–Young condition. -/
theorem IsProjectiveTriple.assoc_core (h : IsProjectiveTriple t) {x y z : Ω}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) (hz : z ≠ t x y) :
    t (t x y) z = t x (t y z) := by
  have hxa : x ≠ t x y := (h.ne_left x y hxy).symm
  have haz : t x y ≠ z := fun e => hz e.symm
  have hbz : t y z ≠ z := h.ne_right y z hyz
  have hxb : x ≠ t y z := by
    intro e
    apply hz
    have h1 : t y x = z := by rw [e, h.third y z hyz]
    rw [← h1, h.comm]
  have hy1 : y ∈ tline t x (t x y) := by
    simp only [tline, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr (Or.inr (h.third x y hxy).symm)
  have hy2 : y ∈ tline t (t y z) z := by
    simp only [tline, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact Or.inr (Or.inr (h.third_right hyz).symm)
  obtain ⟨p, hp1, hp2⟩ := h.veblen x (t y z) (t x y) z hxb haz hxa hbz ⟨y, hy1, hy2⟩
  simp only [tline, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
  rcases hp1 with hp | hp | hp <;> rw [hp] at hp2
  · -- `p = x`
    exfalso
    rcases hp2 with e | e | e
    · exact hxa e
    · exact hxz e
    · have h1 : t (t x y) x = t (t x y) (t (t x y) z) := congrArg (t (t x y)) e
      rw [h.third _ _ haz, h.third_left hxy] at h1
      exact hyz h1
  · -- `p = t y z`
    exfalso
    rcases hp2 with e | e | e
    · apply hxz
      rw [← h.third' hxy, ← e, h.third y z hyz]
    · exact hbz e
    · apply h.ne_right x y hxy
      have h1 : t z (t y z) = y := h.third' hyz
      rw [e, h.comm z, h.third_right haz] at h1
      exact h1
  · -- `p = t x (t y z)`
    rcases hp2 with e | e | e
    · exfalso
      apply h.ne_left y z hyz
      rw [← h.third x _ hxb, e, h.third x y hxy]
    · exfalso
      apply hxy
      have h1 : t x (t x (t y z)) = t x z := congrArg (t x) e
      rw [h.third x _ hxb] at h1
      rw [← h.third' hxz, ← h1, h.third' hyz]
    · exact e.symm

/-! ### The group on `Option Ω` -/

section Group

variable [DecidableEq Ω]

/-- Addition on `Option Ω` defined by a third-point map: `none` is zero, `x + x = none`, and
`x + y = t x y` for `x ≠ y`. -/
def tadd (t : Ω → Ω → Ω) : Option Ω → Option Ω → Option Ω
  | none, b => b
  | some x, none => some x
  | some x, some y => if x = y then none else some (t x y)

variable (t) in
theorem tadd_none_left (b : Option Ω) : tadd t none b = b := rfl

variable (t) in
theorem tadd_none_right (a : Option Ω) : tadd t a none = a := by
  cases a <;> rfl

variable (t) in
theorem tadd_self (a : Option Ω) : tadd t a a = none := by
  cases a <;> simp [tadd]

variable (t) in
theorem tadd_some_ne {x y : Ω} (hxy : x ≠ y) : tadd t (some x) (some y) = some (t x y) := by
  simp [tadd, hxy]

theorem IsProjectiveTriple.tadd_comm (h : IsProjectiveTriple t) (a b : Option Ω) :
    tadd t a b = tadd t b a := by
  rcases a with _ | x <;> rcases b with _ | y
  · rfl
  · rfl
  · rfl
  · by_cases hxy : x = y
    · subst hxy; rfl
    · rw [tadd_some_ne t hxy, tadd_some_ne t (Ne.symm hxy), h.comm]

theorem IsProjectiveTriple.tadd_assoc (h : IsProjectiveTriple t) (a b c : Option Ω) :
    tadd t (tadd t a b) c = tadd t a (tadd t b c) := by
  rcases a with _ | x
  · rfl
  rcases b with _ | y
  · rfl
  rcases c with _ | z
  · rw [tadd_none_right, tadd_none_right]
  by_cases hxy : x = y
  · subst hxy
    rw [tadd_self]
    by_cases hxz : x = z
    · subst hxz; rw [tadd_self, tadd_none_right]; rfl
    · rw [tadd_some_ne t hxz, tadd_some_ne t (h.ne_left x z hxz).symm, h.third x z hxz]; rfl
  rw [tadd_some_ne t hxy]
  by_cases hz : z = t x y
  · subst hz
    rw [tadd_self, tadd_some_ne t (h.ne_right x y hxy).symm, h.third' hxy, tadd_self]
  rw [tadd_some_ne t (Ne.symm hz)]
  by_cases hyz : y = z
  · subst hyz
    rw [tadd_self, tadd_none_right, h.third_right hxy]
  rw [tadd_some_ne t hyz]
  by_cases hxb : x = t y z
  · exfalso
    apply hz
    have h1 : t y x = z := by rw [hxb, h.third y z hyz]
    rw [← h1, h.comm]
  rw [tadd_some_ne t hxb]
  by_cases hxz : x = z
  · subst hxz
    rw [h.third_left hxy, h.comm y x, h.third x y hxy]
  · rw [h.assoc_core hxy hyz hxz hz]

/-- The abelian group of exponent `2` on `Option Ω` defined by a projective triple system. -/
abbrev IsProjectiveTriple.addCommGroup (h : IsProjectiveTriple t) : AddCommGroup (Option Ω) :=
  letI : Zero (Option Ω) := ⟨none⟩
  letI : Add (Option Ω) := ⟨tadd t⟩
  letI : Neg (Option Ω) := ⟨id⟩
  { add := tadd t
    zero := none
    neg := id
    add_assoc := h.tadd_assoc
    zero_add := tadd_none_left t
    add_zero := tadd_none_right t
    nsmul := nsmulRec
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := zsmulRec
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl
    neg_add_cancel := tadd_self t
    add_comm := h.tadd_comm }

/-- The `ZMod 2`-vector space structure on `Option Ω` defined by a projective triple system. -/
abbrev IsProjectiveTriple.module (h : IsProjectiveTriple t) :
    letI := h.addCommGroup; Module (ZMod 2) (Option Ω) :=
  letI := h.addCommGroup
  AddCommGroup.zmodModule (n := 2) (fun x => by rw [two_nsmul]; exact tadd_self t x)

/-- In the group defined by a projective triple system, the sum of two distinct points is the third
point of their line. -/
theorem IsProjectiveTriple.some_add_some (h : IsProjectiveTriple t) {x y : Ω} (hxy : x ≠ y) :
    letI := h.addCommGroup; (some x + some y : Option Ω) = some (t x y) :=
  tadd_some_ne t hxy

end Group

/-! ### Characterization -/

/-- **Coordinatization of projective triple systems.** A third-point map `t` on `Ω` is a projective
triple system if and only if there are a vector space `V` over `ZMod 2` and a bijection `e` from `Ω`
onto the nonzero vectors of `V` such that `e (t x y) = e x + e y` whenever `x ≠ y`. -/
theorem isProjectiveTriple_iff [DecidableEq Ω] (t : Ω → Ω → Ω) :
    IsProjectiveTriple t ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod 2) V) (e : Ω ≃ {v : V // v ≠ 0}),
        ∀ x y, x ≠ y → (e (t x y) : V) = e x + e y := by
  constructor
  · intro h
    refine ⟨Option Ω, h.addCommGroup, h.module, ?_, ?_⟩
    · exact
        { toFun := fun x => ⟨some x, Option.some_ne_none x⟩
          invFun := fun v => v.1.get (Option.ne_none_iff_isSome.1 v.2)
          left_inv := fun x => rfl
          right_inv := fun v => Subtype.ext (Option.some_get _) }
    · intro x y hxy
      exact (h.some_add_some hxy).symm
  · rintro ⟨V, _, _, e, he⟩
    have h2 : ∀ v : V, v + v = 0 := by
      intro v
      have h1 : ((1 : ZMod 2) + 1) • v = 0 := by
        rw [show ((1 : ZMod 2) + 1) = 0 from rfl, zero_smul]
      rwa [add_smul, one_smul] at h1
    have hinj : ∀ x y, (e x : V) = e y → x = y := fun x y hxy => e.injective (Subtype.ext hxy)
    have hne : ∀ x, (e x : V) ≠ 0 := fun x => (e x).2
    have ne_left : ∀ x y, x ≠ y → t x y ≠ x := by
      intro x y hxy hx
      apply hne y
      have h1 := he x y hxy
      rw [hx] at h1
      calc (e y : V) = e x + (e x + e y) := by rw [← add_assoc, h2, zero_add]
        _ = 0 := by rw [← h1, h2]
    have ne_right : ∀ x y, x ≠ y → t x y ≠ y := by
      intro x y hxy hy
      apply hne x
      have h1 := he x y hxy
      rw [hy] at h1
      calc (e x : V) = (e x + e y) + e y := by rw [add_assoc, h2, add_zero]
        _ = 0 := by rw [← h1, h2]
    have hadd : ∀ x y, x ≠ y → (e (t x y) : V) = e x + e y := he
    refine ⟨ne_left, ne_right, ?_, ?_, ?_⟩
    · intro x y
      by_cases hxy : x = y
      · rw [hxy]
      · apply hinj
        rw [hadd x y hxy, hadd y x (Ne.symm hxy), add_comm]
    · intro x y hxy
      apply hinj
      rw [hadd x _ (ne_left x y hxy).symm, hadd x y hxy, ← add_assoc, h2, zero_add]
    · intro a b c d hab hcd hac hbd ⟨p, hp1, hp2⟩
      simp only [tline, Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2 ⊢
      rcases hp1 with rfl | rfl | rfl <;> rcases hp2 with e1 | e1 | e1
      · exact absurd e1 hab
      · exact ⟨p, Or.inl rfl, Or.inr (Or.inl e1)⟩
      · refine ⟨t p b, Or.inr (Or.inr rfl), Or.inr (Or.inl ?_)⟩
        apply hinj
        rw [hadd p b hab, e1, hadd b d hbd, add_comm (e b : V), add_assoc, h2, add_zero]
      · exact ⟨p, Or.inr (Or.inl e1), Or.inl rfl⟩
      · exact absurd e1 hcd
      · refine ⟨b, Or.inr (Or.inl rfl), Or.inr (Or.inr ?_)⟩
        apply hinj
        rw [hadd p d hcd, e1, hadd b d hbd, add_assoc, h2, add_zero]
      · refine ⟨c, Or.inr (Or.inr ?_), Or.inl rfl⟩
        apply hinj
        rw [hadd a b hab, ← e1, hadd a c hac, ← add_assoc, h2, zero_add]
      · refine ⟨a, Or.inl rfl, Or.inr (Or.inr ?_)⟩
        apply hinj
        rw [hadd c d hcd, ← e1, hadd a c hac, add_comm (e a : V), ← add_assoc, h2, zero_add]
      · refine ⟨t a b, Or.inr (Or.inr rfl), Or.inr (Or.inr ?_)⟩
        apply hinj
        have h3 : (e a : V) + e c = e b + e d := by rw [← hadd a c hac, e1, hadd b d hbd]
        rw [hadd a b hab, hadd c d hcd]
        calc (e a : V) + e b = (e a + e c) + (e c + e b) := by
              rw [add_assoc, ← add_assoc (e c : V), h2, zero_add]
          _ = (e b + e d) + (e c + e b) := by rw [h3]
          _ = e c + e d + (e b + e b) := by abel
          _ = e c + e d := by rw [h2, add_zero]


/-- **Lemma 4.7 for `q = 2`.** A third-point map `t` on `Ω` is a projective triple system if and
only if there are a vector space `V` over `ZMod 2` and a bijection `e : Ω ≃ ℙ (ZMod 2) V` under
which the lines `{x, y, t x y}` are exactly the projective lines. -/
theorem isProjectiveTriple_iff_projective [DecidableEq Ω] (t : Ω → Ω → Ω) :
    IsProjectiveTriple t ↔
      ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module (ZMod 2) V) (e : Ω ≃ ℙ (ZMod 2) V),
        ∀ x y z, x ≠ y → (z ∈ tline t x y ↔ OnLine (e x) (e y) (e z)) := by
  rw [isProjectiveTriple_iff]
  constructor
  · rintro ⟨V, _, _, e, he⟩
    refine ⟨V, inferInstance, inferInstance, e.trans projF2Equiv, ?_⟩
    intro x y z hxy
    have hrep : ∀ w, ((e.trans projF2Equiv) w).rep = (e w : V) :=
      fun w => projF2Equiv_rep (e w)
    have hinj : ∀ u w, (e u : V) = e w ↔ u = w :=
      fun u w => ⟨fun h => e.injective (Subtype.ext h), fun h => h ▸ rfl⟩
    rw [onLine_F2_rep, hrep, hrep, hrep, ← he x y hxy, hinj, hinj, hinj]
    simp only [tline, Set.mem_insert_iff, Set.mem_singleton_iff]
  · rintro ⟨V, _, _, e, he⟩
    have h2 : ∀ v : V, v + v = 0 := by
      intro v
      have h1 : ((1 : ZMod 2) + 1) • v = 0 := by
        rw [show ((1 : ZMod 2) + 1) = 0 from rfl, zero_smul]
      rwa [add_smul, one_smul] at h1
    have key : ∀ x y, x ≠ y → (e (t x y)).rep = (e x).rep + (e y).rep := by
      intro x y hxy
      have hexy : e x ≠ e y := fun h => hxy (e.injective h)
      have hsum : (e x).rep + (e y).rep ≠ 0 := by
        intro h
        apply hexy
        apply eq_of_rep_eq_F2
        calc (e x).rep = (e x).rep + ((e y).rep + (e y).rep) := by rw [h2, add_zero]
          _ = ((e x).rep + (e y).rep) + (e y).rep := by rw [add_assoc]
          _ = (e y).rep := by rw [h, zero_add]
      set r : ℙ (ZMod 2) V := mk (ZMod 2) ((e x).rep + (e y).rep) hsum with hr
      have hrrep : r.rep = (e x).rep + (e y).rep := rep_mk_F2 hsum
      have hron : OnLine (e x) (e y) (e (e.symm r)) := by
        rw [e.apply_symm_apply, onLine_F2_rep]
        exact Or.inr (Or.inr hrrep)
      have hz := (he x y (e.symm r) hxy).2 hron
      simp only [tline, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      have hzx : e.symm r ≠ x := by
        intro h
        apply (e y).rep_ne_zero
        have h1 : r.rep = (e x).rep := by rw [← h, e.apply_symm_apply]
        rw [hrrep] at h1
        calc (e y).rep = (e x).rep + ((e x).rep + (e y).rep) := by
              rw [← add_assoc, h2, zero_add]
          _ = 0 := by rw [h1, h2]
      have hzy : e.symm r ≠ y := by
        intro h
        apply (e x).rep_ne_zero
        have h1 : r.rep = (e y).rep := by rw [← h, e.apply_symm_apply]
        rw [hrrep] at h1
        calc (e x).rep = ((e x).rep + (e y).rep) + (e y).rep := by
              rw [add_assoc, h2, add_zero]
          _ = 0 := by rw [h1, h2]
      rcases hz with hz | hz | hz
      · exact absurd hz hzx
      · exact absurd hz hzy
      · rw [← hz, e.apply_symm_apply, hrrep]
    exact ⟨V, inferInstance, inferInstance, e.trans projF2Equiv.symm, fun x y hxy => key x y hxy⟩

end TripleSystem

end GaloisGroups

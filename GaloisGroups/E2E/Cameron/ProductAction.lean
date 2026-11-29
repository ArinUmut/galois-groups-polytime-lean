import Mathlib

/-!
# The wreath product `S_m ≀ S_r` as a group

`Wr m r = (Fin r → S_m) ⋊ S_r`, with `S_r` acting on the base by permuting coordinates
(`mulAutArrow`: `(τ • f) c = f (τ⁻¹ c)`). An element `w = ⟨σ, τ⟩` maps the block `{c} × [m]` to the
block `{τ c} × [m]` by `x ↦ σ (τ c) x` (`blockAct`), and acts on `X^r` for every `S_m`-set `X` by
`(w • z) (τ c) = σ (τ c) • z c` (`prodAct`; this is the product form of `JohnsonOrbital`).

* `mul_left_apply`, `inv_left_apply`, `conj_inl`: the multiplication in coordinates.
* `altBase m r = A_m^r`, `mem_altBase`.
* `compAt c`: on the stabilizer of the coordinate `c`, `w ↦ σ c` is a homomorphism (`π_c` of
  Lemma 3.5).
-/

namespace GaloisGroups

open Equiv

/-- The wreath product `S_m ≀ S_r`. -/
abbrev Wr (m r : ℕ) := (Fin r → Perm (Fin m)) ⋊[mulAutArrow] Perm (Fin r)

namespace Wr

variable {m r : ℕ}

theorem mulAutArrow_apply' (τ : Perm (Fin r)) (f : Fin r → Perm (Fin m)) (c : Fin r) :
    (mulAutArrow τ f) c = f (τ⁻¹ c) := rfl

theorem mul_left_apply (a b : Wr m r) (c : Fin r) :
    (a * b).left c = a.left c * b.left (a.right⁻¹ c) := rfl

theorem mul_right' (a b : Wr m r) : (a * b).right = a.right * b.right := rfl

theorem inv_left_apply (a : Wr m r) (c : Fin r) : a⁻¹.left c = (a.left (a.right c))⁻¹ := by
  rw [SemidirectProduct.inv_left, mulAutArrow_apply', inv_inv]
  rfl

theorem inv_right' (a : Wr m r) : a⁻¹.right = a.right⁻¹ := rfl

/-- Conjugating a base element. -/
theorem conj_inl (g : Wr m r) (n : Fin r → Perm (Fin m)) :
    g * SemidirectProduct.inl n * g⁻¹ =
      SemidirectProduct.inl fun d => g.left d * n (g.right⁻¹ d) * (g.left d)⁻¹ := by
  ext d x
  · rw [mul_left_apply, mul_left_apply, inv_left_apply]
    simp [SemidirectProduct.left_inl, SemidirectProduct.right_inl]
  · simp

/-- The base element of `w` when `w` acts trivially on the coordinates. -/
theorem eq_inl_of_right_eq_one {w : Wr m r} (h : w.right = 1) : w = SemidirectProduct.inl w.left := by
  ext <;> simp [h]

/-- The action on the blocks `[r] × [m]`: `(c, x) ↦ (τ c, σ (τ c) x)`. -/
def blockAct (w : Wr m r) (p : Fin r × Fin m) : Fin r × Fin m :=
  (w.right p.1, w.left (w.right p.1) p.2)

theorem blockAct_mul (a b : Wr m r) (p : Fin r × Fin m) :
    blockAct (a * b) p = blockAct a (blockAct b p) := by
  simp [blockAct, mul_left_apply, Perm.mul_apply]

theorem blockAct_one (p : Fin r × Fin m) : blockAct (1 : Wr m r) p = p := rfl

/-- `S_m ≀ S_r` acts faithfully on `[r] × [m]` when `m ≥ 1`. -/
theorem blockAct_injective (hm : 0 < m) {a b : Wr m r} (h : ∀ p, blockAct a p = blockAct b p) :
    a = b := by
  have hright : a.right = b.right := by
    ext c
    have := congrArg Prod.fst (h (c, ⟨0, hm⟩))
    simpa [blockAct] using congrArg Fin.val this
  ext c x
  · have h1 := congrArg Prod.snd (h (a.right⁻¹ c, x))
    simp only [blockAct, hright] at h1
    rw [show b.right (b.right⁻¹ c) = c by simp] at h1
    rw [h1]
  · rw [hright]

/-- `A_m^r`: base elements with even components. -/
def altBase (m r : ℕ) : Subgroup (Wr m r) :=
  (Subgroup.pi Set.univ fun _ => alternatingGroup (Fin m)).map SemidirectProduct.inl

theorem mem_altBase {w : Wr m r} :
    w ∈ altBase m r ↔ w.right = 1 ∧ ∀ c, w.left c ∈ alternatingGroup (Fin m) := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact ⟨rfl, fun c => hn c (Set.mem_univ c)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨w.left, fun c _ => h2 c, (eq_inl_of_right_eq_one h1).symm⟩

theorem inl_mem_altBase {n : Fin r → Perm (Fin m)} (hn : ∀ c, n c ∈ alternatingGroup (Fin m)) :
    SemidirectProduct.inl n ∈ altBase m r :=
  mem_altBase.2 ⟨rfl, hn⟩

/-- The stabilizer of the coordinate `c`. -/
def stabCoord (c : Fin r) : Subgroup (Wr m r) where
  carrier := {w | w.right c = c}
  mul_mem' {a b} ha hb := by
    change (a.right * b.right) c = c
    rw [Perm.mul_apply, show b.right c = c from hb, show a.right c = c from ha]
  one_mem' := rfl
  inv_mem' {a} ha := by
    change a.right⁻¹ c = c
    rw [Perm.inv_eq_iff_eq]
    exact (show a.right c = c from ha).symm

/-- `π_c`: the action of the stabilizer of the coordinate `c` on that coordinate. -/
def compAt (c : Fin r) : stabCoord (m := m) c →* Perm (Fin m) where
  toFun w := w.1.left c
  map_one' := rfl
  map_mul' a b := by
    change (a.1 * b.1).left c = a.1.left c * b.1.left c
    rw [mul_left_apply]
    have ha : a.1.right c = c := a.2
    rw [show a.1.right⁻¹ c = c by rw [Perm.inv_eq_iff_eq]; exact ha.symm]

end Wr

end GaloisGroups

import GaloisGroups.E2E.Geometry.LinearSpace

/-!
# Von Staudt's addition and multiplication (Lemma 4.7, step 3)

A frame of a line structure of dimension `d = k + 3` is a family `e : Fin d → Ω` of points and points
`u j` on the lines `e 0 e j`. The base line is `e 0 e 1`; its points other than `∞ = e 1` carry the
field, with `0 = e 0` and `1 = u 1`. With the auxiliary points `e 2` and `u 2` of the plane
`⟨e 0, e 1, e 2⟩`:

* `vsAdd a b`: with `A = (a e₂) ∩ (u₂ e₁)` and `I = (u₂ b) ∩ (e₁ e₂)`, the sum is `(A I) ∩ (e₀ e₁)`;
* `vsMul a b`: with `J = (u₁ u₂) ∩ (e₁ e₂)`, `B = (b J) ∩ (e₀ e₂)` and `I = (u₂ a) ∩ (e₁ e₂)`, the
  product is `(B I) ∩ (e₀ e₁)`.

Both commute with isomorphisms of line structures (`IsLineIso.vsAdd`, `IsLineIso.vsMul`). In the model
`ℙ(K^d)` with the standard frame `E i = [e_i]`, `U j = [e_0 + e_j]`, and `P t = [e_0 + t e_1]`, they are
the field operations: `vsAdd (P s) (P t) = P (s + t)`, `vsMul (P s) (P t) = P (s t)` (`vsAdd_std`,
`vsMul_std`). The computations use the toolkit `vec a b c j = a e_0 + b e_1 + c e_j` and linear
functionals that vanish on a line (`not_onLine_of_functional`, `mk_ne_of_functional`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

open scoped LinearAlgebra.Projectivization

section Defs

variable {Ω Ω' : Type*} (L : Ω → Ω → Ω → Prop) {k : ℕ}

/-- The indices `0, 1, 2` of `Fin (k + 3)`. -/
def i0 (k : ℕ) : Fin (k + 3) := ⟨0, by omega⟩
def i1 (k : ℕ) : Fin (k + 3) := ⟨1, by omega⟩
def i2 (k : ℕ) : Fin (k + 3) := ⟨2, by omega⟩

theorem i01 (k : ℕ) : i0 k ≠ i1 k := by simp [i0, i1, Fin.ext_iff]
theorem i02 (k : ℕ) : i0 k ≠ i2 k := by simp [i0, i2, Fin.ext_iff]
theorem i12 (k : ℕ) : i1 k ≠ i2 k := by simp [i1, i2, Fin.ext_iff]

/-- **Von Staudt addition** on the base line `e 0 e 1`. -/
noncomputable def vsAdd (e u : Fin (k + 3) → Ω) (a b : Ω) : Ω :=
  meet L (meet L a (e (i2 k)) (u (i2 k)) (e (i1 k)) a)
    (meet L (u (i2 k)) b (e (i1 k)) (e (i2 k)) a) (e (i0 k)) (e (i1 k)) a

/-- **Von Staudt multiplication** on the base line `e 0 e 1`. -/
noncomputable def vsMul (e u : Fin (k + 3) → Ω) (a b : Ω) : Ω :=
  meet L (meet L b (meet L (u (i1 k)) (u (i2 k)) (e (i1 k)) (e (i2 k)) a) (e (i0 k)) (e (i2 k)) a)
    (meet L (u (i2 k)) a (e (i1 k)) (e (i2 k)) a) (e (i0 k)) (e (i1 k)) a

variable {L} {L' : Ω' → Ω' → Ω' → Prop} {ψ : Ω ≃ Ω'}

theorem IsLineIso.vsAdd (h : IsLineIso L L' ψ) (e u : Fin (k + 3) → Ω) (a b : Ω) :
    ψ (vsAdd L e u a b) = vsAdd L' (ψ ∘ e) (ψ ∘ u) (ψ a) (ψ b) := by
  simp only [GaloisGroups.E2E.Geometry.vsAdd, h.meet, Function.comp_apply]

theorem IsLineIso.vsMul (h : IsLineIso L L' ψ) (e u : Fin (k + 3) → Ω) (a b : Ω) :
    ψ (vsMul L e u a b) = vsMul L' (ψ ∘ e) (ψ ∘ u) (ψ a) (ψ b) := by
  simp only [GaloisGroups.E2E.Geometry.vsMul, h.meet, Function.comp_apply]

end Defs

/-! ### Toolkit for computations in `ℙ(K^d)` -/

section Toolkit

variable {K : Type*} [Field K] {n : ℕ}

theorem onLine_of_combo {u v w : Fin n → K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) (s t : K)
    (h : s • u + t • v = w) : OnLine (mk K u hu) (mk K v hv) (mk K w hw) :=
  (onLine_mk_iff hu hv hw).2 ⟨s, t, h⟩

theorem not_onLine_of_functional {u v w : Fin n → K} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (φ : (Fin n → K) →ₗ[K] K) (h1 : φ u = 0) (h2 : φ v = 0) (h3 : φ w ≠ 0) :
    ¬ OnLine (mk K u hu) (mk K v hv) (mk K w hw) := by
  rw [onLine_mk_iff]
  rintro ⟨s, t, h⟩
  apply h3
  rw [← h, map_add, map_smul, map_smul, h1, h2, smul_zero, smul_zero, add_zero]

theorem mk_ne_of_functional {u v : Fin n → K} (hu : u ≠ 0) (hv : v ≠ 0)
    (φ : (Fin n → K) →ₗ[K] K) (h1 : φ u = 0) (h2 : φ v ≠ 0) : mk K u hu ≠ mk K v hv := by
  rw [Ne, mk_eq_mk_iff']
  rintro ⟨c, hc⟩
  apply h2
  have : φ (c • v) = 0 := by rw [hc, h1]
  rw [map_smul, smul_eq_mul] at this
  rcases mul_eq_zero.1 this with h | h
  · exfalso
    apply hu
    rw [← hc, h, zero_smul]
  · exact h

variable (K) (k : ℕ)

/-- The standard basis vector `e_i`. -/
def ev (i : Fin (k + 3)) : Fin (k + 3) → K := Pi.single i 1

/-- `a e_0 + b e_1 + c e_j`. -/
def vec (a b c : K) (j : Fin (k + 3)) : Fin (k + 3) → K :=
  a • ev K k (i0 k) + b • ev K k (i1 k) + c • ev K k j

/-- The functional `x ↦ a x_0 + b x_1 + c x_j`. -/
def fun3 (a b c : K) (j : Fin (k + 3)) : (Fin (k + 3) → K) →ₗ[K] K :=
  a • LinearMap.proj (i0 k) + b • LinearMap.proj (i1 k) + c • LinearMap.proj j

variable {K k}

theorem fun3_vec (a b c x y z : K) {j : Fin (k + 3)} (hj0 : j ≠ i0 k) (hj1 : j ≠ i1 k) :
    fun3 K k a b c j (vec K k x y z j) = a * x + b * y + c * z := by
  simp [fun3, vec, ev, Pi.single_apply, i01 k, (i01 k).symm, hj0, hj1, hj0.symm, hj1.symm]

theorem vec_combo (s t a b c a' b' c' : K) (j : Fin (k + 3)) :
    s • vec K k a b c j + t • vec K k a' b' c' j =
      vec K k (s * a + t * a') (s * b + t * b') (s * c + t * c') j := by
  simp only [vec, smul_add, smul_smul, add_smul]
  abel

theorem vec_ne_zero_of {a b c : K} {j : Fin (k + 3)} (hj0 : j ≠ i0 k) (hj1 : j ≠ i1 k)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : vec K k a b c j ≠ 0 := by
  intro h0
  have e0 := congrArg (fun3 K k 1 0 0 j) h0
  have e1 := congrArg (fun3 K k 0 1 0 j) h0
  have e2 := congrArg (fun3 K k 0 0 1 j) h0
  rw [fun3_vec _ _ _ _ _ _ hj0 hj1, map_zero] at e0 e1 e2
  simp at e0 e1 e2
  tauto

end Toolkit

/-! ### The standard frame -/

section Standard

variable (K : Type*) [Field K] (k : ℕ)

theorem i2_ne0 : i2 k ≠ i0 k := (i02 k).symm
theorem i2_ne1 : i2 k ≠ i1 k := (i12 k).symm

theorem ev_ne_zero (i : Fin (k + 3)) : ev K k i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [ev] at this

/-- The point `[v]` of a nonzero `vec a b c 2`. -/
noncomputable def pt (a b c : K) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) : ℙ K (Fin (k + 3) → K) :=
  mk K (vec K k a b c (i2 k)) (vec_ne_zero_of (i2_ne0 k) (i2_ne1 k) h)

/-- The standard frame: `E i = [e_i]`, `U j = [e_0 + e_j]` (and `U 0 = [e_0]`). -/
noncomputable def stdE (i : Fin (k + 3)) : ℙ K (Fin (k + 3) → K) := mk K (ev K k i) (ev_ne_zero K k i)

theorem ev_add_ne_zero (j : Fin (k + 3)) : ev K k (i0 k) + (if j = i0 k then 0 else ev K k j) ≠ 0 := by
  intro h
  have := congrFun h (i0 k)
  by_cases hj : j = i0 k
  · simp [hj, ev] at this
  · simp [hj, ev, Pi.single_apply, Ne.symm hj] at this

noncomputable def stdU (j : Fin (k + 3)) : ℙ K (Fin (k + 3) → K) :=
  mk K _ (ev_add_ne_zero K k j)

/-- The points `P t = [e_0 + t e_1]` of the base line. -/
noncomputable def stdP (t : K) : ℙ K (Fin (k + 3) → K) := pt K k 1 t 0 (Or.inl one_ne_zero)

variable {K k}

theorem stdE0 : stdE K k (i0 k) = pt K k 1 0 0 (Or.inl one_ne_zero) := by
  unfold stdE pt; congr 1; simp [vec]

theorem stdE1 : stdE K k (i1 k) = pt K k 0 1 0 (Or.inr (Or.inl one_ne_zero)) := by
  unfold stdE pt; congr 1; simp [vec]

theorem stdE2 : stdE K k (i2 k) = pt K k 0 0 1 (Or.inr (Or.inr one_ne_zero)) := by
  unfold stdE pt; congr 1; simp [vec]

theorem stdU1 : stdU K k (i1 k) = pt K k 1 1 0 (Or.inl one_ne_zero) := by
  unfold stdU pt; congr 1; simp [vec, (i01 k).symm]

theorem stdU2 : stdU K k (i2 k) = pt K k 1 0 1 (Or.inl one_ne_zero) := by
  unfold stdU pt; congr 1; simp [vec, (i02 k).symm]

/-- Collinearity of points `pt` from a linear relation of their vectors. -/
theorem pt_onLine {a b c a' b' c' a'' b'' c'' : K} {h h' h''} (s t : K)
    (e0 : s * a + t * a' = a'') (e1 : s * b + t * b' = b'') (e2 : s * c + t * c' = c'') :
    OnLine (pt K k a b c h) (pt K k a' b' c' h') (pt K k a'' b'' c'' h'') := by
  apply onLine_of_combo _ _ _ s t
  rw [vec_combo, e0, e1, e2]

theorem pt_not_onLine {a b c a' b' c' a'' b'' c'' : K} {h h' h''} (x y z : K)
    (e1 : x * a + y * b + z * c = 0) (e2 : x * a' + y * b' + z * c' = 0)
    (e3 : x * a'' + y * b'' + z * c'' ≠ 0) :
    ¬ OnLine (pt K k a b c h) (pt K k a' b' c' h') (pt K k a'' b'' c'' h'') := by
  apply not_onLine_of_functional _ _ _ (fun3 K k x y z (i2 k))
  · rw [fun3_vec _ _ _ _ _ _ (i2_ne0 k) (i2_ne1 k)]; exact e1
  · rw [fun3_vec _ _ _ _ _ _ (i2_ne0 k) (i2_ne1 k)]; exact e2
  · rw [fun3_vec _ _ _ _ _ _ (i2_ne0 k) (i2_ne1 k)]; exact e3

theorem pt_ne {a b c a' b' c' : K} {h h'} (x y z : K) (e1 : x * a + y * b + z * c = 0)
    (e2 : x * a' + y * b' + z * c' ≠ 0) : pt K k a b c h ≠ pt K k a' b' c' h' := by
  apply mk_ne_of_functional _ _ (fun3 K k x y z (i2 k))
  · rw [fun3_vec _ _ _ _ _ _ (i2_ne0 k) (i2_ne1 k)]; exact e1
  · rw [fun3_vec _ _ _ _ _ _ (i2_ne0 k) (i2_ne1 k)]; exact e2

/-- A meet of two lines of the plane `⟨E 0, E 1, E 2⟩`, from explicit witnesses. -/
theorem meet_pt {a b c d e z : ℙ K (Fin (k + 3) → K)} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ OnLine c d a) (hz1 : OnLine a b z) (hz2 : OnLine c d z) :
    meet OnLine a b c d e = z :=
  meet_proj hab hcd ⟨a, onLine_left a b, hne⟩ hz1 hz2

/-- The same, with the second point of the first line off the second line. -/
theorem meet_pt' {a b c d e z : ℙ K (Fin (k + 3) → K)} (hab : a ≠ b) (hcd : c ≠ d)
    (hne : ¬ OnLine c d b) (hz1 : OnLine a b z) (hz2 : OnLine c d z) :
    meet OnLine a b c d e = z :=
  meet_proj hab hcd ⟨b, onLine_right a b, hne⟩ hz1 hz2

/-- The auxiliary point `(u₂ b) ∩ (e₁ e₂) = [-t e_1 + e_2]` for `b = P t`. -/
theorem meet_U2_P (t : K) (e : ℙ K (Fin (k + 3) → K)) :
    meet OnLine (stdU K k (i2 k)) (stdP K k t) (stdE K k (i1 k)) (stdE K k (i2 k)) e =
      pt K k 0 (-t) 1 (Or.inr (Or.inr one_ne_zero)) := by
  rw [stdU2, stdE1, stdE2, stdP]
  refine meet_pt (pt_ne 1 0 (-1) (by ring) (by simp)) (pt_ne 0 0 1 (by ring) (by simp))
    (pt_not_onLine 1 0 0 (by ring) (by ring) (by simp)) (pt_onLine 1 (-1) (by ring) (by ring) (by ring))
    (pt_onLine (-t) 1 (by ring) (by ring) (by ring))

/-- **Von Staudt addition in coordinates**: `vsAdd (P s) (P t) = P (s + t)`. -/
theorem vsAdd_std (s t : K) :
    vsAdd OnLine (stdE K k) (stdU K k) (stdP K k s) (stdP K k t) = stdP K k (s + t) := by
  unfold vsAdd
  rw [meet_U2_P]
  have hA : meet OnLine (stdP K k s) (stdE K k (i2 k)) (stdU K k (i2 k)) (stdE K k (i1 k))
      (stdP K k s) = pt K k 1 s 1 (Or.inl one_ne_zero) := by
    rw [stdU2, stdE1, stdE2, stdP]
    exact meet_pt (pt_ne 0 0 1 (by ring) (by simp)) (pt_ne 0 1 0 (by ring) (by simp))
      (pt_not_onLine 1 0 (-1) (by ring) (by ring) (by simp))
      (pt_onLine 1 1 (by ring) (by ring) (by ring)) (pt_onLine 1 s (by ring) (by ring) (by ring))
  rw [hA, stdE0, stdE1, stdP]
  exact meet_pt (pt_ne 1 0 (-1) (by ring) (by simp)) (pt_ne 0 1 0 (by ring) (by simp))
    (pt_not_onLine 0 0 1 (by ring) (by ring) (by simp))
    (pt_onLine 1 (-1) (by ring) (by ring) (by ring)) (pt_onLine 1 (s + t) (by ring) (by ring) (by ring))

/-- **Von Staudt multiplication in coordinates**: `vsMul (P s) (P t) = P (s t)`. -/
theorem vsMul_std (s t : K) :
    vsMul OnLine (stdE K k) (stdU K k) (stdP K k s) (stdP K k t) = stdP K k (s * t) := by
  unfold vsMul
  rw [meet_U2_P]
  have hJ : meet OnLine (stdU K k (i1 k)) (stdU K k (i2 k)) (stdE K k (i1 k)) (stdE K k (i2 k))
      (stdP K k s) = pt K k 0 1 (-1) (Or.inr (Or.inl one_ne_zero)) := by
    rw [stdU1, stdU2, stdE1, stdE2]
    exact meet_pt (pt_ne 0 0 1 (by ring) (by simp)) (pt_ne 0 0 1 (by ring) (by simp))
      (pt_not_onLine 1 0 0 (by ring) (by ring) (by simp))
      (pt_onLine 1 (-1) (by ring) (by ring) (by ring)) (pt_onLine 1 (-1) (by ring) (by ring) (by ring))
  rw [hJ]
  have hB : meet OnLine (stdP K k t) (pt K k 0 1 (-1) (Or.inr (Or.inl one_ne_zero)))
      (stdE K k (i0 k)) (stdE K k (i2 k)) (stdP K k s) = pt K k 1 0 t (Or.inl one_ne_zero) := by
    rw [stdE0, stdE2, stdP]
    exact meet_pt' (pt_ne 0 0 1 (by ring) (by simp)) (pt_ne 0 0 1 (by ring) (by simp))
      (pt_not_onLine 0 1 0 (by ring) (by ring) (by simp))
      (pt_onLine 1 (-t) (by ring) (by ring) (by ring)) (pt_onLine 1 t (by ring) (by ring) (by ring))
  rw [hB, stdE0, stdE1, stdP]
  exact meet_pt' (pt_ne t 0 (-1) (by ring) (by simp)) (pt_ne 0 1 0 (by ring) (by simp))
    (pt_not_onLine 0 0 1 (by ring) (by ring) (by simp))
    (pt_onLine 1 (-t) (by ring) (by ring) (by ring)) (pt_onLine 1 (s * t) (by ring) (by ring) (by ring))

end Standard

end GaloisGroups.E2E.Geometry

import GaloisGroups.E2E.OuterSubs.QCoordIso2

/-!
# Family (Q): the quadratic defect of two coordinate systems

The complex and residue coordinate maps `MC`, `MR` carry the level set `{Q₀ = c}` of the model
quadric to the two point sets.  The translated forms

`qc v = Q₀ (MC⁻¹ v + Rc o) + Q₀ (Rc o)`,  `qr w = Q₀ (MR⁻¹ w + Rr o) + Q₀ (Rr o)`

polarize to the two pulled-back pairings `BC`, `BR`.  For any linear equivalence `T` of the
coordinate space whose conjugate by `MC`, `MR` is symplectic (`T_BC_eq_BR`), the defect
`qc ∘ T + qr` is linear (`D_add`), hence a pairing with an explicit vector `u₀` (`D_coord_eq_form`,
`exists_defect`).  The two forms have the same number of zeros (`zeroCount_qc_eq`,
`zeroCount_qr_eq`), and this forces `qr u₀ = 0`.

The results here are stated for an arbitrary `T` with only the symplectic hypothesis: the
computable coordinate programs supply `T` as the output of their isometry search.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg

namespace QDef

open QBil QCoord QF2 QCC QCoordMap QPol QInst QInst2 QIso2

variable {n d : ℕ} {ε : ℤ}
variable {cpc cpr : Fin n → Fin n → Fin n → Fin n → Bool}
variable {Rc Rr : Fin n → V2 d} {o : Fin n}
variable {bC bR : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
variable {MC MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)}

/-! ### The translated quadratic forms -/

/-- The translated quadratic form of the complex coordinates. -/
def qc (MC : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)) (s : V2 d)
    (v : Fin (2 * d) → ZMod 2) : ZMod 2 :=
  Q0 d (MC.symm v + s) + Q0 d s

/-- The translated quadratic form of the residue coordinates. -/
def qr (MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)) (s : V2 d)
    (w : Fin (2 * d) → ZMod 2) : ZMod 2 :=
  Q0 d (MR.symm w + s) + Q0 d s

/-- The polarization of `qc` is the complex pairing. -/
theorem polar_qc (s : V2 d) (u v : Fin (2 * d) → ZMod 2) :
    polarF (qc MC s) u v = BC MC u v :=
  QPol.polar_translated s u v

/-- The polarization of `qr` is the residue pairing. -/
theorem polar_qr (s : V2 d) (u v : Fin (2 * d) → ZMod 2) :
    polarF (qr MR s) u v = BR MR u v :=
  QPol.polar_translated s u v

/-- Translation by `s` as an equivalence of `V2 d`. -/
def addRightEquiv (s : V2 d) : V2 d ≃ V2 d where
  toFun x := x + s
  invFun x := x + s
  left_inv x := by
    show x + s + s = x
    rw [add_assoc, add_self_V2, add_zero]
  right_inv x := by
    show x + s + s = x
    rw [add_assoc, add_self_V2, add_zero]

/-- `qr` with its polarization, as a `QuadForm2`. -/
noncomputable def qfR (s : V2 d) : QuadForm2 (Fin (2 * d) → ZMod 2) where
  Q := qr MR s
  B := BR MR
  polar := fun x y => by
    have h := polar_qr (MR := MR) (d := d) s x y
    unfold polarF at h
    generalize qr MR s (x + y) = A at h ⊢
    generalize qr MR s x = B at h ⊢
    generalize qr MR s y = C at h ⊢
    generalize BR MR x y = p at h ⊢
    revert A B C p
    decide
  B_add_left := fun x y z => by
    simp only [BR, map_add, B_add_left]
  B_add_right := fun x y z => by
    simp only [BR, map_add, B_add_right]
  B_self := fun x => by
    simp only [BR]
    exact B_self _

/-! ### The symplectic hypothesis on `T` -/

/-- **The symplectic hypothesis, in the two pairings.**  If the conjugate of `T` by `MC`, `MR`
preserves the standard form, then `T` carries `BC` to `BR`. -/
theorem T_BC_eq_BR (T : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (hT : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (T (MR u))) (MC.symm (T (MR v))) = stdSympF2 d u v)
    (x y : Fin (2 * d) → ZMod 2) :
    BC MC (T x) (T y) = BR MR x y := by
  have h := hT (MR.symm x) (MR.symm y)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  simpa [BC, BR] using h

/-! ### The linear defect -/

/-- `qc ∘ T + qr`: the defect of the two quadratic forms. -/
def D (T : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (sc sr : V2 d) (w : Fin (2 * d) → ZMod 2) : ZMod 2 :=
  qc MC sc (T w) + qr MR sr w

/-- **The defect is additive**: the two polarizations cancel by the symplectic hypothesis. -/
theorem D_add (T : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (hT : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (T (MR u))) (MC.symm (T (MR v))) = stdSympF2 d u v)
    (sc sr : V2 d) (x y : Fin (2 * d) → ZMod 2) :
    D (MC := MC) (MR := MR) T sc sr (x + y) = D (MC := MC) (MR := MR) T sc sr x + D (MC := MC) (MR := MR) T sc sr y := by
  have h1 : qc MC sc (T x + T y) + qc MC sc (T x) + qc MC sc (T y) =
      BC MC (T x) (T y) := by
    have := polar_qc (MC := MC) (d := d) sc (T x) (T y)
    simpa [polarF] using this
  have h2 : qr MR sr (x + y) + qr MR sr x + qr MR sr y = BR MR x y := by
    have := polar_qr (MR := MR) (d := d) sr x y
    simpa [polarF] using this
  have h3 := T_BC_eq_BR (MC := MC) (MR := MR) (d := d) T hT x y
  unfold D
  rw [map_add]
  generalize qc MC sc (T x + T y) = A at h1 ⊢
  generalize qc MC sc (T x) = B at h1 ⊢
  generalize qc MC sc (T y) = C at h1 ⊢
  generalize qr MR sr (x + y) = A' at h2 ⊢
  generalize qr MR sr x = B' at h2 ⊢
  generalize qr MR sr y = C' at h2 ⊢
  generalize BC MC (T x) (T y) = p at h1 h3 ⊢
  generalize BR MR x y = q at h2 h3 ⊢
  revert A B C A' B' C' p q
  decide

/-- `D` vanishes at `0`. -/
theorem D_zero (T : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (sc sr : V2 d) : D (MC := MC) (MR := MR) T sc sr 0 = 0 := by
  simp [D, qc, qr, z2_self]

/-- `∑` of an additive function on `V2 d`. -/
theorem map_sum_add_v2 {α : Type*} (f : V2 d → ZMod 2)
    (hadd : ∀ x y, f (x + y) = f x + f y) (h0 : f 0 = 0)
    (s : Finset α) (g : α → V2 d) :
    f (∑ i ∈ s, g i) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]

/-- The number of zeros as a subtype cardinality, on the coordinate space. -/
theorem zeroCount_eq_card' (Q : (Fin (2 * d) → ZMod 2) → ZMod 2) :
    zeroCount Q = Fintype.card {x // Q x = 0} := by
  rw [zeroCount, Fintype.card_subtype]

/-- The decomposition vector of a linear functional, from its values on the standard basis. -/
def uprime (D : V2 d → ZMod 2) : V2 d :=
  (fun i => D (0, Pi.single i 1), fun i => D (Pi.single i 1, 0))

/-- **A linear functional is a pairing with `uprime`.** -/
theorem Dp_eq_form (D : V2 d → ZMod 2)
    (hadd : ∀ x y, D (x + y) = D x + D y) (h0 : D 0 = 0)
    (hsmul : ∀ (a : ZMod 2) (x : V2 d), D (a • x) = a • D x) (x : V2 d) :
    D x = stdSympF2 d (uprime D) x := by
  conv_lhs => rw [V2_decomp x]
  rw [map_sum_add_v2 D hadd h0 Finset.univ]
  rw [stdSympF2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hadd, hsmul, hsmul, smul_eq_mul, smul_eq_mul]
  simp only [uprime]
  ring

/-- `D` of a coordinate is the pairing with the explicit vector `uprime`. -/
theorem D_coord_eq_form (T : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (hT : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (T (MR u))) (MC.symm (T (MR v))) = stdSympF2 d u v)
    (sc sr : V2 d) (x : V2 d) :
    D (MC := MC) (MR := MR) T sc sr (MC x) =
      stdSympF2 d (uprime (fun y => D (MC := MC) (MR := MR) T sc sr (MC y))) x := by
  have hadd : ∀ y z, D (MC := MC) (MR := MR) T sc sr (y + z) =
      D (MC := MC) (MR := MR) T sc sr y + D (MC := MC) (MR := MR) T sc sr z := D_add T hT sc sr
  have hadd' : ∀ x y : V2 d,
      D (MC := MC) (MR := MR) T sc sr (MC (x + y)) =
        D (MC := MC) (MR := MR) T sc sr (MC x) +
          D (MC := MC) (MR := MR) T sc sr (MC y) := by
    intro x y
    rw [map_add]
    exact hadd (MC x) (MC y)
  have h0 : D (MC := MC) (MR := MR) T sc sr (MC 0) = 0 := by
    simpa using D_zero (MC := MC) (MR := MR) T sc sr
  have hsmul : ∀ (a : ZMod 2) (y : V2 d),
      D (MC := MC) (MR := MR) T sc sr (MC (a • y)) =
        a • D (MC := MC) (MR := MR) T sc sr (MC y) := by
    intro a y
    rw [map_smul]
    rcases zmod2_cases a with rfl | rfl
    · simpa using h0
    · rw [one_smul, one_smul]
  exact Dp_eq_form (fun y => D (MC := MC) (MR := MR) T sc sr (MC y)) hadd' h0 hsmul x

/-! ### The number of zeros of the two forms -/

/-- **The zero count of `qc` is the level-set cardinality.** -/
theorem zeroCount_qc_eq (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε) :
    zeroCount (qc MC (Rc o)) = Fintype.card {x : V2 d // Q0 d x = cEps ε} := by
  rw [zeroCount_eq_card']
  have hQ : Q0 d (Rc o) = cEps ε := (himgC (Rc o)).1 ⟨o, rfl⟩
  trans Fintype.card {x : V2 d // Q0 d x = Q0 d (Rc o)}
  · refine Fintype.card_congr (Equiv.subtypeEquiv
      ((MC.symm : (Fin (2 * d) → ZMod 2) ≃ V2 d).trans (addRightEquiv (Rc o))) ?_)
    intro v
    show (Q0 d (MC.symm v + Rc o) + Q0 d (Rc o) = 0) ↔
      (Q0 d (MC.symm v + Rc o) = Q0 d (Rc o))
    exact ⟨fun h => z2_add_cancel _ _ h, fun h => by rw [h]; exact z2_self _⟩
  · rw [hQ]

/-- **The zero count of `qr` is the level-set cardinality.** -/
theorem zeroCount_qr_eq (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε) :
    zeroCount (qr MR (Rr o)) = Fintype.card {x : V2 d // Q0 d x = cEps ε} := by
  rw [zeroCount_eq_card']
  have hQ : Q0 d (Rr o) = cEps ε := (himgR (Rr o)).1 ⟨o, rfl⟩
  trans Fintype.card {x : V2 d // Q0 d x = Q0 d (Rr o)}
  · refine Fintype.card_congr (Equiv.subtypeEquiv
      ((MR.symm : (Fin (2 * d) → ZMod 2) ≃ V2 d).trans (addRightEquiv (Rr o))) ?_)
    intro v
    show (Q0 d (MR.symm v + Rr o) + Q0 d (Rr o) = 0) ↔
      (Q0 d (MR.symm v + Rr o) = Q0 d (Rr o))
    exact ⟨fun h => z2_add_cancel _ _ h, fun h => by rw [h]; exact z2_self _⟩
  · rw [hQ]

/-- **The two forms have the same number of zeros.** -/
theorem zeroCount_eq (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε)
    (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε) :
    zeroCount (qc MC (Rc o)) = zeroCount (qr MR (Rr o)) := by
  rw [zeroCount_qc_eq himgC, zeroCount_qr_eq himgR]

/-- **The level set has not exactly half the points.** -/
theorem two_mul_card_level_ne (hd : 1 ≤ d) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    2 * Fintype.card {x : V2 d // Q0 d x = cEps ε} ≠ 2 ^ (2 * d) := by
  intro h
  have hcast : (2 * (Fintype.card {x : V2 d // Q0 d x = cEps ε} : ℤ)) =
      (2 : ℤ) ^ (2 * d) := by
    exact_mod_cast h
  have h2d : (2 : ℤ) ^ (2 * d) = 2 * 2 ^ (2 * d - 1) := two_pow_pred (by omega)
  rcases hε with rfl | rfl
  · have hc : (Fintype.card {x : V2 d // Q0 d x = (0 : ZMod 2)} : ℤ) =
        2 ^ (2 * d - 1) + 2 ^ (d - 1) := by
      simpa using card_Q0_zero hd
    rw [show cEps (1 : ℤ) = 0 from rfl, hc, h2d] at hcast
    have hpos : (0 : ℤ) < 2 ^ (d - 1) := two_pow_pos_int _
    nlinarith
  · have hc : (Fintype.card {x : V2 d // Q0 d x = (1 : ZMod 2)} : ℤ) =
        2 ^ (2 * d - 1) - 2 ^ (d - 1) := by
      simpa using card_Q0_one hd
    rw [show cEps (-1 : ℤ) = 1 from rfl, hc, h2d] at hcast
    have hpos : (0 : ℤ) < 2 ^ (d - 1) := two_pow_pos_int _
    nlinarith

/-- The same, for `qr`. -/
theorem two_mul_zeroCount_qr_ne
    (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε)
    (hd : 1 ≤ d) (hε : ε = 1 ∨ ε = -1) :
    2 * zeroCount (qr MR (Rr o)) ≠ 2 ^ (2 * d) := by
  rw [zeroCount_qr_eq himgR]
  exact two_mul_card_level_ne hd hε

/-- **The two level sets split the space.** -/
theorem card_zero_add_card_one (f : (Fin (2 * d) → ZMod 2) → ZMod 2) :
    Fintype.card {y : Fin (2 * d) → ZMod 2 // f y = 0} +
        Fintype.card {y : Fin (2 * d) → ZMod 2 // f y = 1} = 2 ^ (2 * d) := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter (fun y : Fin (2 * d) → ZMod 2 => f y = 0))
      (Finset.univ.filter (fun y : Fin (2 * d) → ZMod 2 => f y = 1)) := by
    rw [Finset.disjoint_filter]
    rintro y - h0 h1
    rw [h0] at h1
    exact absurd h1 (by decide)
  have hunion :
      Finset.univ.filter (fun y : Fin (2 * d) → ZMod 2 => f y = 0) ∪
        Finset.univ.filter (fun y : Fin (2 * d) → ZMod 2 => f y = 1) = Finset.univ := by
    ext y
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_cases (f y)
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ] at hcard
  rw [Fintype.card_subtype (fun y : Fin (2 * d) → ZMod 2 => f y = 0),
    Fintype.card_subtype (fun y : Fin (2 * d) → ZMod 2 => f y = 1), ← hcard]
  simp

/-! ### The defect vector of the two coordinate systems -/

/-- **The defect vector.**  For a symplectic `T` there is an explicit `u₀` with
`qc ∘ T + qr = BC u₀`, and `qr u₀ = 0`. -/
theorem exists_defect
    (T : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (hT : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (T (MR u))) (MC.symm (T (MR v))) = stdSympF2 d u v)
    (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
    (hRc : Function.Injective Rc)
    (hcpC : ∀ a b e f : Fin n, cpc a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rc f = Rc a + Rc b + Rc e))
    (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε)
    (hccC : ∀ x : Fin n, (fun i => pqB (QF2.bf cpc o) (x, o) (bC (τ i))) = MC (Rc x + Rc o))
    (hRr : Function.Injective Rr)
    (hcpR : ∀ a b e f : Fin n, cpr a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rr f = Rr a + Rr b + Rr e))
    (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympC : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpc o) (bC i) (bC j) = if j = τ i then 1 else 0)
    (hsympR : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpr o) (bR i) (bR j) = if j = τ i then 1 else 0)
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o)) :
    ∃ u₀ : Fin (2 * d) → ZMod 2,
      (∀ w, qc MC (Rc o) (T w) + qr MR (Rr o) w = BC MC u₀ w) ∧
        qr MR (Rr o) u₀ = 0 := by
  classical
  have hBC : ∀ u v, BC MC u v = BR MR u v :=
    BC_eq_BR (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
      hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR hd
  have hDadd : ∀ x y, D (MC := MC) (MR := MR) T (Rc o) (Rr o) (x + y) =
      D (MC := MC) (MR := MR) T (Rc o) (Rr o) x + D (MC := MC) (MR := MR) T (Rc o) (Rr o) y :=
    D_add (MC := MC) (MR := MR) T hT (Rc o) (Rr o)
  set Dp : V2 d → ZMod 2 := fun y => D (MC := MC) (MR := MR) T (Rc o) (Rr o) (MC y) with hDp
  have hDpadd : ∀ x y, Dp (x + y) = Dp x + Dp y := by
    intro x y
    simp only [hDp, map_add]
    exact hDadd (MC x) (MC y)
  have hDp0 : Dp 0 = 0 := by
    simp only [hDp, map_zero]
    exact D_zero (MC := MC) (MR := MR) T (Rc o) (Rr o)
  have hDpsmul : ∀ (a : ZMod 2) (x : V2 d), Dp (a • x) = a • Dp x := by
    intro a x
    rcases zmod2_cases a with rfl | rfl
    · simpa using hDp0
    · rw [one_smul, one_smul]
  let u' : V2 d := uprime Dp
  let u₀ : Fin (2 * d) → ZMod 2 := MC u'
  have hu' : ∀ x : V2 d, Dp x = stdSympF2 d u' x := by
    intro x
    exact Dp_eq_form Dp hDpadd hDp0 hDpsmul x
  have hdef : ∀ w, qc MC (Rc o) (T w) + qr MR (Rr o) w = BC MC u₀ w := by
    intro w
    have h1 : D (MC := MC) (MR := MR) T (Rc o) (Rr o) w = Dp (MC.symm w) := by
      simp only [hDp, LinearEquiv.apply_symm_apply]
    have h2 : D (MC := MC) (MR := MR) T (Rc o) (Rr o) w = stdSympF2 d u' (MC.symm w) := by
      rw [h1]; exact hu' _
    have h3 : BC MC u₀ w = stdSympF2 d u' (MC.symm w) := by
      simp only [BC, u₀, u', LinearEquiv.symm_apply_apply]
    have h4 : qc MC (Rc o) (T w) + qr MR (Rr o) w =
        D (MC := MC) (MR := MR) T (Rc o) (Rr o) w := rfl
    rw [h4, h2, h3]
  refine ⟨u₀, hdef, ?_⟩
  -- the zero-count argument
  by_contra hqr
  have hq1 : qr MR (Rr o) u₀ = 1 := z2_nonzero_one _ hqr
  have hqT : zeroCount (fun w => qc MC (Rc o) (T w)) = zeroCount (qc MC (Rc o)) := by
    rw [zeroCount_eq_card', zeroCount_eq_card']
    exact Fintype.card_congr (Equiv.subtypeEquiv T.toEquiv (fun w => Iff.rfl))
  have hstep1 : Fintype.card {w : Fin (2 * d) → ZMod 2 //
        qr MR (Rr o) w + BC MC u₀ w = 0} = zeroCount (qc MC (Rc o)) := by
    rw [← hqT, zeroCount_eq_card']
    refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
    intro w
    have h0 := hdef w
    generalize qc MC (Rc o) (T w) = A at h0 ⊢
    generalize qr MR (Rr o) w = B at h0 ⊢
    generalize BC MC u₀ w = C at h0 ⊢
    revert A B C
    decide
  have hstep2 : Fintype.card {w : Fin (2 * d) → ZMod 2 //
        qr MR (Rr o) w + BC MC u₀ w = 0} =
      Fintype.card {y : Fin (2 * d) → ZMod 2 // qr MR (Rr o) y = qr MR (Rr o) u₀} := by
    have hcongr : Fintype.card {w : Fin (2 * d) → ZMod 2 //
        qr MR (Rr o) w + BC MC u₀ w = 0} =
        Fintype.card {w : Fin (2 * d) → ZMod 2 //
          qr MR (Rr o) w + BR MR u₀ w = 0} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight ?_)
      intro w
      rw [hBC u₀ w]
    rw [hcongr]
    exact (qfR (d := d) (MR := MR) (Rr o)).card_zeros_shift u₀
  have hstep3 : Fintype.card {y : Fin (2 * d) → ZMod 2 //
      qr MR (Rr o) y = qr MR (Rr o) u₀} = zeroCount (qr MR (Rr o)) := by
    rw [← hstep2, hstep1, zeroCount_eq himgC himgR]
  rw [hq1] at hstep3
  have hsplit := card_zero_add_card_one (d := d) (qr MR (Rr o))
  rw [← zeroCount_eq_card'] at hsplit
  have htwo : 2 * zeroCount (qr MR (Rr o)) = 2 ^ (2 * d) := by omega
  exact two_mul_zeroCount_qr_ne himgR (by omega) hε htwo

end QDef

end GaloisGroups.E2E.OuterSubs

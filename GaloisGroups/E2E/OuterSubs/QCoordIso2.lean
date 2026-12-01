import GaloisGroups.E2E.OuterSubs.QCoordIso1

/-!
# Family (Q): the two coordinate systems are related by a symplectic isometry

The complex and the residue coordinate maps `MC`, `MR` are produced by the same pairing formula
from the two symplectic families `bC`, `bR`.  Consequently they send the corresponding difference
vectors to the standard basis, and the transition map between the two coordinate systems is an
isometry of the standard alternating form.

* `coord_eq_single`: the coordinate image of a basis difference is the standard basis vector,
  `M (Vp R (b j)) = e_j`.
* `MC_single`, `MR_single`: the two specialisations.
* `indepC`, `indepR`, `baseC`, `baseR`: the two difference families as bases (step 2 of the defect
  correction).
* `E = MR.trans MC.symm`: the transition map; it is an isometry (`E_symp`).
* `BC`, `BR`: the two pulled-back pairings; they coincide (`BC_eq_BR`).
* `T`: the coordinate identification; `T (MR (dR i)) = MC (dC i)` and it is symplectic.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg

namespace QIso2

open QBil QCoord QF2 QCC QCoordMap QPol QInst QInst2

variable {n d : ℕ} {ε : ℤ}
variable {cpc cpr : Fin n → Fin n → Fin n → Fin n → Bool}
variable {Rc Rr : Fin n → V2 d} {o : Fin n}
variable {bC bR : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
variable {MC MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)}

/-! ### The coordinate image of a basis difference -/

/-- **The coordinate image of a basis difference.**  If `cc x i = pqB (bf cp o) (x, o) (b (τ i))`
and `cc x = M (R x + R o)`, then `M` sends the difference `R (b j).1 + R (b j).2` to the `j`-th
standard basis vector. -/
theorem coord_eq_single
    {cp : Fin n → Fin n → Fin n → Fin n → Bool} {R : Fin n → V2 d}
    {b : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
    {M : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)}
    (hR : Function.Injective R)
    (hcp : ∀ a b e f : Fin n, cp a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ R f = R a + R b + R e))
    (himg : ∀ v : V2 d, (∃ y, R y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsymp : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cp o) (b i) (b j) = if j = τ i then 1 else 0)
    (hcc : ∀ x : Fin n, (fun i => pqB (QF2.bf cp o) (x, o) (b (τ i))) = M (R x + R o))
    (j : Fin (2 * d)) :
    M (Vp R (b j)) = Pi.single j 1 := by
  classical
  have hp : M (R (b j).1 + R o) =
      (fun i => pqB (QF2.bf cp o) ((b j).1, o) (b (τ i))) := (hcc (b j).1).symm
  have hq : M (R (b j).2 + R o) =
      (fun i => pqB (QF2.bf cp o) ((b j).2, o) (b (τ i))) := (hcc (b j).2).symm
  have hsplit : Vp R (b j) = (R (b j).1 + R o) + (R (b j).2 + R o) := by
    simp only [Vp]
    rw [show (R (b j).1 + R o) + (R (b j).2 + R o) =
      R (b j).1 + R (b j).2 + (R o + R o) from by abel]
    rw [add_self_V2, add_zero]
  funext i
  have hval : M (Vp R (b j)) i =
      pqB (QF2.bf cp o) ((b j).1, o) (b (τ i)) +
        pqB (QF2.bf cp o) ((b j).2, o) (b (τ i)) := by
    rw [hsplit, map_add]
    change M (R (b j).1 + R o) i + M (R (b j).2 + R o) i = _
    rw [hp, hq]
  rw [hval, pqBf_spec (R := R) (c := cEps ε) hR hcp himg o ((b j).1, o) (b (τ i)),
    pqBf_spec (R := R) (c := cEps ε) hR hcp himg o ((b j).2, o) (b (τ i))]
  rw [← B_add_left]
  change stdSympF2 d ((R (b j).1 + R o) + (R (b j).2 + R o))
    (R (b (τ i)).1 + R (b (τ i)).2) =
      Pi.single (M := fun _ : Fin (2 * d) => ZMod 2) j 1 i
  rw [← hsplit]
  change stdSympF2 d (Vp R (b j)) (Vp R (b (τ i))) =
    Pi.single (M := fun _ : Fin (2 * d) => ZMod 2) j 1 i
  have hs := QIso.symp_of_pqB hR hcp himg hsymp j (τ i)
  rw [hs]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : τ i ≠ τ j := fun h => hij (by
      have h1 : τ (τ i) = τ (τ j) := by rw [h]
      rwa [hτ i, hτ j] at h1)
    rw [if_neg hne]
    exact (Pi.single_eq_of_ne (M := fun _ : Fin (2 * d) => ZMod 2) hij 1).symm

/-- **The complex coordinate image of a basis difference.** -/
theorem MC_single
    (hRc : Function.Injective Rc)
    (hcpC : ∀ a b e f : Fin n, cpc a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rc f = Rc a + Rc b + Rc e))
    (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympC : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpc o) (bC i) (bC j) = if j = τ i then 1 else 0)
    (hccC : ∀ x : Fin n, (fun i => pqB (QF2.bf cpc o) (x, o) (bC (τ i))) = MC (Rc x + Rc o))
    (i : Fin (2 * d)) :
    MC (Vp Rc (bC i)) = Pi.single i 1 :=
  coord_eq_single hRc hcpC himgC hτ hsympC hccC i

/-- **The residue coordinate image of a basis difference.** -/
theorem MR_single
    (hRr : Function.Injective Rr)
    (hcpR : ∀ a b e f : Fin n, cpr a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rr f = Rr a + Rr b + Rr e))
    (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympR : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpr o) (bR i) (bR j) = if j = τ i then 1 else 0)
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (i : Fin (2 * d)) :
    MR (Vp Rr (bR i)) = Pi.single i 1 :=
  coord_eq_single hRr hcpR himgR hτ hsympR hccR i

/-! ### The two difference families as bases -/

/-- The complex difference family is linearly independent. -/
theorem indepC
    (hRc : Function.Injective Rc)
    (hcpC : ∀ a b e f : Fin n, cpc a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rc f = Rc a + Rc b + Rc e))
    (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympC : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpc o) (bC i) (bC j) = if j = τ i then 1 else 0) :
    LinearIndependent (ZMod 2) (fun i => Vp Rc (bC i)) :=
  QIso.indep_of_symp hτ (QIso.symp_of_pqB hRc hcpC himgC hsympC)

/-- The residue difference family is linearly independent. -/
theorem indepR
    (hRr : Function.Injective Rr)
    (hcpR : ∀ a b e f : Fin n, cpr a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rr f = Rr a + Rr b + Rr e))
    (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympR : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpr o) (bR i) (bR j) = if j = τ i then 1 else 0) :
    LinearIndependent (ZMod 2) (fun i => Vp Rr (bR i)) :=
  QIso.indep_of_symp hτ (QIso.symp_of_pqB hRr hcpR himgR hsympR)

/-- The complex difference family as a basis. -/
noncomputable def baseC
    (hRc : Function.Injective Rc)
    (hcpC : ∀ a b e f : Fin n, cpc a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rc f = Rc a + Rc b + Rc e))
    (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympC : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpc o) (bC i) (bC j) = if j = τ i then 1 else 0)
    (hd : 4 ≤ d) :
    Module.Basis (Fin (2 * d)) (ZMod 2) (V2 d) :=
  haveI : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (indepC hRc hcpC himgC hτ hsympC)
    (by rw [QCC.finrank_V2]; simp)

/-- The residue difference family as a basis. -/
noncomputable def baseR
    (hRr : Function.Injective Rr)
    (hcpR : ∀ a b e f : Fin n, cpr a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rr f = Rr a + Rr b + Rr e))
    (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympR : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpr o) (bR i) (bR j) = if j = τ i then 1 else 0)
    (hd : 4 ≤ d) :
    Module.Basis (Fin (2 * d)) (ZMod 2) (V2 d) :=
  haveI : Nonempty (Fin (2 * d)) := ⟨⟨0, by omega⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (indepR hRr hcpR himgR hτ hsympR)
    (by rw [QCC.finrank_V2]; simp)

theorem baseC_apply
    (hRc : Function.Injective Rc)
    (hcpC : ∀ a b e f : Fin n, cpc a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rc f = Rc a + Rc b + Rc e))
    (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympC : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpc o) (bC i) (bC j) = if j = τ i then 1 else 0)
    (hd : 4 ≤ d) (i : Fin (2 * d)) :
    baseC (o := o) hRc hcpC himgC hτ hsympC hd i = Vp Rc (bC i) := by
  simp [baseC]

theorem baseR_apply
    (hRr : Function.Injective Rr)
    (hcpR : ∀ a b e f : Fin n, cpr a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧ Rr f = Rr a + Rr b + Rr e))
    (himgR : ∀ v : V2 d, (∃ y, Rr y = v) ↔ Q0 d v = cEps ε)
    (hτ : ∀ i, τ (τ i) = i)
    (hsympR : ∀ i j : Fin (2 * d),
      pqB (QF2.bf cpr o) (bR i) (bR j) = if j = τ i then 1 else 0)
    (hd : 4 ≤ d) (i : Fin (2 * d)) :
    baseR (o := o) hRr hcpR himgR hτ hsympR hd i = Vp Rr (bR i) := by
  simp [baseR]

/-! ### The transition map -/

/-- The transition map between the two coordinate systems, `MR.trans MC.symm`. -/
noncomputable def E (MC : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)) : V2 d ≃ₗ[ZMod 2] V2 d :=
  MR.trans MC.symm

theorem E_apply (u : V2 d) : E MC MR u = MC.symm (MR u) := rfl

/-- The transition map sends the residue basis difference to the complex one. -/
theorem E_dR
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
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (i : Fin (2 * d)) :
    E MC MR (Vp Rr (bR i)) = Vp Rc (bC i) := by
  show MC.symm (MR (Vp Rr (bR i))) = Vp Rc (bC i)
  rw [MR_single hRr hcpR himgR hτ hsympR hccR i,
    ← MC_single hRc hcpC himgC hτ hsympC hccC i]
  exact MC.symm_apply_apply _

/-- **The transition map is an isometry of the standard form.** -/
theorem E_symp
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
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (hd : 4 ≤ d) (u v : V2 d) :
    stdSympF2 d (E MC MR u) (E MC MR v) = stdSympF2 d u v := by
  have hform :
      (BLin d).comp (E MC MR : V2 d →ₗ[ZMod 2] V2 d) (E MC MR : V2 d →ₗ[ZMod 2] V2 d) =
        BLin d := by
    refine LinearMap.BilinForm.ext_basis (b := baseR (o := o) hRr hcpR himgR hτ hsympR hd) ?_
    intro i j
    rw [LinearMap.BilinForm.comp_apply, BLin_apply, BLin_apply,
      baseR_apply (o := o) hRr hcpR himgR hτ hsympR hd i,
      baseR_apply (o := o) hRr hcpR himgR hτ hsympR hd j]
    change stdSympF2 d (E MC MR (Vp Rr (bR i))) (E MC MR (Vp Rr (bR j))) =
      stdSympF2 d (Vp Rr (bR i)) (Vp Rr (bR j))
    rw [E_dR (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
        hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR i,
      E_dR (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
        hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR j]
    exact QIso.gram_eq hRc hRr hcpC hcpR himgC himgR hsympC hsympR i j
  have := congrArg (fun F : LinearMap.BilinForm (ZMod 2) (V2 d) => F u v) hform
  simpa [LinearMap.BilinForm.comp_apply, BLin_apply] using this

/-! ### The two pulled-back pairings -/

/-- The alternating form of the complex coordinates. -/
def BC (MC : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (u v : Fin (2 * d) → ZMod 2) : ZMod 2 :=
  stdSympF2 d (MC.symm u) (MC.symm v)

/-- The alternating form of the residue coordinates. -/
def BR (MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (u v : Fin (2 * d) → ZMod 2) : ZMod 2 :=
  stdSympF2 d (MR.symm u) (MR.symm v)

/-- **The two pulled-back pairings coincide.** -/
theorem BC_eq_BR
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
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (hd : 4 ≤ d) (u v : Fin (2 * d) → ZMod 2) :
    BC MC u v = BR MR u v := by
  have h := E_symp (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
    hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR hd (MR.symm u) (MR.symm v)
  simpa [BC, BR, E] using h

/-- **The coordinate-transported isometry.** -/
theorem coord_symp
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
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (hd : 4 ≤ d) (u v : V2 d) :
    stdSympF2 d (MC.symm (MR u)) (MC.symm (MR v)) = stdSympF2 d u v := by
  have h := E_symp (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
    hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR hd u v
  simpa [E] using h

/-! ### The coordinate identification -/

/-- The coordinate identification used on the `qc` side; it is the identity map. -/
noncomputable def T (d : ℕ) :
    (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2) :=
  LinearEquiv.refl (ZMod 2) _

/-- **The coordinate identification matches the two basis differences.** -/
theorem T_MR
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
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (i : Fin (2 * d)) :
    T d (MR (Vp Rr (bR i))) = MC (Vp Rc (bC i)) := by
  show MR (Vp Rr (bR i)) = MC (Vp Rc (bC i))
  rw [MR_single hRr hcpR himgR hτ hsympR hccR i,
    MC_single hRc hcpC himgC hτ hsympC hccC i]

/-- **The coordinate identification is symplectic.** -/
theorem T_symp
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
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (hd : 4 ≤ d) (u v : V2 d) :
    stdSympF2 d (MC.symm (T d (MR u))) (MC.symm (T d (MR v))) = stdSympF2 d u v := by
  simpa [T] using
    coord_symp (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
      hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR hd u v

/-- The coordinate identification preserves the complex pairing. -/
theorem T_BC (u v : Fin (2 * d) → ZMod 2) :
    BC MC (T d u) (T d v) = BC MC u v := by
  simp [T]

end QIso2

end GaloisGroups.E2E.OuterSubs

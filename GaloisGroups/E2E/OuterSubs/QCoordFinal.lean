import GaloisGroups.E2E.OuterSubs.QCoordDefect
import GaloisGroups.E2E.OuterSubs.QCoordBasis

/-!
# Family (Q): the symplectic isometry of the two reconstructed forms

The defect vector `u₀` of `QCoordDefect` turns the pair `(qc, qr)` into an isometric pair by the
transvection `x ↦ x + BC x u₀ • u₀`.  The main result is parametric in the linear equivalence `T`
of the coordinate space: only its symplectic property
`∀ u v, B (MC⁻¹ (T (MR u))) (MC⁻¹ (T (MR v))) = B u v` enters.  The computable coordinate programs
supply such a `T` from their isometry search; `exists_symp_isometry` instantiates the general
statement with the noncomputable witness of `QCoordIso2`.

* `transv_symp`: the transvection is symplectic for an alternating form.
* `transvEquiv`: the transvection as a linear equivalence.
* `exists_symp_isometry_of_T`: the parametric correction theorem.
* `exists_symp_isometry`: the same with the explicit `T` of `QCoordIso2`.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg

namespace QFinal

open QBil QCoord QF2 QCC QCoordMap QPol QInst QInst2 QIso2 QDef

variable {n d : ℕ} {ε : ℤ}
variable {cpc cpr : Fin n → Fin n → Fin n → Fin n → Bool}
variable {Rc Rr : Fin n → V2 d} {o : Fin n}
variable {bC bR : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
variable {MC MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)}

/-! ### The transvection -/

/-- **A transvection is symplectic.** -/
theorem transv_symp {m : ℕ} (B : LinearMap.BilinForm (ZMod 2) (QV m))
    (hB : B.IsAlt) (u₀ x y : QV m) :
    B (x + B x u₀ • u₀) (y + B y u₀ • u₀) = B x y := by
  have hcomm : B u₀ y = B y u₀ := (QForm.bform_comm B hB y u₀).symm
  have hself : B u₀ u₀ = 0 := hB u₀
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hcomm, hself]
  generalize B x y = A
  generalize B x u₀ = a
  generalize B y u₀ = b
  revert A a b
  decide

/-- The transvection `x ↦ x + B x u₀ • u₀` as a linear equivalence. -/
noncomputable def transvEquiv {m : ℕ} (B : LinearMap.BilinForm (ZMod 2) (QV m))
    (hB : B.IsAlt) (u₀ : QV m) : QV m ≃ₗ[ZMod 2] QV m where
  toFun x := x + B x u₀ • u₀
  invFun x := x + B x u₀ • u₀
  left_inv x := by
    have h : B (x + B x u₀ • u₀) u₀ = B x u₀ := by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB u₀, mul_zero, add_zero]
    show x + B x u₀ • u₀ + B (x + B x u₀ • u₀) u₀ • u₀ = x
    rw [h, add_assoc, ← add_smul]
    have h2 : B x u₀ + B x u₀ = 0 := CharTwo.add_self_eq_zero _
    rw [h2, zero_smul, add_zero]
  right_inv x := by
    have h : B (x + B x u₀ • u₀) u₀ = B x u₀ := by
      rw [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hB u₀, mul_zero, add_zero]
    show x + B x u₀ • u₀ + B (x + B x u₀ • u₀) u₀ • u₀ = x
    rw [h, add_assoc, ← add_smul]
    have h2 : B x u₀ + B x u₀ = 0 := CharTwo.add_self_eq_zero _
    rw [h2, zero_smul, add_zero]
  map_add' x y := by
    show x + y + B (x + y) u₀ • u₀ = (x + B x u₀ • u₀) + (y + B y u₀ • u₀)
    rw [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' a x := by
    show a • x + B (a • x) u₀ • u₀ = a • (x + B x u₀ • u₀)
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul, smul_add]

theorem transvEquiv_apply {m : ℕ} (B : LinearMap.BilinForm (ZMod 2) (QV m))
    (hB : B.IsAlt) (u₀ x : QV m) :
    transvEquiv B hB u₀ x = x + B x u₀ • u₀ := rfl

/-! ### The parametric correction -/

/-- **The defect correction, parametric in the symplectic coordinate equivalence `T`.** -/
theorem exists_symp_isometry_of_T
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
    (hccR : ∀ x : Fin n, (fun i => pqB (QF2.bf cpr o) (x, o) (bR (τ i))) = MR (Rr x + Rr o))
    (T : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (hT : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (T (MR u))) (MC.symm (T (MR v))) = stdSympF2 d u v) :
    ∃ T' : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2),
      (∀ u v : V2 d,
        stdSympF2 d (MC.symm (T' (MR u))) (MC.symm (T' (MR v))) = stdSympF2 d u v) ∧
      (∀ w, Q0 d (MC.symm (T' w) + Rc o) = Q0 d (MR.symm w + Rr o)) := by
  classical
  obtain ⟨u₀, hdef, hqr⟩ :=
    exists_defect (MC := MC) (MR := MR) (d := d) (ε := ε) (o := o) (Rc := Rc) (Rr := Rr)
      (bC := bC) (bR := bR) (τ := τ) (cpc := cpc) (cpr := cpr)
      T hT hd hε hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR
  have hBC : ∀ u v : Fin (2 * d) → ZMod 2, BC MC u v = BR MR u v :=
    BC_eq_BR (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
      hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR hd
  have hQ0Rc : Q0 d (Rc o) = cEps ε := (himgC (Rc o)).1 ⟨o, rfl⟩
  have hQ0Rr : Q0 d (Rr o) = cEps ε := (himgR (Rr o)).1 ⟨o, rfl⟩
  -- the alternating form of the complex coordinates, as a bilinear form
  let B : LinearMap.BilinForm (ZMod 2) (Fin (2 * d) → ZMod 2) :=
    (BLin d).comp (MC.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] V2 d)
      (MC.symm : (Fin (2 * d) → ZMod 2) →ₗ[ZMod 2] V2 d)
  have hBapp : ∀ u v : Fin (2 * d) → ZMod 2, B u v = BC MC u v := by
    intro u v
    rw [LinearMap.BilinForm.comp_apply, BLin_apply]
    rfl
  have hBa : B.IsAlt := fun x => by
    rw [hBapp]
    exact B_self _
  have hqc : ∀ u v, polarF (qc MC (Rc o)) u v = B u v := by
    intro u v
    rw [polar_qc, hBapp]
  have hTsymp : ∀ u v, B (T u) (T v) = B u v := by
    intro u v
    rw [hBapp, hBapp, T_BC_eq_BR (MC := MC) (MR := MR) T hT u v, hBC u v]
  have hmain : ∀ x, qc MC (Rc o) (T (x + B x u₀ • u₀)) = qr MR (Rr o) x :=
    defect_fix B hBa hqc (map_add T) (map_smul T) hTsymp
      (fun x => by rw [hBapp]; exact hdef x) hqr
  refine ⟨(transvEquiv B hBa u₀).trans T, ?_, ?_⟩
  · intro u v
    show BC MC (T ((transvEquiv B hBa u₀) (MR u)))
      (T ((transvEquiv B hBa u₀) (MR v))) = stdSympF2 d u v
    rw [T_BC_eq_BR (MC := MC) (MR := MR) T hT
      ((transvEquiv B hBa u₀) (MR u)) ((transvEquiv B hBa u₀) (MR v))]
    have hτ : ∀ x y : Fin (2 * d) → ZMod 2,
        BR MR ((transvEquiv B hBa u₀) x) ((transvEquiv B hBa u₀) y) = BR MR x y := by
      intro x y
      rw [← hBC ((transvEquiv B hBa u₀) x) ((transvEquiv B hBa u₀) y), ← hBC x y]
      show BC MC (x + B x u₀ • u₀) (y + B y u₀ • u₀) = BC MC x y
      rw [← hBapp]
      exact transv_symp B hBa u₀ x y
    rw [hτ (MR u) (MR v)]
    simp only [BR, LinearEquiv.symm_apply_apply]
  · intro w
    have h1 : qc MC (Rc o) ((transvEquiv B hBa u₀).trans T w) =
        qr MR (Rr o) w := hmain w
    have hqc' : qc MC (Rc o) ((transvEquiv B hBa u₀).trans T w) =
        Q0 d (MC.symm ((transvEquiv B hBa u₀).trans T w) + Rc o) + Q0 d (Rc o) := rfl
    have hqr' : qr MR (Rr o) w =
        Q0 d (MR.symm w + Rr o) + Q0 d (Rr o) := rfl
    rw [hqc', hqr'] at h1
    rw [show Q0 d (Rr o) = Q0 d (Rc o) from by rw [hQ0Rr, hQ0Rc]] at h1
    exact add_right_cancel h1

/-- **The defect correction with the explicit coordinate identification.** -/
theorem exists_symp_isometry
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
    ∃ T' : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2),
      (∀ u v : V2 d,
        stdSympF2 d (MC.symm (T' (MR u))) (MC.symm (T' (MR v))) = stdSympF2 d u v) ∧
      (∀ w, Q0 d (MC.symm (T' w) + Rc o) = Q0 d (MR.symm w + Rr o)) :=
  exists_symp_isometry_of_T (MC := MC) (MR := MR) (d := d) (ε := ε) (o := o) (Rc := Rc) (Rr := Rr)
    (bC := bC) (bR := bR) (τ := τ) (cpc := cpc) (cpr := cpr) hd hε hRc hcpC himgC hccC
    hRr hcpR himgR hτ hsympC hsympR hccR (T d)
    (T_symp (bC := bC) (bR := bR) (τ := τ) (o := o) (MC := MC) (MR := MR)
      hRc hcpC himgC hccC hRr hcpR himgR hτ hsympC hsympR hccR hd)

/-! ### Construction of the coordinate permutation -/

/-- **The coordinate permutation and the `A`-clause.**  Given the two coordinate maps and the
corrected isometry `T'`, there is a permutation `ιp` with `ccC (ιp x) = T' (ccR x)`, and
`ιp * ρ ∈ G`. -/
theorem exists_coordPerm_mem {n d : ℕ} {ε : ℤ} {G : Subgroup (Perm (Fin n))}
    (hd : 1 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε} (hGι : tr ι G = Sp2dOmega d ε)
    {ρ : Perm (Fin n)} {Rc Rr : Fin n → V2 d} {oR : Fin n}
    (hRc : ∀ x, Rc x = Rv hd hε ι x)
    (hRr : ∀ x, Rr x = Rc (ρ⁻¹ x))
    (himgC : ∀ v : V2 d, (∃ y, Rc y = v) ↔ Q0 d v = cEps ε)
    {MC MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2)}
    {ccC ccR : Fin n → (Fin (2 * d) → ZMod 2)}
    (hC : ∀ x, ccC x = MC (Rc x + Rc oR))
    (hR : ∀ x, ccR x = MR (Rr x + Rr oR))
    (T' : (Fin (2 * d) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2))
    (hQT : ∀ w, Q0 d (MC.symm (T' w) + Rc oR) = Q0 d (MR.symm w + Rr oR))
    (hg : ∀ u v : V2 d,
      stdSympF2 d (MC.symm (T' (MR u))) (MC.symm (T' (MR v))) = stdSympF2 d u v) :
    ∃ ιp : Perm (Fin n), (∀ x, ccC (ιp x) = T' (ccR x)) ∧ ιp * ρ ∈ G := by
  classical
  have hex : ∀ x : Fin n, ∃ y, ccC y = T' (ccR x) := by
    intro x
    have h1 : Q0 d (MC.symm (T' (ccR x)) + Rc oR) = cEps ε := by
      rw [hQT (ccR x)]
      have hx : MR.symm (ccR x) = Rr x + Rr oR := by
        rw [hR]
        simp
      rw [hx, show Rr x + Rr oR + Rr oR = Rr x + (Rr oR + Rr oR) from by abel,
        add_self_V2, add_zero, hRr, hRc]
      exact Q0_Rv hd hε ι (ρ⁻¹ x)
    obtain ⟨y, hy⟩ := (himgC (MC.symm (T' (ccR x)) + Rc oR)).2 h1
    refine ⟨y, ?_⟩
    rw [hC y]
    have hy' : Rc y + Rc oR = MC.symm (T' (ccR x)) := by
      rw [hy, show MC.symm (T' (ccR x)) + Rc oR + Rc oR =
        MC.symm (T' (ccR x)) + (Rc oR + Rc oR) from by abel, add_self_V2, add_zero]
    rw [hy', LinearEquiv.apply_symm_apply]
  choose f hf using hex
  have hfinj : Function.Injective f := by
    intro x y hxy
    have h1 : T' (ccR x) = T' (ccR y) := by rw [← hf x, ← hf y, hxy]
    have h2 : ccR x = ccR y := T'.injective h1
    have h3 : MR.symm (ccR x) = MR.symm (ccR y) := congrArg MR.symm h2
    rw [hR, hR] at h3
    simp only [LinearEquiv.symm_apply_apply] at h3
    have h4 : Rr x = Rr y := add_right_cancel h3
    rw [hRr, hRr] at h4
    rw [hRc, hRc] at h4
    exact ρ⁻¹.injective (Rv_inj hd hε ι h4)
  have hfsurj : Function.Surjective f := (Finite.injective_iff_surjective).1 hfinj
  let ιp : Perm (Fin n) := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  have hιp : ∀ x, ccC (ιp x) = T' (ccR x) := fun x => hf x
  exact ⟨ιp, hιp, QAsm.mem_mul_of_coordMaps hd hε hGι hRc hRr hC hR T' hQT hg hιp⟩

/-! ### The conditional `(Q)` coordinatization with the basis search -/

/-- **Conditional `(Q)` coordinatization.**  This is the statement that the program
`coordFastQ` will satisfy once its search is wired: the basis search `gsBasis` supplies the two
symplectic families, the coordinate packs and the isometry produce the corrected `T'`, and the
last mile yields a permutation `ιp` with `ιp * relab ℓ ℓ' ∈ genGroup gA`. -/
theorem coordFastQ_exists_good_of_gsBasis
    {f : ℤ[X]} [NeZero f.natDegree] {ℓ ℓ' : Labelling f}
    {gS gA : List (Perm (Fin f.natDegree))}
    {d : ℕ} {ε : ℤ} (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin f.natDegree ≃ OmegaEps (stdSympF2 d) d ε}
    (hGι : tr ι (GalLab f ℓ) = Sp2dOmega d ε)
    (hgenA : genGroup gA = GalLab f ℓ)
    (lit : Literature)
    {O3 R3 : List (List (Finset (Fin f.natDegree)))}
    {outT3 resT3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    {outT4 resT4 : List (List (Fin 4 ↪ Fin f.natDegree))}
    (hO3 : OrbitOK (GalLab f ℓ) O3) (hR3 : OrbitOK (GalLab f ℓ') R3)
    (houtT3 : TupOK 3 (GalLab f ℓ) outT3) (houtT4 : TupOK 4 (GalLab f ℓ) outT4)
    (hresT3 : TupOK 3 (GalLab f ℓ') resT3) (hresT4 : TupOK 4 (GalLab f ℓ') resT4)
    (o : Fin f.natDegree)
    (hgsC : ∃ b : Fin (2 * d) → Fin f.natDegree × Fin f.natDegree,
      QCoordBasis.gsBasis (complB outT3 outT4) o d = some b ∧
        ∀ i j : Fin (2 * d),
          pqB (QF2.bf (complB outT3 outT4) o) (b i) (b j) =
            if j = QCoordBasis.pairSwap d i then 1 else 0)
    (hgsR : ∃ b : Fin (2 * d) → Fin f.natDegree × Fin f.natDegree,
      QCoordBasis.gsBasis (complB resT3 resT4) o d = some b ∧
        ∀ i j : Fin (2 * d),
          pqB (QF2.bf (complB resT3 resT4) o) (b i) (b j) =
            if j = QCoordBasis.pairSwap d i then 1 else 0) :
    ∃ ιp : Perm (Fin f.natDegree), ιp * relab ℓ ℓ' ∈ genGroup gA := by
  classical
  have hd1 : 1 ≤ d := by omega
  obtain ⟨bC, -, hsympC⟩ := hgsC
  obtain ⟨bR, -, hsympR⟩ := hgsR
  have hG' : tr ((relab ℓ ℓ')⁻¹.trans ι) (GalLab f ℓ') = Sp2dOmega d ε :=
    QInst.tr_relab (ℓ := ℓ) (ℓ' := ℓ') hGι
  -- the two coordinate packs
  obtain ⟨MC, hccC, -⟩ :=
    QInst2.exists_coordPackC (G := GalLab f ℓ) (outT3 := outT3) (outT4 := outT4)
      (ι := ι) hd hε hGι houtT3 houtT4 (b := bC) (τ := QCoordBasis.pairSwap d)
      (QCoordBasis.pairSwap_invol d) (QCoordBasis.pairSwap_ne d) o hsympC
  obtain ⟨MR, hccR, -⟩ :=
    QInst2.exists_coordPackR (f := f) (ℓ := ℓ) (ℓ' := ℓ')
      (d := d) (ε := ε) (ι := ι) hd hε hGι hresT3 hresT4 (b := bR)
      (τ := QCoordBasis.pairSwap d)
      (QCoordBasis.pairSwap_invol d) (QCoordBasis.pairSwap_ne d) o hsympR
  -- the corrected isometry
  obtain ⟨T', hg, hQT⟩ :=
    exists_symp_isometry (MC := MC) (MR := MR) (d := d) (ε := ε) (o := o)
      (Rc := fun x => Rv hd1 hε ι x)
      (Rr := fun x => Rv hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) x)
      (bC := bC) (bR := bR) (τ := QCoordBasis.pairSwap d)
      (cpc := complB outT3 outT4) (cpr := complB resT3 resT4)
      hd hε (fun x y h => Rv_inj hd1 hε ι h)
      (fun a b e f => complB_strong hd hε hGι houtT3 houtT4 a b e f)
      (himg_complex hd1 hε ι) hccC
      (fun x y h => Rv_inj hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) h)
      (fun a b e f => complB_strong hd hε hG' hresT3 hresT4 a b e f)
      (himg_complex hd1 hε ((relab ℓ ℓ')⁻¹.trans ι))
      (QCoordBasis.pairSwap_invol d) hsympC hsympR hccR
  -- the coordinate permutation
  obtain ⟨ιp, -, hmem⟩ :=
    exists_coordPerm_mem (G := GalLab f ℓ) (d := d) (ε := ε) (oR := o)
      (ι := ι) hd1 hε hGι (ρ := relab ℓ ℓ')
      (Rc := fun x => Rv hd1 hε ι x)
      (Rr := fun x => Rv hd1 hε ((relab ℓ ℓ')⁻¹.trans ι) x)
      (fun x => rfl) (fun x => rfl) (himg_complex hd1 hε ι)
      (MC := MC) (MR := MR)
      (ccC := fun x i => pqB (QF2.bf (complB outT3 outT4) o) (x, o)
        (bC (QCoordBasis.pairSwap d i)))
      (ccR := fun x i => pqB (QF2.bf (complB resT3 resT4) o) (x, o)
        (bR (QCoordBasis.pairSwap d i)))
      hccC hccR T' hQT hg
  exact ⟨ιp, by rw [hgenA]; exact hmem⟩

end QFinal

end GaloisGroups.E2E.OuterSubs

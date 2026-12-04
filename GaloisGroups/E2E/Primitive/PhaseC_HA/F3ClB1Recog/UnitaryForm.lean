import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.FieldOps
import GaloisGroups.E2E.Primitive.ClassicalCert

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open scoped Classical
open GaloisGroups.E2E.Primitive

/-!
# Unitary Hermitian Form Solver

Computable Frobenius involution checker `checkFrobAut` and linear solver `solveUnitaryForm?` over
`FFOps q` for recovering a unique nondegenerate `σ`-Hermitian form vanishing on an isotropic orbit,
together with geometric uniqueness `hermForm_unique_of_vanish_isotropic` and soundness/completeness.
-/

/-! ### 1. Computable Frobenius checker and unitary form solver -/

/-- Check that `frob : Fin q → Fin q` is an order-`2` field automorphism of `(Fin q, ops)`. -/
def checkFrobAut (q : ℕ) (ops : FFOps q) (frob : Fin q → Fin q) : Bool :=
  let elems := List.finRange q
  frob ops.zero == ops.zero &&
  frob ops.one == ops.one &&
  elems.any (fun α => frob α != α) &&
  elems.all (fun x =>
    frob (frob x) == x &&
    elems.all (fun y =>
      frob (ops.add x y) == ops.add (frob x) (frob y) &&
      frob (ops.mul x y) == ops.mul (frob x) (frob y)))

/-- Strict upper-triangular pairs `(i, j)` with `0 ≤ i < j < a0`. -/
def strictPairs (a0 : ℕ) : List (Fin a0 × Fin a0) :=
  (List.finRange a0).flatMap fun i =>
    ((List.finRange a0).filter fun j => decide (i.1 < j.1)).map fun j => (i, j)

/-- Coefficient row in `M = a0^2` unknowns over `F₀ = Fix(frob)` for `B(v, v) = 0`. -/
def hermRow {q : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (α : Fin q) (a0 : ℕ)
    (sp : List (Fin a0 × Fin a0)) (v : Fin a0 → Fin q) : Array (Fin q) :=
  let diagPart := (List.finRange a0).map fun i => ops.mul (frob (v i)) (v i)
  let offPart := sp.flatMap fun (i, j) =>
    let t := ops.mul (frob (v i)) (v j)
    let u := ops.mul α t
    [ops.add t (frob t), ops.add u (frob u)]
  (diagPart ++ offPart).toArray

/-- Reconstruct Hermitian matrix `hMat` from length-`a0^2` `F₀`-vector `cVec`. -/
def hMatOfVec {q : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (α : Fin q) (a0 : ℕ)
    (sp : List (Fin a0 × Fin a0)) (cVec : Array (Fin q)) : Fin a0 → Fin a0 → Fin q :=
  fun i j =>
    if i == j then cVec.getD i.1 ops.zero
    else if i.1 < j.1 then
      let idx := sp.findIdx fun p => p.1 == i && p.2 == j
      let a := cVec.getD (a0 + 2 * idx) ops.zero
      let b := cVec.getD (a0 + 2 * idx + 1) ops.zero
      ops.add a (ops.mul b α)
    else
      let idx := sp.findIdx fun p => p.1 == j && p.2 == i
      let a := cVec.getD (a0 + 2 * idx) ops.zero
      let b := cVec.getD (a0 + 2 * idx + 1) ops.zero
      frob (ops.add a (ops.mul b α))

/-- Evaluate Hermitian norm `B(v, v) = ∑_{i, j} frob (v i) * hMat i j * v j`. -/
def evalHermMat {q : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (a0 : ℕ)
    (hMat : Fin a0 → Fin a0 → Fin q) (v : Fin a0 → Fin q) : Fin q :=
  (List.finRange a0).foldl (fun acc i =>
    (List.finRange a0).foldl (fun acc2 j =>
      ops.add acc2 (ops.mul (frob (v i)) (ops.mul (hMat i j) (v j)))) acc) ops.zero

/-- Rows of Hermitian matrix `hMat`. -/
def hermRows {q : ℕ} (a0 : ℕ) (hMat : Fin a0 → Fin a0 → Fin q) : List (Array (Fin q)) :=
  (List.finRange a0).map fun i => Array.ofFn fun j : Fin a0 => hMat i j

/-- Solve for a unique 1-D nondegenerate `frob`-Hermitian form vanishing on `Z`. -/
def solveUnitaryForm? {n q : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (a0 : ℕ)
    (coord : Fin n → Fin a0 → Fin q) (Z : List (Fin n)) :
    Option (Fin a0 → Fin a0 → Fin q) :=
  match (List.finRange q).find? fun α => frob α != α with
  | none => none
  | some α =>
    let sp := strictPairs a0
    let M := a0 + 2 * sp.length
    if M == 0 then none
    else
      let pivs := Z.foldl (fun acc z =>
        insertRREF ops M acc (hermRow ops frob α a0 sp (coord z))) []
      if pivs.length != M - 1 then none
      else
        match extractNullVec ops M pivs with
        | none => none
        | some cVec =>
          if !(List.range M).any (fun k => cVec.getD k ops.zero != ops.zero) then none
          else if !(List.range M).all (fun k =>
              let v := cVec.getD k ops.zero
              frob v == v) then none
          else
            let hMat := hMatOfVec ops frob α a0 sp cVec
            if Z.any (fun z => evalHermMat ops frob a0 hMat (coord z) != ops.zero) then none
            else if matRank ops a0 (hermRows a0 hMat) != a0 then none
            else some hMat

#assert_computable checkFrobAut strictPairs hermRow hMatOfVec evalHermMat hermRows solveUnitaryForm?

noncomputable section

/-! ### 2. Transported Hermitian form and geometric uniqueness -/

/-- Transport `hMat` via `ρ : Fin q → GaloisField p fDeg` to a sesquilinear form on
`Fin a0 → GaloisField p fDeg`. -/
def hermFormOfMat {p fDeg a0 q : ℕ} [Fact p.Prime]
    (σ : GaloisField p fDeg ≃+* GaloisField p fDeg)
    (ρ : Fin q → GaloisField p fDeg) (hMat : Fin a0 → Fin a0 → Fin q) :
    (Fin a0 → GaloisField p fDeg) → (Fin a0 → GaloisField p fDeg) → GaloisField p fDeg :=
  fun u v => ∑ i : Fin a0, ∑ j : Fin a0, σ (u i) * ρ (hMat i j) * v j

private theorem invol_apply {K : Type*} [Ring K] {σ : K ≃+* K} (hσ : σ.symm = σ) (x : K) :
    σ (σ x) = x := by
  have := congrArg (fun f : K ≃+* K => f (σ x)) hσ.symm
  simpa using this

private theorem herm_span_isotropic_eq_top {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) (h2 : 2 ≤ Module.finrank K V) :
    Submodule.span K {v : V | B v v = 0} = ⊤ := by
  obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ hne hB h2
  have hfe : B f e = 1 := by rw [hB.2.2.1, hef, map_one]
  rw [eq_top_iff]; intro v _
  let c₁ := B f v
  let c₂ := B e v
  let z := v - c₁ • e - c₂ • f
  have hze : B e z = 0 := by
    simp only [z, hermitian_sub_right hB, hB.2.1, hee, hef, mul_zero, mul_one, sub_zero, c₂]; ring
  have hzf : B f z = 0 := by
    simp only [z, hermitian_sub_right hB, hB.2.1, hff, hfe, mul_zero, mul_one, sub_zero, c₁]; ring
  have hzez : B z e = 0 := by rw [hB.2.2.1, hze, map_zero]
  have hzfz : B z f = 0 := by rw [hB.2.2.1, hzf, map_zero]
  obtain ⟨t, ht⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B z z)
    (by rw [map_neg, hermitian_self_fixed hB z])
  have htz : B (e + t • f + z) (e + t • f + z) = 0 := by
    simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
      hee, hff, hef, hfe, hze, hzf, hzez, hzfz, mul_zero, mul_one, add_zero, zero_add]
    linear_combination ht
  have hv_eq : v = (e + t • f + z) + (c₁ - 1) • e + (c₂ - t) • f := by
    simp only [z, sub_smul, one_smul]; abel
  rw [hv_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.subset_span htz)
    (Submodule.smul_mem _ _ (Submodule.subset_span hee)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hff))

/-- **Hermitian form uniqueness**: for `dim V ≥ 4` and nondegenerate `σ`-Hermitian `B`, any
(possibly degenerate) `σ`-Hermitian sesquilinear form `B'` vanishing on all isotropic vectors of `B`
is a `Fix(σ)`-scalar multiple of `B`. -/
theorem hermForm_unique_of_vanish_isotropic {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) (h4 : 4 ≤ Module.finrank K V)
    (B' : V → V → K) (hB'add : ∀ x y z, B' x (y + z) = B' x y + B' x z)
    (hB'smul : ∀ c x y, B' x (c • y) = c * B' x y)
    (hB'sym : ∀ x y, B' x y = σ (B' y x))
    (hvan : ∀ v : V, B v v = 0 → B' v v = 0) :
    ∃ c : K, σ c = c ∧ ∀ u v : V, B' u v = c * B u v := by
  have hσσ : ∀ x : K, σ (σ x) = x := invol_apply hσ
  obtain ⟨α₀, hα₀⟩ : ∃ α₀ : K, σ α₀ ≠ α₀ := by
    by_contra h; push Not at h; exact hne (RingEquiv.ext h)
  have hα_diff : α₀ - σ α₀ ≠ 0 := sub_ne_zero.2 hα₀.symm
  have hB'addL : ∀ x y z, B' (x + y) z = B' x z + B' y z := fun x y z => by
    rw [hB'sym, hB'add, map_add, ← hB'sym, ← hB'sym]
  have hB'smulL : ∀ c x y, B' (c • x) y = σ c * B' x y := fun c x y => by
    rw [hB'sym, hB'smul, map_mul, ← hB'sym]
  obtain ⟨e, f, -, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ hne hB (by omega)
  have hfe : B f e = 1 := by rw [hB.2.2.1, hef, map_one]
  have hcef : σ (B' e f) = B' e f := by
    obtain ⟨lam, hlam_ne, hlam_tr⟩ : ∃ lam : K, lam ≠ 0 ∧ lam + σ lam = 0 := by
      by_cases h2 : (2 : K) = 0
      · refine ⟨1, one_ne_zero, ?_⟩
        rw [map_one, one_add_one_eq_two, h2]
      · refine ⟨α₀ - σ α₀, hα_diff, ?_⟩
        rw [map_sub, hσσ]; ring
    have hBef : B (e + lam • f) (e + lam • f) = 0 := by
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hee, hff, hef, hfe,
        mul_zero, mul_one, add_zero, zero_add, hlam_tr]
    have hB'ef := hvan _ hBef
    simp only [hB'addL, hB'add, hB'smulL, hB'smul, hvan e hee, hvan f hff, mul_zero, add_zero, zero_add] at hB'ef
    rw [hB'sym f e] at hB'ef
    have hσlam : σ lam = -lam := eq_neg_of_add_eq_zero_right hlam_tr
    rw [hσlam] at hB'ef
    have hfac : lam * (B' e f - σ (B' e f)) = 0 := by linear_combination hB'ef
    exact (sub_eq_zero.1 ((mul_eq_zero.1 hfac).resolve_left hlam_ne)).symm
  let c : K := B' e f
  let R : V → V → K := fun u v => B' u v - c * B u v
  have hRadd : ∀ x y z, R x (y + z) = R x y + R x z := fun x y z => by
    simp only [R, hB'add, hB.1]; ring
  have hRsmul : ∀ a x y, R x (a • y) = a * R x y := fun a x y => by
    simp only [R, hB'smul, hB.2.1]; ring
  have hRsym : ∀ x y, R x y = σ (R y x) := fun x y => by
    dsimp only [R, c]
    rw [map_sub, map_mul, hcef, ← hB'sym, ← hB.2.2.1]
  have hRaddL : ∀ x y z, R (x + y) z = R x z + R y z := fun x y z => by
    rw [hRsym, hRadd, map_add, ← hRsym, ← hRsym]
  have hRsmulL : ∀ a x y, R (a • x) y = σ a * R x y := fun a x y => by
    rw [hRsym, hRsmul, map_mul, ← hRsym]
  have hRvan : ∀ v, B v v = 0 → R v v = 0 := fun v hv => by
    simp only [R, hvan v hv, hv, mul_zero, sub_self]
  have hRee : R e e = 0 := hRvan e hee
  have hRff : R f f = 0 := hRvan f hff
  have hRef : R e f = 0 := by simp [R, c, hef]
  have hRfe : R f e = 0 := by rw [hRsym, hRef, map_zero]
  have hkill : ∀ u w : V, R u u = 0 → R w w = 0 → (∀ a : K, R (u + a • w) (u + a • w) = 0) →
      R u w = 0 := fun u w huu hww hall => by
    have heq : ∀ a : K, a * R u w + σ a * σ (R u w) = 0 := fun a => by
      have h := hall a
      simp only [hRaddL, hRadd, hRsmulL, hRsmul, huu, hww, mul_zero, add_zero, zero_add] at h
      rw [hRsym w u] at h; exact h
    have h1 := heq 1; simp only [one_mul, map_one] at h1
    have h2 := heq α₀
    have hfac : (α₀ - σ α₀) * R u w = 0 := by linear_combination h2 - σ α₀ * h1
    exact (mul_eq_zero.1 hfac).resolve_left hα_diff
  let W : Submodule K V :=
    { carrier := {v | B e v = 0 ∧ B f v = 0}
      add_mem' := fun {x y} hx hy => ⟨by rw [hB.1, hx.1, hy.1, add_zero], by rw [hB.1, hx.2, hy.2, add_zero]⟩
      zero_mem' := ⟨hermitian_zero_right hB e, hermitian_zero_right hB f⟩
      smul_mem' := fun a x hx => ⟨by rw [hB.2.1, hx.1, mul_zero], by rw [hB.2.1, hx.2, mul_zero]⟩ }
  have hWdim : 2 ≤ Module.finrank K W := by
    let φ : V →ₗ[K] (K × K) :=
      { toFun := fun v => (B e v, B f v)
        map_add' := fun x y => by simp [hB.1]
        map_smul' := fun a x => by simp [hB.2.1] }
    have hker : LinearMap.ker φ = W := by ext v; simp [φ, W, LinearMap.mem_ker]
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hker] at hrn
    have hrg : Module.finrank K (LinearMap.range φ) ≤ 2 := by
      have := Submodule.finrank_le (LinearMap.range φ)
      simpa [Module.finrank_prod, Module.finrank_self] using this
    omega
  have hBW : IsHermitianForm σ (fun u v : W => B u.1 v.1) :=
    ⟨fun x y z => hB.1 x.1 y.1 z.1, fun a x y => hB.2.1 a x.1 y.1, fun x y => hB.2.2.1 x.1 y.1,
      fun u hu => Subtype.ext (hB.2.2.2 u.1 fun x => by
        let w : W := ⟨x - B f x • e - B e x • f,
          ⟨by simp [hermitian_sub_right hB, hB.2.1, hee, hef],
           by simp [hermitian_sub_right hB, hB.2.1, hff, hfe]⟩⟩
        have hx : x = w.1 + B f x • e + B e x • f := by simp only [w]; abel
        have hue : B u.1 e = 0 := by rw [hB.2.2.1, u.2.1, map_zero]
        have huf : B u.1 f = 0 := by rw [hB.2.2.1, u.2.2, map_zero]
        rw [hx, hB.1, hB.1, hB.2.1, hB.2.1, hue, huf, mul_zero, mul_zero, add_zero, add_zero]
        exact hu w)⟩
  have hspanW := herm_span_isotropic_eq_top hσ hne hBW hWdim
  have hReW : ∀ w : W, R e w.1 = 0 := fun w => by
    have hmem : w ∈ Submodule.span K {u : W | B u.1 u.1 = 0} := hspanW ▸ Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem u hu =>
      have hu0 : B u.1 u.1 = 0 := hu
      refine hkill e u.1 hRee (hRvan _ hu0) fun a => hRvan _ ?_
      have hue : B u.1 e = 0 := by rw [hB.2.2.1, u.2.1, map_zero]
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hee, hu0, u.2.1, hue,
        mul_zero, add_zero]
    | zero => simpa using hRsmul 0 e 0
    | add x y _ _ hx hy => rw [Submodule.coe_add, hRadd, hx, hy, add_zero]
    | smul a x _ hx => rw [Submodule.coe_smul, hRsmul, hx, mul_zero]
  have hRfW : ∀ w : W, R f w.1 = 0 := fun w => by
    have hmem : w ∈ Submodule.span K {u : W | B u.1 u.1 = 0} := hspanW ▸ Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem u hu =>
      have hu0 : B u.1 u.1 = 0 := hu
      refine hkill f u.1 hRff (hRvan _ hu0) fun a => hRvan _ ?_
      have huf : B u.1 f = 0 := by rw [hB.2.2.1, u.2.2, map_zero]
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1, hff, hu0, u.2.2, huf,
        mul_zero, add_zero]
    | zero => simpa using hRsmul 0 f 0
    | add x y _ _ hx hy => rw [Submodule.coe_add, hRadd, hx, hy, add_zero]
    | smul a x _ hx => rw [Submodule.coe_smul, hRsmul, hx, mul_zero]
  have hRWe : ∀ w : W, R w.1 e = 0 := fun w => by rw [hRsym, hReW w, map_zero]
  have hRWf : ∀ w : W, R w.1 f = 0 := fun w => by rw [hRsym, hRfW w, map_zero]
  have hRWW_diag : ∀ w : W, R w.1 w.1 = 0 := fun w => by
    obtain ⟨t, ht⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 (-B w.1 w.1)
      (by rw [map_neg, hermitian_self_fixed hB w.1])
    have hwe : B w.1 e = 0 := by rw [hB.2.2.1, w.2.1, map_zero]
    have hwf : B w.1 f = 0 := by rw [hB.2.2.1, w.2.2, map_zero]
    have hBv : B (e + t • f + w.1) (e + t • f + w.1) = 0 := by
      simp only [hermitian_add_left hB, hB.1, hermitian_smul_left hB, hB.2.1,
        hee, hff, hef, hfe, w.2.1, w.2.2, hwe, hwf, mul_zero, mul_one, add_zero, zero_add]
      linear_combination ht
    have hRv := hRvan _ hBv
    simp only [hRaddL, hRadd, hRsmulL, hRsmul, hRee, hRff, hRef, hRfe, hReW w, hRfW w, hRWe w, hRWf w,
      mul_zero, add_zero, zero_add] at hRv
    exact hRv
  have hRWW : ∀ u w : W, R u.1 w.1 = 0 := fun u w =>
    hkill u.1 w.1 (hRWW_diag u) (hRWW_diag w) fun a => hRWW_diag (u + a • w)
  refine ⟨c, hcef, fun u v => ?_⟩
  let wu : W := ⟨u - B f u • e - B e u • f,
    ⟨by simp [hermitian_sub_right hB, hB.2.1, hee, hef], by simp [hermitian_sub_right hB, hB.2.1, hff, hfe]⟩⟩
  let wv : W := ⟨v - B f v • e - B e v • f,
    ⟨by simp [hermitian_sub_right hB, hB.2.1, hee, hef], by simp [hermitian_sub_right hB, hB.2.1, hff, hfe]⟩⟩
  have hu : u = B f u • e + B e u • f + wu.1 := by simp only [wu]; abel
  have hv : v = B f v • e + B e v • f + wv.1 := by simp only [wv]; abel
  have hRuv : R u v = 0 := by
    rw [hu, hv]
    simp only [hRaddL, hRadd, hRsmulL, hRsmul, hRee, hRff, hRef, hRfe, hReW, hRfW, hRWe, hRWf, hRWW,
      mul_zero, add_zero]
  exact sub_eq_zero.1 hRuv

/-! ### 3. `checkFrobAut` soundness and Frobenius realization -/

theorem checkFrobAut_sound {q p fDeg : ℕ} [Fact p.Prime] (ops : FFOps q)
    (hOps : checkFieldOps q ops = true) (frob : Fin q → Fin q) (hF : checkFrobAut q ops frob = true)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p fDeg) :
    ∃ σ : GaloisField p fDeg ≃+* GaloisField p fDeg,
      σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ ∀ x, σ (e ⟨x⟩) = e ⟨frob x⟩ := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  unfold checkFrobAut at hF
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne] at hF
  obtain ⟨α, _, hα⟩ := hF.1.2; have hrest := hF.2
  let σ₀ : FFCarrier q ops ≃+* FFCarrier q ops :=
    { toFun := fun x => ⟨frob x.val⟩, invFun := fun x => ⟨frob x.val⟩,
      left_inv := fun x => FFCarrier.ext (hrest x.val (List.mem_finRange _)).1,
      right_inv := fun x => FFCarrier.ext (hrest x.val (List.mem_finRange _)).1,
      map_mul' := fun x y => FFCarrier.ext ((hrest x.val (List.mem_finRange _)).2 y.val (List.mem_finRange _)).2,
      map_add' := fun x y => FFCarrier.ext ((hrest x.val (List.mem_finRange _)).2 y.val (List.mem_finRange _)).1 }
  let σ : GaloisField p fDeg ≃+* GaloisField p fDeg := e.symm.trans (σ₀.trans e)
  refine ⟨σ, RingEquiv.ext fun x => by simp [σ, σ₀], fun h => hα ?_, fun x => by simp [σ, σ₀]⟩
  exact congrArg FFCarrier.val (e.symm.congr_arg (congrArg (fun f : GaloisField p fDeg ≃+* _ => f (e ⟨α⟩)) h)) |>
    fun hz => by simpa [σ, σ₀] using hz

/-- On `GaloisField p (2 * f0)`, raising to `p ^ f0` via `ops.pow` passes `checkFrobAut` and
coincides with the unique order-`2` automorphism `σ`. -/
theorem checkFrobAut_pow_q0 {q p f0 : ℕ} [Fact p.Prime] (hf0 : 1 ≤ f0)
    (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p (2 * f0)) :
    checkFrobAut q ops (fun x => ops.pow x (p ^ f0)) = true ∧
    ∀ σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0),
      σ.symm = σ → σ ≠ RingEquiv.refl _ →
      ∀ x : Fin q, σ (e ⟨x⟩) = e ⟨ops.pow x (p ^ f0)⟩ := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p (2 * f0)
  let _ : Fintype K := Fintype.ofFinite K
  have hq0_pos : 0 < p ^ f0 := Nat.pow_pos (Fact.out : p.Prime).pos
  have hcardK : Fintype.card K = p ^ (2 * f0) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * f0) (by omega)]
  have hpow : ∀ x : Fin q, e ⟨ops.pow x (p ^ f0)⟩ = (e ⟨x⟩) ^ (p ^ f0) := fun x => by
    rw [FFOps.pow_eq ops hOps (p ^ f0) x, map_pow]
  have hadd_p : ∀ (m : ℕ) (x y : K), (x + y) ^ (p ^ m) = x ^ (p ^ m) + y ^ (p ^ m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih => intro x y; rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul, ← pow_succ]
  have hinv : ∀ x : K, (x ^ (p ^ f0)) ^ (p ^ f0) = x := fun x => by
    rw [← pow_mul, ← pow_add, show f0 + f0 = 2 * f0 by omega, ← hcardK, FiniteField.pow_card]
  have hex_ne : ∃ α : K, α ^ (p ^ f0) ≠ α := by
    by_contra hall; push Not at hall
    let P : Polynomial K := Polynomial.X ^ (p ^ f0) - Polynomial.X
    have hlt1 : 1 < p ^ f0 := Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt
    have hPne : P ≠ 0 := fun h0 => by
      have hc := congrArg (fun g : Polynomial K => g.coeff 1) h0
      simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
      rw [ite_eq_right (by omega : 1 ≠ p ^ f0)] at hc; simp at hc
    have hle : Fintype.card K ≤ P.natDegree := by
      have hsub : (Finset.univ : Finset K) ⊆ P.roots.toFinset := fun a _ => by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]
        simp [P, hall a]
      calc Fintype.card K = (Finset.univ : Finset K).card := rfl
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    have hdeg : P.natDegree ≤ p ^ f0 :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (by omega)))
    have hlt_pow : p ^ f0 < p ^ (2 * f0) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega)
    omega
  constructor
  · unfold checkFrobAut
    simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne]
    obtain ⟨α, hα⟩ := hex_ne
    have h0eq : ops.pow ops.zero (p ^ f0) = ops.zero := by
      change (⟨ops.pow ops.zero (p ^ f0)⟩ : FFCarrier q ops).val = (⟨ops.zero⟩ : FFCarrier q ops).val
      apply congrArg FFCarrier.val; apply e.injective
      rw [hpow, show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl, map_zero, zero_pow hq0_pos.ne']
    have h1eq : ops.pow ops.one (p ^ f0) = ops.one := by
      change (⟨ops.pow ops.one (p ^ f0)⟩ : FFCarrier q ops).val = (⟨ops.one⟩ : FFCarrier q ops).val
      apply congrArg FFCarrier.val; apply e.injective
      rw [hpow, show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl, map_one, one_pow]
    refine ⟨⟨⟨h0eq, h1eq⟩,
      ⟨(e.symm α).val, List.mem_finRange _, fun h => hα (by
        have := congrArg (fun z => e ⟨z⟩) h; rw [hpow, e.apply_symm_apply] at this; exact this)⟩⟩,
      fun x _ => ⟨congrArg FFCarrier.val (e.injective (by rw [hpow, hpow, hinv])), fun y _ => ⟨?_, ?_⟩⟩⟩
    · exact congrArg FFCarrier.val (e.injective (by
        rw [hpow, show (⟨ops.add x y⟩ : FFCarrier q ops) = ⟨x⟩ + ⟨y⟩ from rfl, map_add, hadd_p,
          show (⟨ops.add (ops.pow x (p ^ f0)) (ops.pow y (p ^ f0))⟩ : FFCarrier q ops) =
            ⟨ops.pow x (p ^ f0)⟩ + ⟨ops.pow y (p ^ f0)⟩ from rfl, map_add, hpow, hpow]))
    · exact congrArg FFCarrier.val (e.injective (by
        rw [hpow, show (⟨ops.mul x y⟩ : FFCarrier q ops) = ⟨x⟩ * ⟨y⟩ from rfl, map_mul, mul_pow,
          show (⟨ops.mul (ops.pow x (p ^ f0)) (ops.pow y (p ^ f0))⟩ : FFCarrier q ops) =
            ⟨ops.pow x (p ^ f0)⟩ * ⟨ops.pow y (p ^ f0)⟩ from rfl, map_mul, hpow, hpow]))
  · intro σ hσσ hσne x
    rw [hpow]
    let _ : Algebra (ZMod p) K := ZMod.algebra K p
    let σA : K ≃ₐ[ZMod p] K := ringAutEquivAlgEquiv K p σ
    have hcardAut : Nat.card (K ≃ₐ[ZMod p] K) = 2 * f0 := by
      rw [← Nat.card_congr (ringAutEquivAlgEquiv K p), card_ringAut_galoisField p (by omega)]
    let gFrob : K ≃ₐ[ZMod p] K :=
      { toFun := fun z => z ^ p,
        invFun := fun z => z ^ (p ^ (2 * f0 - 1)),
        left_inv := fun z => by
          dsimp only; rw [← pow_mul, ← pow_succ', show 2 * f0 - 1 + 1 = 2 * f0 by omega, ← hcardK, FiniteField.pow_card],
        right_inv := fun z => by
          dsimp only; rw [← pow_mul, ← pow_succ, show 2 * f0 - 1 + 1 = 2 * f0 by omega, ← hcardK, FiniteField.pow_card],
        map_mul' := fun a b => mul_pow a b p, map_add' := fun a b => add_pow_char a b p,
        commutes' := fun r => by rw [← map_pow, ZMod.pow_card] }
    have hgpow : ∀ k : ℕ, ∀ z : K, (gFrob ^ k) z = z ^ (p ^ k) := fun k => by
      induction k with
      | zero => intro z; simp
      | succ k ih => intro z; rw [pow_succ', AlgEquiv.mul_apply, ih, show gFrob (z ^ p ^ k) = (z ^ p ^ k) ^ p from rfl, ← pow_mul, ← pow_succ]
    have hg_ord : orderOf gFrob = 2 * f0 := by
      have hpow0 : gFrob ^ (2 * f0) = 1 := AlgEquiv.ext fun z => by rw [hgpow, ← hcardK, FiniteField.pow_card]; rfl
      have hdvd := orderOf_dvd_of_pow_eq_one hpow0
      have hge : 2 * f0 ≤ orderOf gFrob := by
        by_contra hlt; push Not at hlt
        set m := orderOf gFrob
        have hmpos : 0 < m := orderOf_pos_iff.2 (isOfFinOrder_of_finite gFrob)
        have hfix : ∀ z : K, z ^ (p ^ m) = z := fun z => by
          have := congrArg (fun f : K ≃ₐ[ZMod p] K => f z) (pow_orderOf_eq_one gFrob)
          rwa [hgpow] at this
        let P : Polynomial K := Polynomial.X ^ (p ^ m) - Polynomial.X
        have hPne : P ≠ 0 := fun h0 => by
          have hc := congrArg (fun g : Polynomial K => g.coeff 1) h0
          simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_one, Polynomial.coeff_zero] at hc
          have h1lt : 1 < p ^ m := Nat.one_lt_pow hmpos.ne' (Fact.out : p.Prime).one_lt
          rw [ite_eq_right (by omega : 1 ≠ p ^ m)] at hc; simp at hc
        have hle : Fintype.card K ≤ P.natDegree :=
          (Finset.card_le_card (fun a _ => by rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne, Polynomial.IsRoot.def]; simp [P, hfix a])).trans
            ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
        have hdeg : P.natDegree ≤ p ^ m :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le _)
            (Polynomial.natDegree_X_le.trans (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)))
        have hlt_pow : p ^ m < p ^ (2 * f0) := Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt hlt
        omega
      exact le_antisymm (Nat.le_of_dvd (by omega) hdvd) hge
    have hsurj_g : ∀ τ : K ≃ₐ[ZMod p] K, ∃ k < 2 * f0, τ = gFrob ^ k := by
      let φ : Fin (2 * f0) → (K ≃ₐ[ZMod p] K) := fun k => gFrob ^ k.1
      have hinj : Function.Injective φ := fun a b hab => by
        by_contra hne
        wlog hlt : a.1 < b.1 generalizing a b
        · exact this b a hab.symm (Ne.symm hne) (lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Fin.val_ne_of_ne (Ne.symm hne)))
        have hpow1 : gFrob ^ (b.1 - a.1) = 1 := by
          have : gFrob ^ a.1 * gFrob ^ (b.1 - a.1) = gFrob ^ a.1 * 1 := by
            rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one]; exact hab.symm
          exact mul_left_cancel this
        have hdvd := orderOf_dvd_of_pow_eq_one hpow1
        rw [hg_ord] at hdvd
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      have _ : Fintype (K ≃ₐ[ZMod p] K) := Fintype.ofFinite _
      have hcard_eq : Fintype.card (Fin (2 * f0)) = Fintype.card (K ≃ₐ[ZMod p] K) := by
        rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcardAut]
      have hsurj : Function.Surjective φ :=
        (Fintype.bijective_iff_injective_and_card φ).2 ⟨hinj, hcard_eq⟩ |>.2
      intro τ; obtain ⟨k, rfl⟩ := hsurj τ; exact ⟨k.1, k.2, rfl⟩
    obtain ⟨k, hklt, hkEq⟩ := hsurj_g σA
    have hσA2 : σA ^ 2 = 1 := AlgEquiv.ext fun z => by
      change σ (σ z) = z; exact invol_apply hσσ z
    have hσAne : σA ≠ 1 := fun h => hσne (RingEquiv.ext fun z => congrArg (fun f : K ≃ₐ[ZMod p] K => f z) h)
    have hgk1 : gFrob ^ (2 * k) = 1 := by
      have hsq : gFrob ^ (2 * k) = (gFrob ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
      rw [hsq, ← hkEq, hσA2]
    have h2k_dvd : 2 * f0 ∣ 2 * k := by
      have hdvd := orderOf_dvd_of_pow_eq_one hgk1
      rwa [hg_ord] at hdvd
    have hk_ne0 : k ≠ 0 := fun h0 => hσAne (by rw [hkEq, h0, pow_zero])
    have hk_eq : k = f0 := by
      obtain ⟨m, hm⟩ := h2k_dvd
      have hm0 : m ≠ 0 := fun h0 => hk_ne0 (by rw [h0, mul_zero] at hm; omega)
      have hm2 : m < 2 := by nlinarith
      have hm1 : m = 1 := by omega
      subst hm1; omega
    have := congrArg (fun f : K ≃ₐ[ZMod p] K => f (e ⟨x⟩)) hkEq
    rw [hk_eq, hgpow] at this; exact this

/-! ### 4. `solveUnitaryForm?` soundness and completeness -/

private theorem strictPairs_mem (a0 : ℕ) (i j : Fin a0) : (i, j) ∈ strictPairs a0 ↔ i.1 < j.1 := by
  simp [strictPairs]

private theorem strictPairs_nodup (a0 : ℕ) : (strictPairs a0).Nodup := by
  unfold strictPairs
  refine List.nodup_flatMap.2 ⟨fun i _ =>
    (List.Nodup.filter _ (List.nodup_finRange a0)).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
  refine (List.nodup_finRange a0).imp fun {i₁ i₂} hi x hx hy => ?_
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx hy
  obtain ⟨_, _, rfl⟩ := hx; obtain ⟨_, _, hEq⟩ := hy; exact hi (Prod.mk.inj hEq).1.symm

private theorem hermForm_expand {K : Type*} [Field K] {σ : K ≃+* K} (_hσ : σ.symm = σ)
    {a0 : ℕ} {B : (Fin a0 → K) → (Fin a0 → K) → K}
    (hBadd : ∀ x y z, B x (y + z) = B x y + B x z)
    (hBsmul : ∀ c x y, B x (c • y) = c * B x y)
    (hBsym : ∀ x y, B x y = σ (B y x)) (u v : Fin a0 → K) :
    B u v = ∑ i : Fin a0, ∑ j : Fin a0, σ (u i) * B (Pi.single i 1) (Pi.single j 1) * v j := by
  have hu : u = ∑ i : Fin a0, u i • (Pi.single i 1 : Fin a0 → K) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hv : v = ∑ j : Fin a0, v j • (Pi.single j 1 : Fin a0 → K) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  have hBlAdd : ∀ x₁ x₂ y, B (x₁ + x₂) y = B x₁ y + B x₂ y := fun x₁ x₂ y => by
    rw [hBsym (x₁ + x₂) y, hBadd, map_add, ← hBsym, ← hBsym]
  have hBlSmul : ∀ c x y, B (c • x) y = σ c * B x y := fun c x y => by
    rw [hBsym (c • x) y, hBsmul, map_mul, ← hBsym]
  have hBlSum : ∀ (s : Finset (Fin a0)) (f : Fin a0 → Fin a0 → K) (y : Fin a0 → K),
      B (∑ i ∈ s, f i) y = ∑ i ∈ s, B (f i) y := by
    intro s f y; classical
    induction s using Finset.induction_on with
    | empty => simpa using hBlSmul 0 0 y
    | insert a s ha ih => rw [Finset.sum_insert ha, hBlAdd, ih, Finset.sum_insert ha]
  have hBrSum : ∀ (x : Fin a0 → K) (s : Finset (Fin a0)) (f : Fin a0 → Fin a0 → K),
      B x (∑ j ∈ s, f j) = ∑ j ∈ s, B x (f j) := by
    intro x s f; classical
    induction s using Finset.induction_on with
    | empty => simpa using hBsmul 0 x 0
    | insert a s ha ih => rw [Finset.sum_insert ha, hBadd, ih, Finset.sum_insert ha]
  calc B u v = B (∑ i : Fin a0, u i • (Pi.single i 1 : Fin a0 → K)) v := by rw [← hu]
    _ = ∑ i : Fin a0, σ (u i) * B (Pi.single i 1) v := by rw [hBlSum]; simp_rw [hBlSmul]
    _ = ∑ i : Fin a0, σ (u i) * ∑ j : Fin a0, v j * B (Pi.single i 1) (Pi.single j 1) :=
      Finset.sum_congr rfl fun i _ => by
        congr 1; conv_lhs => rw [hv]
        rw [hBrSum]; simp_rw [hBsmul]
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

private theorem sum_fin_add_two_mul {K : Type*} [AddCommMonoid K] (a0 m : ℕ) (f : Fin (a0 + 2 * m) → K) :
    (∑ k : Fin (a0 + 2 * m), f k) =
      (∑ i : Fin a0, f ⟨i.1, by omega⟩) +
      ∑ idx : Fin m, (f ⟨a0 + 2 * idx.1, by omega⟩ + f ⟨a0 + 2 * idx.1 + 1, by omega⟩) := by
  have hpair : ∀ (g : ℕ → K) (r : ℕ), (∑ j ∈ Finset.range (2 * r), g j) =
      ∑ idx : Fin r, (g (2 * idx.1) + g (2 * idx.1 + 1)) := by
    intro g r; induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Fin.sum_univ_castSucc, add_assoc]
      simp [Fin.val_last]
  rw [Finset.sum_fin_eq_sum_range, Finset.sum_range_add, hpair _ m]
  congr 1
  · calc (∑ x ∈ Finset.range a0, if hx : x < a0 + 2 * m then f ⟨x, hx⟩ else 0)
        = ∑ x ∈ Finset.range a0, if hx : x < a0 then f ⟨x, by omega⟩ else 0 :=
          Finset.sum_congr rfl fun x hx => by
            have hxa := Finset.mem_range.1 hx; rw [dite_eq_left (by omega), dite_eq_left hxa]
      _ = ∑ i : Fin a0, f ⟨i.1, by omega⟩ := (Finset.sum_fin_eq_sum_range fun i : Fin a0 => f ⟨i.1, by omega⟩).symm
  · refine Finset.sum_congr rfl fun idx _ => ?_
    simp only [add_assoc]
    rw [dite_eq_left (by omega : a0 + 2 * idx.1 < a0 + 2 * m), dite_eq_left (by omega : a0 + (2 * idx.1 + 1) < a0 + 2 * m)]

private theorem flatMap_pair_length {α β : Type*} (f1 f2 : α → β) :
    ∀ (l : List α), (l.flatMap (fun p => [f1 p, f2 p])).length = 2 * l.length
  | [] => rfl
  | _ :: t => by simp [flatMap_pair_length f1 f2 t]; omega

private theorem flatMap_pair_getElem {α β : Type*} (f1 f2 : α → β) :
    ∀ (l : List α) (i : ℕ) (hi : i < l.length),
      (l.flatMap (fun p => [f1 p, f2 p]))[2 * i]'(by rw [flatMap_pair_length]; omega) = f1 l[i] ∧
      (l.flatMap (fun p => [f1 p, f2 p]))[2 * i + 1]'(by rw [flatMap_pair_length]; omega) = f2 l[i]
  | [], _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _ => by simp
  | _ :: t, i + 1, hi => by simpa [Nat.mul_succ, add_assoc] using flatMap_pair_getElem f1 f2 t i (Nat.lt_of_succ_lt_succ hi)

private theorem hermRow_getD_diag {q a0 : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (α : Fin q)
    (sp : List (Fin a0 × Fin a0)) (v : Fin a0 → Fin q) (i : Fin a0) :
    (hermRow ops frob α a0 sp v).getD i.1 ops.zero = ops.mul (frob (v i)) (v i) := by
  rw [hermRow, show ∀ (l : List (Fin q)) (k : ℕ) (hk : k < l.length), l.toArray.getD k ops.zero = l[k] from
    fun l k hk => by simp [Array.getD, hk], List.getElem_append_left (by simp)]
  · simp
  · simp; omega

private theorem hermRow_getD_off {q a0 : ℕ} (ops : FFOps q) (frob : Fin q → Fin q) (α : Fin q)
    (sp : List (Fin a0 × Fin a0)) (v : Fin a0 → Fin q) (idx : Fin sp.length) :
    (hermRow ops frob α a0 sp v).getD (a0 + 2 * idx.1) ops.zero =
      ops.add (ops.mul (frob (v sp[idx.1].1)) (v sp[idx.1].2))
        (frob (ops.mul (frob (v sp[idx.1].1)) (v sp[idx.1].2))) ∧
    (hermRow ops frob α a0 sp v).getD (a0 + 2 * idx.1 + 1) ops.zero =
      ops.add (ops.mul α (ops.mul (frob (v sp[idx.1].1)) (v sp[idx.1].2)))
        (frob (ops.mul α (ops.mul (frob (v sp[idx.1].1)) (v sp[idx.1].2)))) := by
  let f1 : Fin a0 × Fin a0 → Fin q := fun p => let t := ops.mul (frob (v p.1)) (v p.2); ops.add t (frob t)
  let f2 : Fin a0 × Fin a0 → Fin q := fun p => let t := ops.mul (frob (v p.1)) (v p.2); let u := ops.mul α t; ops.add u (frob u)
  have hlen := flatMap_pair_length f1 f2 sp
  obtain ⟨h0, h1⟩ := flatMap_pair_getElem f1 f2 sp idx.1 idx.2
  have hget : ∀ (l : List (Fin q)) (k : ℕ) (hk : k < l.length), l.toArray.getD k ops.zero = l[k] :=
    fun l k hk => by simp [Array.getD, hk]
  constructor
  · rw [hermRow]; dsimp only
    rw [hget _ _ (by simp only [List.length_append, List.length_map, List.length_finRange]; rw [show _ = 2 * sp.length from hlen]; omega),
      List.getElem_append_right (by simp)]
    simpa [f1, List.length_map, List.length_finRange] using h0
  · rw [hermRow]; dsimp only
    rw [hget _ _ (by simp only [List.length_append, List.length_map, List.length_finRange]; rw [show _ = 2 * sp.length from hlen]; omega),
      List.getElem_append_right (by simp; omega)]
    have heq : a0 + 2 * idx.1 + 1 - a0 = 2 * idx.1 + 1 := by omega
    simpa [f2, List.length_map, List.length_finRange, heq] using h1

private theorem hermRow_dot_eq_herm {K : Type*} [Field K] {q a0 : ℕ}
    (ops : FFOps q) (hOps : checkFieldOps q ops = true) (frob : Fin q → Fin q) (α : Fin q)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* K)
    (σ : K ≃+* K) (hσσ : σ.symm = σ) (hσρ : ∀ x, σ (e ⟨x⟩) = e ⟨frob x⟩)
    (B' : (Fin a0 → K) → (Fin a0 → K) → K)
    (hB'add : ∀ x y z, B' x (y + z) = B' x y + B' x z)
    (hB'smul : ∀ c x y, B' x (c • y) = c * B' x y)
    (hB'sym : ∀ x y, B' x y = σ (B' y x))
    (aFun bFun : Fin a0 → Fin a0 → K)
    (hab_eq : ∀ i j, aFun i j + bFun i j * e ⟨α⟩ = B' (Pi.single i 1) (Pi.single j 1))
    (ha_fix : ∀ i j, σ (aFun i j) = aFun i j) (hb_fix : ∀ i j, σ (bFun i j) = bFun i j)
    (v_c : Fin a0 → Fin q)
    (wFun : Fin (a0 + 2 * (strictPairs a0).length) → FFCarrier q ops)
    (hw_diag : ∀ i : Fin a0, e (wFun ⟨i.1, by omega⟩) = B' (Pi.single i 1) (Pi.single i 1))
    (hw_off1 : ∀ idx : Fin (strictPairs a0).length,
      e (wFun ⟨a0 + 2 * idx.1, by omega⟩) = aFun (strictPairs a0)[idx.1].1 (strictPairs a0)[idx.1].2)
    (hw_off2 : ∀ idx : Fin (strictPairs a0).length,
      e (wFun ⟨a0 + 2 * idx.1 + 1, by omega⟩) = bFun (strictPairs a0)[idx.1].1 (strictPairs a0)[idx.1].2) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    e (∑ k : Fin (a0 + 2 * (strictPairs a0).length),
        (⟨(hermRow ops frob α a0 (strictPairs a0) v_c).getD k.1 ops.zero⟩ : FFCarrier q ops) * wFun k) =
      B' (fun j => e ⟨v_c j⟩) (fun j => e ⟨v_c j⟩) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hsp_nd := strictPairs_nodup a0
  have hσσ' : ∀ x : K, σ (σ x) = x := invol_apply hσσ
  have heAdd : ∀ a b, e ⟨ops.add a b⟩ = e ⟨a⟩ + e ⟨b⟩ := fun a b => map_add e ⟨a⟩ ⟨b⟩
  have heMul : ∀ a b, e ⟨ops.mul a b⟩ = e ⟨a⟩ * e ⟨b⟩ := fun a b => map_mul e ⟨a⟩ ⟨b⟩
  let v : Fin a0 → K := fun j => e ⟨v_c j⟩
  dsimp only
  rw [map_sum]; simp_rw [map_mul]; rw [sum_fin_add_two_mul a0 (strictPairs a0).length]
  have hdiag_t : (∑ i : Fin a0, e ⟨(hermRow ops frob α a0 (strictPairs a0) v_c).getD i.1 ops.zero⟩ * e (wFun ⟨i.1, by omega⟩)) =
      ∑ i : Fin a0, σ (v i) * B' (Pi.single i 1) (Pi.single i 1) * v i :=
    Finset.sum_congr rfl fun i _ => by rw [hermRow_getD_diag, hw_diag i, heMul, ← hσρ]; simp [v]; ring
  have hoff_t : (∑ idx : Fin (strictPairs a0).length,
        (e ⟨(hermRow ops frob α a0 (strictPairs a0) v_c).getD (a0 + 2 * idx.1) ops.zero⟩ * e (wFun ⟨a0 + 2 * idx.1, by omega⟩) +
         e ⟨(hermRow ops frob α a0 (strictPairs a0) v_c).getD (a0 + 2 * idx.1 + 1) ops.zero⟩ * e (wFun ⟨a0 + 2 * idx.1 + 1, by omega⟩))) =
      ∑ idx : Fin (strictPairs a0).length,
        (σ (v (strictPairs a0)[idx.1].1) * B' (Pi.single (strictPairs a0)[idx.1].1 1) (Pi.single (strictPairs a0)[idx.1].2 1) * v (strictPairs a0)[idx.1].2 +
         σ (v (strictPairs a0)[idx.1].2) * B' (Pi.single (strictPairs a0)[idx.1].2 1) (Pi.single (strictPairs a0)[idx.1].1 1) * v (strictPairs a0)[idx.1].1) := by
    refine Finset.sum_congr rfl fun idx _ => ?_
    obtain ⟨hg1, hg2⟩ := hermRow_getD_off ops frob α (strictPairs a0) v_c idx
    rw [hg1, hg2, hw_off1 idx, hw_off2 idx]; simp only [heAdd, heMul, ← hσρ]
    set p1 := (strictPairs a0)[idx.1].1; set p2 := (strictPairs a0)[idx.1].2
    have hba : σ (aFun p1 p2 + bFun p1 p2 * e ⟨α⟩) = aFun p1 p2 + bFun p1 p2 * σ (e ⟨α⟩) := by
      rw [map_add, map_mul, ha_fix, hb_fix]
    have hsv : σ (σ (v p1) * v p2) = σ (v p2) * v p1 := by rw [map_mul, hσσ', mul_comm]
    have h1 := hab_eq p1 p2
    have h2 : B' (Pi.single p2 1) (Pi.single p1 1) = σ (B' (Pi.single p1 1) (Pi.single p2 1)) := hB'sym _ _
    change (σ (v p1) * v p2 + σ (σ (v p1) * v p2)) * aFun p1 p2 +
      (e ⟨α⟩ * (σ (v p1) * v p2) + σ (e ⟨α⟩ * (σ (v p1) * v p2))) * bFun p1 p2 = _
    rw [map_mul σ (e ⟨α⟩), h2, ← h1, hba, hsv]; ring
  have hsum_sp : ∀ (g : Fin a0 × Fin a0 → K),
      (∑ idx : Fin (strictPairs a0).length, g (strictPairs a0)[idx.1]) =
        ∑ i : Fin a0, ∑ j : Fin a0, if i.1 < j.1 then g (i, j) else 0 := fun g => by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter,
      show Finset.univ.filter (fun p : Fin a0 × Fin a0 => p.1.1 < p.2.1) = (strictPairs a0).toFinset by
        ext ⟨i, j⟩; simp [strictPairs_mem]]
    exact Finset.sum_bij (fun idx _ => (strictPairs a0)[idx.1])
      (fun idx _ => List.mem_toFinset.2 (List.getElem_mem idx.2))
      (fun a _ b _ h => Fin.ext (hsp_nd.getElem_inj_iff.1 h))
      (fun p hp => by obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.1 hp); exact ⟨⟨k, hk⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)
  dsimp only
  rw [hdiag_t, hoff_t, Finset.sum_add_distrib,
    hsum_sp (fun p => σ (v p.1) * B' (Pi.single p.1 1) (Pi.single p.2 1) * v p.2),
    hsum_sp (fun p => σ (v p.2) * B' (Pi.single p.2 1) (Pi.single p.1 1) * v p.1),
    Finset.sum_comm (f := fun i j => if i.1 < j.1 then σ (v j) * B' (Pi.single j 1) (Pi.single i 1) * v i else 0),
    hermForm_expand hσσ hB'add hB'smul hB'sym v v]
  have hdiag2 : (∑ i : Fin a0, σ (v i) * B' (Pi.single i 1) (Pi.single i 1) * v i) =
      ∑ i : Fin a0, ∑ j : Fin a0, if i = j then σ (v i) * B' (Pi.single i 1) (Pi.single j 1) * v j else 0 :=
    Finset.sum_congr rfl fun i _ => by simp
  rw [hdiag2]; simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · simp only [hij, hlt, Nat.lt_asymm hlt, ↓reduceIte, zero_add, add_zero]
    · simp only [hij, hgt, Nat.lt_asymm hgt, ↓reduceIte, zero_add]

private theorem evalHermMat_eq {K : Type*} [Field K] {q a0 : ℕ} (ops : FFOps q) [Field (FFCarrier q ops)]
    (frob : Fin q → Fin q) (e : FFCarrier q ops →+* K) (σ : K ≃+* K)
    (he0 : e ⟨ops.zero⟩ = 0) (heAdd : ∀ a b, e ⟨ops.add a b⟩ = e ⟨a⟩ + e ⟨b⟩)
    (heMul : ∀ a b, e ⟨ops.mul a b⟩ = e ⟨a⟩ * e ⟨b⟩) (hσρ : ∀ x, σ (e ⟨x⟩) = e ⟨frob x⟩)
    (hMat : Fin a0 → Fin a0 → Fin q) (v : Fin a0 → Fin q) :
    e ⟨evalHermMat ops frob a0 hMat v⟩ =
      ∑ i : Fin a0, ∑ j : Fin a0, σ (e ⟨v i⟩) * e ⟨hMat i j⟩ * e ⟨v j⟩ := by
  have hf1 : ∀ (l : List (Fin a0)) (init : Fin q),
      e ⟨l.foldl (fun acc i => (List.finRange a0).foldl (fun acc2 j =>
        ops.add acc2 (ops.mul (frob (v i)) (ops.mul (hMat i j) (v j)))) acc) init⟩ =
      e ⟨init⟩ + (l.map fun i => ∑ j : Fin a0, σ (e ⟨v i⟩) * e ⟨hMat i j⟩ * e ⟨v j⟩).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons i t ih =>
      intro init
      have hf2 : ∀ (l2 : List (Fin a0)) (init2 : Fin q),
          e ⟨l2.foldl (fun acc2 j => ops.add acc2 (ops.mul (frob (v i)) (ops.mul (hMat i j) (v j)))) init2⟩ =
          e ⟨init2⟩ + (l2.map fun j => σ (e ⟨v i⟩) * e ⟨hMat i j⟩ * e ⟨v j⟩).sum := by
        intro l2; induction l2 with
        | nil => intro init2; simp
        | cons j t2 ih2 => intro init2; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih2, heAdd, heMul, heMul, ← hσρ]; ring
      rw [List.foldl_cons, List.map_cons, List.sum_cons, ih, hf2 (List.finRange a0) init, Fin.sum_univ_def, add_assoc]
  rw [evalHermMat, hf1 (List.finRange a0) ops.zero, he0, zero_add, ← Fin.sum_univ_def]

/-- Soundness of `solveUnitaryForm?`: yields an order-`2` automorphism `σ` and a nondegenerate
`σ`-Hermitian form `B` vanishing on `Z` that is unique up to `Fix(σ)`-scalar multiple. -/
theorem solveUnitaryForm?_sound {n q p fDeg a0 : ℕ} [Fact p.Prime] (_hf : 1 ≤ fDeg)
    (_hq : q = p ^ fDeg) (ha0 : 1 ≤ a0) (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (frob : Fin q → Fin q) (hF : checkFrobAut q ops frob = true)
    (coord : Fin n → Fin a0 → Fin q) (Z : List (Fin n)) (hMat : Fin a0 → Fin a0 → Fin q)
    (hS : solveUnitaryForm? ops frob a0 coord Z = some hMat)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p fDeg) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    let ρ : Fin q → GaloisField p fDeg := fun x => e ⟨x⟩
    ∃ σ : GaloisField p fDeg ≃+* GaloisField p fDeg,
      σ.symm = σ ∧ σ ≠ RingEquiv.refl _ ∧ (∀ x, σ (ρ x) = ρ (frob x)) ∧
      let B := hermFormOfMat σ ρ hMat
      IsHermitianForm σ B ∧ (∀ z ∈ Z, B (fun j => ρ (coord z j)) (fun j => ρ (coord z j)) = 0) ∧
      (∀ B' : (Fin a0 → GaloisField p fDeg) → (Fin a0 → GaloisField p fDeg) → GaloisField p fDeg,
        IsHermitianForm σ B' → (∀ z ∈ Z, B' (fun j => ρ (coord z j)) (fun j => ρ (coord z j)) = 0) →
        ∃ c : GaloisField p fDeg, σ c = c ∧ ∀ u v, B' u v = c * B u v) := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let ρ : Fin q → GaloisField p fDeg := fun x => e ⟨x⟩
  obtain ⟨σ, hσσ, hσne, hσρ⟩ := checkFrobAut_sound ops hOps frob hF e
  have hσσ' : ∀ x : GaloisField p fDeg, σ (σ x) = x := invol_apply hσσ
  unfold solveUnitaryForm? at hS
  cases hfind : (List.finRange q).find? fun α => frob α != α with
  | none => rw [hfind] at hS; simp at hS
  | some α =>
    rw [hfind] at hS
    have hα_ne : frob α ≠ α := by simpa using List.find?_some hfind
    let sp := strictPairs a0
    have hM_def : a0 + 2 * sp.length ≠ 0 := by omega
    dsimp only at hS
    rw [ite_eq_right (fun h => hM_def (beq_iff_eq.1 h))] at hS
    let M := a0 + 2 * sp.length
    set pivs := Z.foldl (fun acc z => insertRREF ops M acc (hermRow ops frob α a0 sp (coord z))) []
    split_ifs at hS with hpiv
    cases hex : extractNullVec ops M pivs with
    | none => rw [hex] at hS; simp at hS
    | some cVec =>
      rw [hex] at hS; dsimp only at hS
      split_ifs at hS with hnz hfix hzero hrank
      have hhMat : hMat = hMatOfVec ops frob α a0 sp cVec := (Option.some.inj hS).symm
      rw [← hhMat] at hzero hrank
      have hfix_all : ∀ k < M, frob (cVec.getD k ops.zero) = cVec.getD k ops.zero := fun k hk => by
        have h1 : (List.range M).all (fun k => frob (cVec.getD k ops.zero) == cVec.getD k ops.zero) = true := by
          cases hb : (List.range M).all (fun k => frob (cVec.getD k ops.zero) == cVec.getD k ops.zero)
          · exfalso; apply hfix; rw [hb]; rfl
          · rfl
        exact beq_iff_eq.1 (List.all_eq_true.1 h1 k (List.mem_range.2 hk))
      have hcVec_nz : ∃ k₀ < M, cVec.getD k₀ ops.zero ≠ ops.zero := by
        have h1 : (List.range M).any (fun k => cVec.getD k ops.zero != ops.zero) = true := by
          cases hb : (List.range M).any (fun k => cVec.getD k ops.zero != ops.zero)
          · exfalso; apply hnz; rw [hb]; rfl
          · rfl
        obtain ⟨k, hk, hkb⟩ := List.any_eq_true.1 h1; exact ⟨k, List.mem_range.1 hk, bne_iff_ne.1 hkb⟩
      have hsymm : ∀ i j : Fin a0, σ (ρ (hMat i j)) = ρ (hMat j i) := fun i j => by
        rw [hσρ, hhMat]; dsimp only [hMatOfVec]
        by_cases hij : i = j
        · subst hij; simp only [beq_self_eq_true, ↓reduceIte, hfix_all i.1 (by omega)]; rfl
        · simp only [beq_false_of_ne hij, beq_false_of_ne (Ne.symm hij), Bool.false_eq_true, ↓reduceIte]
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
          · simp only [hlt, show ¬ j.1 < i.1 by omega, ↓reduceIte]; rfl
          · simp only [hgt, show ¬ i.1 < j.1 by omega, ↓reduceIte]; rw [← hσρ, ← hσρ, hσσ']
      have hB_herm : IsHermitianForm σ (hermFormOfMat σ ρ hMat) := by
        refine ⟨fun x y z => ?_, fun c x y => ?_, fun x y => ?_, fun x hx => ?_⟩
        · simp only [hermFormOfMat, Pi.add_apply]; rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        · simp only [hermFormOfMat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
        · simp only [hermFormOfMat, map_sum, map_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hσσ', hsymm i j]; ring
        · have hrk : matRank ops a0 (hermRows a0 hMat) = a0 := by simp only [bne_iff_ne, not_not] at hrank; exact hrank
          have hw : ∀ r ∈ hermRows a0 hMat,
              ∑ j : Fin a0, (⟨r.getD j.1 ops.zero⟩ : FFCarrier q ops) * (e.symm (x j)) = 0 := by
            rintro r hr; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hr
            apply e.injective; rw [map_zero, map_sum]
            have hx0 := congrArg σ (hx (Pi.single i 1))
            have hx1 : hermFormOfMat σ ρ hMat x (Pi.single i 1) = ∑ j : Fin a0, σ (x j) * ρ (hMat j i) :=
              Finset.sum_congr rfl fun j _ => by
                rw [Finset.sum_eq_single i (fun l _ hli => by simp [hli]) (fun h => absurd (Finset.mem_univ i) h)]; simp
            rw [hx1, map_zero, map_sum] at hx0; rw [← hx0]
            exact Finset.sum_congr rfl fun j _ => by
              rw [map_mul, map_mul, hσσ', hsymm j i, getD_ofFn, e.apply_symm_apply]; dsimp only [ρ]; ring
          have hx_ff := (matRank_full_iff ops hOps (hermRows a0 hMat)).1 hrk (fun j => e.symm (x j)) hw
          funext j; exact e.symm.injective (by simpa using congrFun hx_ff j)
      have hZ0 : ∀ z ∈ Z, hermFormOfMat σ ρ hMat (fun j => ρ (coord z j)) (fun j => ρ (coord z j)) = 0 := fun z hz => by
        have hb : evalHermMat ops frob a0 hMat (coord z) = ops.zero := by
          simp only [List.any_eq_true, bne_iff_ne, not_exists, not_and, not_not] at hzero; exact hzero z hz
        have h1 := congrArg (fun x => e ⟨x⟩) hb
        rw [show e ⟨evalHermMat ops frob a0 hMat (coord z)⟩ = e.toRingHom ⟨evalHermMat ops frob a0 hMat (coord z)⟩ from rfl,
          evalHermMat_eq ops frob e.toRingHom σ (map_zero e) (fun a b => map_add e ⟨a⟩ ⟨b⟩)
            (fun a b => map_mul e ⟨a⟩ ⟨b⟩) hσρ, show e ⟨ops.zero⟩ = 0 from map_zero e] at h1
        exact h1
      refine ⟨σ, hσσ, hσne, hσρ, hB_herm, hZ0, fun B' hB' hB'Z => ?_⟩
      have hα_diff : ρ α - σ (ρ α) ≠ 0 := fun h => hα_ne (congrArg FFCarrier.val
        (e.injective (by rw [← hσρ]; exact (sub_eq_zero.1 h).symm)))
      let bFun : Fin a0 → Fin a0 → GaloisField p fDeg := fun i j =>
        (B' (Pi.single i 1) (Pi.single j 1) - σ (B' (Pi.single i 1) (Pi.single j 1))) / (ρ α - σ (ρ α))
      let aFun : Fin a0 → Fin a0 → GaloisField p fDeg := fun i j =>
        B' (Pi.single i 1) (Pi.single j 1) - bFun i j * ρ α
      have hb_fix : ∀ i j, σ (bFun i j) = bFun i j := fun i j => by
        dsimp only [bFun]; rw [map_div₀, map_sub, map_sub, hσσ', hσσ',
          show σ (B' (Pi.single i 1) (Pi.single j 1)) - B' (Pi.single i 1) (Pi.single j 1) =
            -(B' (Pi.single i 1) (Pi.single j 1) - σ (B' (Pi.single i 1) (Pi.single j 1))) by ring,
          show σ (ρ α) - ρ α = -(ρ α - σ (ρ α)) by ring, neg_div_neg_eq]
      have ha_fix : ∀ i j, σ (aFun i j) = aFun i j := fun i j => by
        dsimp only [aFun]; rw [map_sub, map_mul, hb_fix i j]
        have hdiff : B' (Pi.single i 1) (Pi.single j 1) - σ (B' (Pi.single i 1) (Pi.single j 1)) =
            bFun i j * (ρ α - σ (ρ α)) := (div_mul_cancel₀ _ hα_diff).symm
        linear_combination -hdiff
      let wFun : Fin M → FFCarrier q ops := fun k =>
        if hk : k.1 < a0 then e.symm (B' (Pi.single ⟨k.1, hk⟩ 1) (Pi.single ⟨k.1, hk⟩ 1))
        else let p := sp[(k.1 - a0) / 2]'(by omega)
          if (k.1 - a0) % 2 == 0 then e.symm (aFun p.1 p.2) else e.symm (bFun p.1 p.2)
      let rowsList : List (Array (Fin q)) := Z.map fun z => hermRow ops frob α a0 sp (coord z)
      have hpivEq : pivs = rowsList.foldl (insertRREF ops M) [] := by simp [pivs, rowsList, List.foldl_map]
      obtain ⟨_, huniq⟩ := extractNullVec_spec ops hOps (hpivEq ▸ rrefState_foldl ops hOps M rowsList) hex
      obtain ⟨c, hc⟩ := huniq wFun (fun r hr => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
        apply e.injective
        rw [hermRow_dot_eq_herm ops hOps frob α e σ hσσ hσρ B' hB'.1 hB'.2.1 hB'.2.2.1 aFun bFun
          (fun i j => sub_add_cancel _ _) ha_fix hb_fix (coord z) wFun
          (fun i => by dsimp only [wFun]; rw [dite_eq_left i.2, e.apply_symm_apply])
          (fun idx => by
            dsimp only [wFun]; rw [dite_eq_right (by omega),
              ite_eq_left (by simp), e.apply_symm_apply]
            have hdiv : (a0 + 2 * idx.1 - a0) / 2 = idx.1 := by omega
            simp only [hdiv, sp])
          (fun idx => by
            dsimp only [wFun]; rw [dite_eq_right (by omega),
              ite_eq_right (by rw [show a0 + 2 * idx.1 + 1 - a0 = 2 * idx.1 + 1 by omega]; simp),
              e.apply_symm_apply]
            have hdiv : (a0 + 2 * idx.1 + 1 - a0) / 2 = idx.1 := by omega
            simp only [hdiv, sp]), hB'Z z hz, map_zero])
      obtain ⟨k₀, hk₀, hck₀⟩ := hcVec_nz
      have hcFix : σ (e c) = e c := by
        have hwk₀ := congrArg e (hc ⟨k₀, hk₀⟩); rw [map_mul] at hwk₀
        have hcv_nz : e ⟨cVec.getD k₀ ops.zero⟩ ≠ 0 := fun h0 =>
          hck₀ (congrArg FFCarrier.val (e.injective (h0.trans (map_zero e).symm)))
        have hfix_w : σ (e (wFun ⟨k₀, hk₀⟩)) = e (wFun ⟨k₀, hk₀⟩) := by
          dsimp only [wFun]; split_ifs <;> rw [e.apply_symm_apply]
          · exact (hB'.2.2.1 _ _).symm
          · exact ha_fix _ _
          · exact hb_fix _ _
        have hfix_c : σ (e ⟨cVec.getD k₀ ops.zero⟩) = e ⟨cVec.getD k₀ ops.zero⟩ := by
          rw [hσρ, hfix_all k₀ hk₀]
        have h1 : σ (e c) * e ⟨cVec.getD k₀ ops.zero⟩ = e c * e ⟨cVec.getD k₀ ops.zero⟩ := by
          conv_lhs => rhs; rw [← hfix_c]
          rw [← map_mul, ← hwk₀, hfix_w, hwk₀]
        exact mul_right_cancel₀ hcv_nz h1
      refine ⟨e c, hcFix, fun u v => ?_⟩
      rw [hermForm_expand hσσ hB'.1 hB'.2.1 hB'.2.2.1 u v]
      change _ = e c * ∑ i : Fin a0, ∑ j : Fin a0, σ (u i) * ρ (hMat i j) * v j
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      have hpair : ∀ (x y : Fin a0) (hxy : x.1 < y.1), B' (Pi.single x 1) (Pi.single y 1) = e c * ρ (hMat x y) := by
        intro x y hxy
        obtain ⟨idx, hidx, hpidx⟩ := List.getElem_of_mem ((strictPairs_mem a0 x y).2 hxy)
        have hm1 : a0 + 2 * idx < M := by dsimp only [M, sp]; omega
        have hm2 : a0 + 2 * idx + 1 < M := by dsimp only [M, sp]; omega
        have hw1 := congrArg e (hc ⟨a0 + 2 * idx, hm1⟩); rw [map_mul] at hw1
        have hw2 := congrArg e (hc ⟨a0 + 2 * idx + 1, hm2⟩); rw [map_mul] at hw2
        have hf1 : e (wFun ⟨a0 + 2 * idx, hm1⟩) = aFun x y := by
          dsimp only [wFun]; rw [dite_eq_right (by omega),
            ite_eq_left (by simp), e.apply_symm_apply]
          have hdiv : (a0 + 2 * idx - a0) / 2 = idx := by omega
          simp only [hdiv, sp, hpidx]
        have hf2 : e (wFun ⟨a0 + 2 * idx + 1, hm2⟩) = bFun x y := by
          dsimp only [wFun]; rw [dite_eq_right (by omega),
            ite_eq_right (by rw [show a0 + 2 * idx + 1 - a0 = 2 * idx + 1 by omega]; simp),
            e.apply_symm_apply]
          have hdiv : (a0 + 2 * idx + 1 - a0) / 2 = idx := by omega
          simp only [hdiv, sp, hpidx]
        have hm : hMat x y = ops.add (cVec.getD (a0 + 2 * idx) ops.zero) (ops.mul (cVec.getD (a0 + 2 * idx + 1) ops.zero) α) := by
          rw [hhMat]; dsimp only [hMatOfVec]
          simp only [beq_false_of_ne (Fin.ne_of_val_ne (ne_of_lt hxy)), Bool.false_eq_true, hxy, ↓reduceIte]
          have hfi := findIdx_eq_of_nodup (fun u v : Fin a0 × Fin a0 => u.1 == v.1 && u.2 == v.2)
            (fun u v => by simp [Prod.ext_iff]) sp (strictPairs_nodup a0) idx hidx
          rw [show (fun q : Fin a0 × Fin a0 => q.1 == x && q.2 == y) =
            (fun q => q.1 == sp[idx].1 && q.2 == sp[idx].2) from funext fun q => by rw [hpidx], hfi]
        have hρ_hm : ρ (hMat x y) = e ⟨cVec.getD (a0 + 2 * idx) ops.zero⟩ +
            e ⟨cVec.getD (a0 + 2 * idx + 1) ops.zero⟩ * ρ α := by
          rw [hm]; dsimp only [ρ]
          change e (⟨cVec.getD (a0 + 2 * idx) ops.zero⟩ + ⟨cVec.getD (a0 + 2 * idx + 1) ops.zero⟩ * ⟨α⟩) = _
          rw [map_add, map_mul]
        rw [hρ_hm, ← sub_add_cancel (B' (Pi.single x 1) (Pi.single y 1)) (bFun x y * ρ α),
          show B' (Pi.single x 1) (Pi.single y 1) - bFun x y * ρ α = aFun x y from rfl,
          ← hf1, ← hf2, hw1, hw2]; ring
      have hmat_eq : B' (Pi.single i 1) (Pi.single j 1) = e c * ρ (hMat i j) := by
        rcases lt_trichotomy i.1 j.1 with hij | hij | hji
        · exact hpair i j hij
        · obtain rfl := Fin.ext hij
          have hw0 := congrArg e (hc ⟨i.1, by show i.1 < a0 + 2 * sp.length; omega⟩); rw [map_mul] at hw0
          have hf0 : e (wFun ⟨i.1, by show i.1 < a0 + 2 * sp.length; omega⟩) = B' (Pi.single i 1) (Pi.single i 1) := by
            dsimp only [wFun]; rw [dite_eq_left i.2, e.apply_symm_apply]
          have hm : hMat i i = cVec.getD i.1 ops.zero := by rw [hhMat]; dsimp only [hMatOfVec]; simp
          rw [← hf0, hw0, hm]
        · rw [hB'.2.2.1 (Pi.single i 1) (Pi.single j 1), hpair j i hji, map_mul, hcFix, hsymm j i]
      rw [hmat_eq]; ring

/-- Completeness of `solveUnitaryForm?`: if `B` is a nondegenerate `σ`-Hermitian form vanishing on
`Z` and every (possibly degenerate) `σ`-Hermitian form vanishing on `Z` is a `Fix(σ)`-multiple of `B`,
then `solveUnitaryForm?` returns `some`. -/
theorem solveUnitaryForm?_complete {n q p fDeg a0 : ℕ} [Fact p.Prime] (ha0 : 1 ≤ a0)
    (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (frob : Fin q → Fin q) (hF : checkFrobAut q ops frob = true)
    (coord : Fin n → Fin a0 → Fin q) (Z : List (Fin n))
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* GaloisField p fDeg)
    (σ : GaloisField p fDeg ≃+* GaloisField p fDeg) (hσσ : σ.symm = σ) (hσρ : ∀ x, σ (e ⟨x⟩) = e ⟨frob x⟩)
    (B : (Fin a0 → GaloisField p fDeg) → (Fin a0 → GaloisField p fDeg) → GaloisField p fDeg)
    (hB : IsHermitianForm σ B)
    (hBZ : ∀ z ∈ Z, B (fun j => e ⟨coord z j⟩) (fun j => e ⟨coord z j⟩) = 0)
    (hBuniq : ∀ B' : (Fin a0 → GaloisField p fDeg) → (Fin a0 → GaloisField p fDeg) → GaloisField p fDeg,
      (∀ x y z, B' x (y + z) = B' x y + B' x z) → (∀ c x y, B' x (c • y) = c * B' x y) →
      (∀ x y, B' x y = σ (B' y x)) →
      (∀ z ∈ Z, B' (fun j => e ⟨coord z j⟩) (fun j => e ⟨coord z j⟩) = 0) →
      ∃ c : GaloisField p fDeg, σ c = c ∧ ∀ u v, B' u v = c * B u v) :
    ∃ hMat, solveUnitaryForm? ops frob a0 coord Z = some hMat := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let ρ : Fin q → GaloisField p fDeg := fun x => e ⟨x⟩
  have hσσ' : ∀ x : GaloisField p fDeg, σ (σ x) = x := invol_apply hσσ
  have hfind_some : ∃ α : Fin q, ((List.finRange q).find? fun α => frob α != α) = some α := by
    unfold checkFrobAut at hF
    simp only [Bool.and_eq_true, List.any_eq_true, bne_iff_ne] at hF
    obtain ⟨α₀, hα₀m, hα₀⟩ := hF.1.2
    cases hf : (List.finRange q).find? fun α => frob α != α with
    | none => exfalso; have := List.find?_eq_none.1 hf α₀ hα₀m; simp [hα₀] at this
    | some α => exact ⟨α, rfl⟩
  obtain ⟨α, hfind⟩ := hfind_some
  have hα_ne : frob α ≠ α := by simpa using List.find?_some hfind
  have hα_diff : ρ α - σ (ρ α) ≠ 0 := fun h => hα_ne (congrArg FFCarrier.val
    (e.injective (by rw [← hσρ]; exact (sub_eq_zero.1 h).symm)))
  let sp := strictPairs a0; let M := a0 + 2 * sp.length
  have hMpos : 1 ≤ M := by omega
  have hsp_nd := strictPairs_nodup a0
  let P : Fin q → Prop := fun x => frob x = x
  have hP0 : P ops.zero := by
    change (⟨frob ops.zero⟩ : FFCarrier q ops).val = (⟨ops.zero⟩ : FFCarrier q ops).val
    apply congrArg FFCarrier.val; apply e.injective
    rw [← hσρ, show (⟨ops.zero⟩ : FFCarrier q ops) = 0 from rfl, map_zero, map_zero]
  have hP1 : P ops.one := by
    change (⟨frob ops.one⟩ : FFCarrier q ops).val = (⟨ops.one⟩ : FFCarrier q ops).val
    apply congrArg FFCarrier.val; apply e.injective
    rw [← hσρ, show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl, map_one, map_one]
  have hPadd : ∀ a b, P a → P b → P (ops.add a b) := fun a b ha hb =>
    congrArg FFCarrier.val (e.injective (by
      rw [← hσρ, show (⟨ops.add a b⟩ : FFCarrier q ops) = ⟨a⟩ + ⟨b⟩ from rfl, map_add, map_add, hσρ, hσρ, ha, hb]))
  have hPneg : ∀ a, P a → P (ops.neg a) := fun a ha =>
    congrArg FFCarrier.val (e.injective (by
      rw [← hσρ, checkFieldOps_neg_eq hOps, map_neg, map_neg, hσρ, ha]))
  have hPmul : ∀ a b, P a → P b → P (ops.mul a b) := fun a b ha hb =>
    congrArg FFCarrier.val (e.injective (by
      rw [← hσρ, show (⟨ops.mul a b⟩ : FFCarrier q ops) = ⟨a⟩ * ⟨b⟩ from rfl, map_mul, map_mul, hσρ, hσρ, ha, hb]))
  have hPinv : ∀ a, a ≠ ops.zero → P a → P (ops.inv a) := fun a ha0' ha =>
    congrArg FFCarrier.val (e.injective (by
      have hmul : e ⟨a⟩ * e ⟨ops.inv a⟩ = 1 := by
        rw [← map_mul, show (⟨a⟩ : FFCarrier q ops) * ⟨ops.inv a⟩ = ⟨ops.mul a (ops.inv a)⟩ from rfl,
          checkFieldOps_inv_ne hOps ha0', show (⟨ops.one⟩ : FFCarrier q ops) = 1 from rfl, map_one]
      have hane : e ⟨a⟩ ≠ 0 := fun h0 => ha0' (congrArg FFCarrier.val (e.injective (h0.trans (map_zero e).symm)))
      have h2 : e ⟨a⟩ * σ (e ⟨ops.inv a⟩) = 1 := by
        have := congrArg σ hmul; rw [map_mul, map_one, hσρ, ha] at this; exact this
      rw [← hσρ]; exact mul_left_cancel₀ hane (h2.trans hmul.symm)))
  let rowsList : List (Array (Fin q)) := Z.map fun z => hermRow ops frob α a0 sp (coord z)
  have hrowsP : ∀ r ∈ rowsList, ∀ k : Fin M, P (r.getD k.1 ops.zero) := by
    intro r hr k; obtain ⟨z, _, rfl⟩ := List.mem_map.1 hr
    by_cases hk : k.1 < a0
    · rw [hermRow_getD_diag ops frob α sp (coord z) ⟨k.1, hk⟩]
      exact congrArg FFCarrier.val (e.injective (by
        rw [← hσρ, show (⟨ops.mul (frob (coord z ⟨k.1, hk⟩)) (coord z ⟨k.1, hk⟩)⟩ : FFCarrier q ops) =
          ⟨frob (coord z ⟨k.1, hk⟩)⟩ * ⟨coord z ⟨k.1, hk⟩⟩ from rfl,
          map_mul, map_mul, ← hσρ, hσσ', mul_comm]))
    · have hidx_lt : (k.1 - a0) / 2 < sp.length := by have := k.2; omega
      obtain ⟨h0, h1⟩ := hermRow_getD_off ops frob α sp (coord z) ⟨(k.1 - a0) / 2, hidx_lt⟩
      have htr : ∀ x : Fin q, P (ops.add x (frob x)) := fun x =>
        congrArg FFCarrier.val (e.injective (by
          rw [← hσρ, show (⟨ops.add x (frob x)⟩ : FFCarrier q ops) = ⟨x⟩ + ⟨frob x⟩ from rfl,
            map_add, map_add, ← hσρ, hσσ', add_comm]))
      by_cases hev : (k.1 - a0) % 2 = 0
      · have heq : k.1 = a0 + 2 * ((k.1 - a0) / 2) := by omega
        rw [heq, h0]; exact htr _
      · have heq : k.1 = a0 + 2 * ((k.1 - a0) / 2) + 1 := by omega
        rw [heq, h1]; exact htr _
  let bFunB : Fin a0 → Fin a0 → GaloisField p fDeg := fun i j =>
    (B (Pi.single i 1) (Pi.single j 1) - σ (B (Pi.single i 1) (Pi.single j 1))) / (ρ α - σ (ρ α))
  let aFunB : Fin a0 → Fin a0 → GaloisField p fDeg := fun i j =>
    B (Pi.single i 1) (Pi.single j 1) - bFunB i j * ρ α
  have hbB_fix : ∀ i j, σ (bFunB i j) = bFunB i j := fun i j => by
    dsimp only [bFunB]; rw [map_div₀, map_sub, map_sub, hσσ', hσσ',
      show σ (B (Pi.single i 1) (Pi.single j 1)) - B (Pi.single i 1) (Pi.single j 1) =
        -(B (Pi.single i 1) (Pi.single j 1) - σ (B (Pi.single i 1) (Pi.single j 1))) by ring,
      show σ (ρ α) - ρ α = -(ρ α - σ (ρ α)) by ring, neg_div_neg_eq]
  have haB_fix : ∀ i j, σ (aFunB i j) = aFunB i j := fun i j => by
    dsimp only [aFunB]; rw [map_sub, map_mul, hbB_fix i j]
    have hdiff := (div_mul_cancel₀ (B (Pi.single i 1) (Pi.single j 1) - σ (B (Pi.single i 1) (Pi.single j 1))) hα_diff).symm
    change _ - _ = bFunB i j * _ at hdiff; linear_combination -hdiff
  let wB : Fin M → FFCarrier q ops := fun k =>
    if hk : k.1 < a0 then e.symm (B (Pi.single ⟨k.1, hk⟩ 1) (Pi.single ⟨k.1, hk⟩ 1))
    else let p := sp[(k.1 - a0) / 2]'(by omega)
      if (k.1 - a0) % 2 == 0 then e.symm (aFunB p.1 p.2) else e.symm (bFunB p.1 p.2)
  have hwB_null : ∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * wB k = 0 := by
    intro r hr; obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    apply e.injective
    rw [hermRow_dot_eq_herm ops hOps frob α e σ hσσ hσρ B hB.1 hB.2.1 hB.2.2.1 aFunB bFunB
      (fun i j => sub_add_cancel _ _) haB_fix hbB_fix (coord z) wB
      (fun i => by dsimp only [wB]; rw [dite_eq_left i.2, e.apply_symm_apply])
      (fun idx => by
        dsimp only [wB]; rw [dite_eq_right (by omega),
          ite_eq_left (by simp), e.apply_symm_apply]
        have hdiv : (a0 + 2 * idx.1 - a0) / 2 = idx.1 := by omega
        simp only [hdiv, sp])
      (fun idx => by
        dsimp only [wB]; rw [dite_eq_right (by omega),
          ite_eq_right (by rw [show a0 + 2 * idx.1 + 1 - a0 = 2 * idx.1 + 1 by omega]; simp),
          e.apply_symm_apply]
        have hdiv : (a0 + 2 * idx.1 + 1 - a0) / 2 = idx.1 := by omega
        simp only [hdiv, sp]), hBZ z hz, map_zero]
  have hwB_ne : wB ≠ 0 := by
    intro h0
    have hB0 : ∀ i j : Fin a0, B (Pi.single i 1) (Pi.single j 1) = 0 := by
      have hlt : ∀ x y : Fin a0, x.1 < y.1 → B (Pi.single x 1) (Pi.single y 1) = 0 := fun x y hxy => by
        obtain ⟨idx, hidx, hpidx⟩ := List.getElem_of_mem ((strictPairs_mem a0 x y).2 hxy)
        have hm1 : a0 + 2 * idx < M := by dsimp only [M, sp]; omega
        have hm2 : a0 + 2 * idx + 1 < M := by dsimp only [M, sp]; omega
        have ha0_eq : aFunB x y = 0 := by
          have h1 := congrArg e (congrFun h0 ⟨a0 + 2 * idx, hm1⟩)
          dsimp only [wB] at h1; rw [dite_eq_right (by omega),
            ite_eq_left (by simp),
            e.apply_symm_apply, Pi.zero_apply, map_zero] at h1
          have hdiv : (a0 + 2 * idx - a0) / 2 = idx := by omega
          simpa only [hdiv, sp, hpidx] using h1
        have hb0_eq : bFunB x y = 0 := by
          have h2 := congrArg e (congrFun h0 ⟨a0 + 2 * idx + 1, hm2⟩)
          dsimp only [wB] at h2; rw [dite_eq_right (by omega),
            ite_eq_right (by rw [show a0 + 2 * idx + 1 - a0 = 2 * idx + 1 by omega]; simp),
            e.apply_symm_apply, Pi.zero_apply, map_zero] at h2
          have hdiv : (a0 + 2 * idx + 1 - a0) / 2 = idx := by omega
          simpa only [hdiv, sp, hpidx] using h2
        rw [← sub_add_cancel (B (Pi.single x 1) (Pi.single y 1)) (bFunB x y * ρ α),
          show B (Pi.single x 1) (Pi.single y 1) - bFunB x y * ρ α = aFunB x y from rfl, ha0_eq, hb0_eq]; ring
      intro i j; rcases lt_trichotomy i.1 j.1 with hij | hij | hji
      · exact hlt i j hij
      · obtain rfl := Fin.ext hij
        have h1 := congrArg e (congrFun h0 ⟨i.1, by omega⟩)
        dsimp only [wB] at h1; rw [dite_eq_left i.2, e.apply_symm_apply, Pi.zero_apply, map_zero] at h1; exact h1
      · rw [hB.2.2.1, hlt j i hji, map_zero]
    have hzero : ∀ v, B (Pi.single ⟨0, ha0⟩ 1) v = 0 := fun v => by
      rw [hermForm_expand hσσ hB.1 hB.2.1 hB.2.2.1]; simp [hB0]
    have := hB.2.2.2 (Pi.single ⟨0, ha0⟩ 1) hzero
    exact (one_ne_zero : (1 : GaloisField p fDeg) ≠ 0) (by simpa using congrFun this ⟨0, ha0⟩)
  have hHermOfW : ∀ (w : Fin M → FFCarrier q ops), (∀ k, P (w k).val) →
      let arr := Array.ofFn fun k : Fin M => (w k).val
      let hMat := hMatOfVec ops frob α a0 sp arr
      let Bw := hermFormOfMat σ ρ hMat
      (∀ x y z, Bw x (y + z) = Bw x y + Bw x z) ∧
      (∀ c x y, Bw x (c • y) = c * Bw x y) ∧
      (∀ x y, Bw x y = σ (Bw y x)) ∧
      (∀ i : Fin a0, Bw (Pi.single i 1) (Pi.single i 1) = e (w ⟨i.1, by show i.1 < a0 + 2 * sp.length; omega⟩)) ∧
      (∀ idx : Fin sp.length, Bw (Pi.single sp[idx.1].1 1) (Pi.single sp[idx.1].2 1) =
        e (w ⟨a0 + 2 * idx.1, by show a0 + 2 * idx.1 < a0 + 2 * sp.length; omega⟩) +
        e (w ⟨a0 + 2 * idx.1 + 1, by show a0 + 2 * idx.1 + 1 < a0 + 2 * sp.length; omega⟩) * ρ α) ∧
      (∀ z ∈ Z, Bw (fun j => ρ (coord z j)) (fun j => ρ (coord z j)) =
        e (∑ k : Fin M, (⟨(hermRow ops frob α a0 sp (coord z)).getD k.1 ops.zero⟩ : FFCarrier q ops) * w k)) := by
    intro w hwP; set arr := Array.ofFn fun k : Fin M => (w k).val
    set hMat := hMatOfVec ops frob α a0 sp arr; set Bw := hermFormOfMat σ ρ hMat
    have hsym : ∀ i j : Fin a0, σ (ρ (hMat i j)) = ρ (hMat j i) := fun i j => by
      rw [hσρ]; dsimp only [hMat, hMatOfVec]
      by_cases hij : i = j
      · subst hij; simp only [beq_self_eq_true, ↓reduceIte]
        rw [getD_ofFn _ ⟨i.1, by omega⟩, hwP]
      · simp only [beq_false_of_ne hij, beq_false_of_ne (Ne.symm hij), Bool.false_eq_true, ↓reduceIte]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · simp only [hlt, show ¬ j.1 < i.1 by omega, ↓reduceIte]; rfl
        · simp only [hgt, show ¬ i.1 < j.1 by omega, ↓reduceIte]; rw [← hσρ, ← hσρ, hσσ']
    have hBw_add : ∀ x y z, Bw x (y + z) = Bw x y + Bw x z := fun x y z => by
      simp only [Bw, hermFormOfMat, Pi.add_apply]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hBw_smul : ∀ c x y, Bw x (c • y) = c * Bw x y := fun c x y => by
      simp only [Bw, hermFormOfMat, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hBw_sym : ∀ x y, Bw x y = σ (Bw y x) := fun x y => by
      simp only [Bw, hermFormOfMat, map_sum, map_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hσσ', hsym i j]; ring
    have hBw_ij : ∀ i j : Fin a0, Bw (Pi.single i 1) (Pi.single j 1) = ρ (hMat i j) := fun i j => by
      simp only [Bw, hermFormOfMat]
      rw [Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun b _ => by simp [hai])
        (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single j (fun b _ hbj => by simp [hbj]) (fun h => absurd (Finset.mem_univ _) h)]
      simp
    have hBw_diag : ∀ i : Fin a0, Bw (Pi.single i 1) (Pi.single i 1) = e (w ⟨i.1, by omega⟩) := fun i => by
      rw [hBw_ij]; dsimp only [hMat, hMatOfVec]; simp only [beq_self_eq_true, ↓reduceIte]
      rw [getD_ofFn _ ⟨i.1, by omega⟩]
    have hBw_off : ∀ idx : Fin sp.length, Bw (Pi.single sp[idx.1].1 1) (Pi.single sp[idx.1].2 1) =
        e (w ⟨a0 + 2 * idx.1, by omega⟩) +
        e (w ⟨a0 + 2 * idx.1 + 1, by omega⟩) * ρ α := fun idx => by
      rw [hBw_ij]; dsimp only [hMat, hMatOfVec]
      have hlt : sp[idx.1].1.1 < sp[idx.1].2.1 := (strictPairs_mem a0 _ _).1 (List.getElem_mem idx.2)
      simp only [beq_false_of_ne (Fin.ne_of_val_ne (ne_of_lt hlt)), Bool.false_eq_true, hlt, ↓reduceIte]
      have hfi := findIdx_eq_of_nodup (fun u v : Fin a0 × Fin a0 => u.1 == v.1 && u.2 == v.2)
        (fun u v => by simp [Prod.ext_iff]) sp hsp_nd idx.1 idx.2
      rw [hfi, getD_ofFn _ ⟨a0 + 2 * idx.1, by omega⟩,
        getD_ofFn _ ⟨a0 + 2 * idx.1 + 1, by omega⟩]
      exact (map_add e _ _).trans (by rw [show (⟨ops.mul (w ⟨a0 + 2 * idx.1 + 1, _⟩).val α⟩ : FFCarrier q ops) =
        w ⟨a0 + 2 * idx.1 + 1, _⟩ * ⟨α⟩ from rfl, map_mul])
    refine ⟨hBw_add, hBw_smul, hBw_sym, hBw_diag, hBw_off, fun z _ => ?_⟩
    have hfind_lt : ∀ (i j : Fin a0), i.1 < j.1 →
        sp.findIdx (fun p => p.1 == i && p.2 == j) < sp.length := fun i j h =>
      List.findIdx_lt_length.2 ⟨(i, j), (strictPairs_mem a0 i j).2 h, by simp⟩
    let aF : Fin a0 → Fin a0 → GaloisField p fDeg := fun i j =>
      if h : i.1 < j.1 then e (w ⟨a0 + 2 * (sp.findIdx fun p => p.1 == i && p.2 == j),
        by have := hfind_lt i j h; omega⟩)
      else Bw (Pi.single i 1) (Pi.single j 1) -
        ((Bw (Pi.single i 1) (Pi.single j 1) - σ (Bw (Pi.single i 1) (Pi.single j 1))) / (ρ α - σ (ρ α))) * ρ α
    let bF : Fin a0 → Fin a0 → GaloisField p fDeg := fun i j =>
      if h : i.1 < j.1 then e (w ⟨a0 + 2 * (sp.findIdx fun p => p.1 == i && p.2 == j) + 1,
        by have := hfind_lt i j h; omega⟩)
      else (Bw (Pi.single i 1) (Pi.single j 1) - σ (Bw (Pi.single i 1) (Pi.single j 1))) / (ρ α - σ (ρ α))
    have haF_fix : ∀ i j, σ (aF i j) = aF i j := fun i j => by
      dsimp only [aF]; split_ifs with h
      · rw [show e (w _) = ρ (w _).val from rfl, hσρ, hwP]
      · set x := Bw (Pi.single i 1) (Pi.single j 1)
        have hbf : σ ((x - σ x) / (ρ α - σ (ρ α))) = (x - σ x) / (ρ α - σ (ρ α)) := by
          rw [map_div₀, map_sub, map_sub, hσσ', hσσ', show σ x - x = -(x - σ x) by ring,
            show σ (ρ α) - ρ α = -(ρ α - σ (ρ α)) by ring, neg_div_neg_eq]
        rw [map_sub, map_mul, hbf]
        have hd := (div_mul_cancel₀ (x - σ x) hα_diff).symm; linear_combination -hd
    have hbF_fix : ∀ i j, σ (bF i j) = bF i j := fun i j => by
      dsimp only [bF]; split_ifs with h
      · rw [show e (w _) = ρ (w _).val from rfl, hσρ, hwP]
      · set x := Bw (Pi.single i 1) (Pi.single j 1)
        rw [map_div₀, map_sub, map_sub, hσσ', hσσ', show σ x - x = -(x - σ x) by ring,
          show σ (ρ α) - ρ α = -(ρ α - σ (ρ α)) by ring, neg_div_neg_eq]
    have habF_eq : ∀ i j, aF i j + bF i j * ρ α = Bw (Pi.single i 1) (Pi.single j 1) := fun i j => by
      dsimp only [aF, bF]; split_ifs with h
      · obtain ⟨idx, hidx, hpidx⟩ := List.getElem_of_mem ((strictPairs_mem a0 i j).2 h)
        have hfi := findIdx_eq_of_nodup (fun u v : Fin a0 × Fin a0 => u.1 == v.1 && u.2 == v.2)
          (fun u v => by simp [Prod.ext_iff]) sp hsp_nd idx hidx
        have hfi' : sp.findIdx (fun p => p.1 == i && p.2 == j) = idx := by
          rw [show (fun p : Fin a0 × Fin a0 => p.1 == i && p.2 == j) = (fun p => p.1 == sp[idx].1 && p.2 == sp[idx].2) by
            funext p; rw [hpidx]]; exact hfi
        have ho := hBw_off ⟨idx, hidx⟩; rw [hpidx] at ho
        rw [ho]; congr 1
        · exact congrArg e (congrArg w (Fin.ext (by simp only [hfi', sp])))
        · congr 1; exact congrArg e (congrArg w (Fin.ext (by simp only [hfi', sp])))
      · exact sub_add_cancel _ _
    symm
    exact hermRow_dot_eq_herm ops hOps frob α e σ hσσ hσρ Bw hBw_add hBw_smul hBw_sym aF bF habF_eq
      haF_fix hbF_fix (coord z) w (fun i => (hBw_diag i).symm)
      (fun idx => by
        have hlt : sp[idx.1].1.1 < sp[idx.1].2.1 := (strictPairs_mem a0 _ _).1 (List.getElem_mem idx.2)
        have hfi := findIdx_eq_of_nodup (fun u v : Fin a0 × Fin a0 => u.1 == v.1 && u.2 == v.2)
          (fun u v => by simp [Prod.ext_iff]) sp hsp_nd idx.1 idx.2
        dsimp only [aF]; rw [dite_eq_left hlt]; exact congrArg e (congrArg w (Fin.ext (by simp only [hfi, sp]))))
      (fun idx => by
        have hlt : sp[idx.1].1.1 < sp[idx.1].2.1 := (strictPairs_mem a0 _ _).1 (List.getElem_mem idx.2)
        have hfi := findIdx_eq_of_nodup (fun u v : Fin a0 × Fin a0 => u.1 == v.1 && u.2 == v.2)
          (fun u v => by simp [Prod.ext_iff]) sp hsp_nd idx.1 idx.2
        dsimp only [bF]; rw [dite_eq_left hlt]; exact congrArg e (congrArg w (Fin.ext (by simp only [hfi, sp]))))
  have hUniq : ∀ w₁ w₂ : Fin M → FFCarrier q ops,
      (∀ k, P (w₁ k).val) → (∀ k, P (w₂ k).val) →
      (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₁ k = 0) →
      (∀ r ∈ rowsList, ∑ k : Fin M, (⟨r.getD k.1 ops.zero⟩ : FFCarrier q ops) * w₂ k = 0) →
      w₂ ≠ 0 → ∃ c : FFCarrier q ops, ∀ k, w₁ k = c * w₂ k := by
    intro w₁ w₂ hP1w hP2w hw1 hw2 hw2ne
    obtain ⟨h1a, h1s, h1sy, h1d, h1o, h1z⟩ := hHermOfW w₁ hP1w
    obtain ⟨h2a, h2s, h2sy, h2d, h2o, h2z⟩ := hHermOfW w₂ hP2w
    obtain ⟨c₁, hc₁fix, hc₁⟩ := hBuniq _ h1a h1s h1sy fun z hz => by
      rw [h1z z hz, hw1 _ (List.mem_map_of_mem hz), map_zero]
    obtain ⟨c₂, hc₂fix, hc₂⟩ := hBuniq _ h2a h2s h2sy fun z hz => by
      rw [h2z z hz, hw2 _ (List.mem_map_of_mem hz), map_zero]
    have hcoeff_eq : ∀ (x y x' y' : GaloisField p fDeg), σ x = x → σ y = y → σ x' = x' → σ y' = y' →
        x + y * ρ α = x' + y' * ρ α → x = x' ∧ y = y' := fun x y x' y' hx hy hx' hy' heq => by
      have hσeq := congrArg σ heq; rw [map_add, map_add, map_mul, map_mul, hx, hy, hx', hy'] at hσeq
      have hdiff : (y - y') * (ρ α - σ (ρ α)) = 0 := by linear_combination heq - hσeq
      have hy_eq : y = y' := sub_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hα_diff)
      exact ⟨by linear_combination heq - hy_eq * ρ α, hy_eq⟩
    have hc2ne : c₂ ≠ 0 := fun hc20 => by
      apply hw2ne; funext k
      by_cases hk : k.1 < a0
      · have hd := h2d ⟨k.1, hk⟩; rw [hc₂, hc20, zero_mul] at hd
        exact e.injective (hd.symm.trans (map_zero e).symm)
      · have hidx_lt : (k.1 - a0) / 2 < sp.length := by have := k.2; omega
        let k1 : Fin M := ⟨a0 + 2 * ((k.1 - a0) / 2), by omega⟩
        let k2 : Fin M := ⟨a0 + 2 * ((k.1 - a0) / 2) + 1, by omega⟩
        have ho := h2o ⟨(k.1 - a0) / 2, hidx_lt⟩; rw [hc₂, hc20, zero_mul] at ho
        obtain ⟨hx0, hy0⟩ := hcoeff_eq (e (w₂ k1)) (e (w₂ k2)) 0 0
          (by rw [show e (w₂ k1) = ρ (w₂ k1).val from rfl, hσρ, hP2w])
          (by rw [show e (w₂ k2) = ρ (w₂ k2).val from rfl, hσρ, hP2w])
          (map_zero σ) (map_zero σ) (by simpa [k1, k2] using ho.symm)
        by_cases hev : (k.1 - a0) % 2 = 0
        · have hk1 : k = k1 := Fin.ext (by change k.1 = a0 + 2 * ((k.1 - a0) / 2); omega)
          rw [hk1]; exact e.injective (hx0.trans (map_zero e).symm)
        · have hk2 : k = k2 := Fin.ext (by change k.1 = a0 + 2 * ((k.1 - a0) / 2) + 1; omega)
          rw [hk2]; exact e.injective (hy0.trans (map_zero e).symm)
    let ratio : GaloisField p fDeg := c₁ / c₂
    have hratio_fix : σ ratio = ratio := by dsimp only [ratio]; rw [map_div₀, hc₁fix, hc₂fix]
    refine ⟨e.symm ratio, fun k => ?_⟩
    apply e.injective; rw [map_mul, e.apply_symm_apply]
    by_cases hk : k.1 < a0
    · have h1 := h1d ⟨k.1, hk⟩; have h2 := h2d ⟨k.1, hk⟩
      rw [hc₁] at h1; rw [hc₂] at h2; rw [show k = ⟨k.1, by omega⟩ from rfl, ← h1, ← h2]
      dsimp only [ratio]; field_simp [hc2ne]
    · have hidx_lt : (k.1 - a0) / 2 < sp.length := by have := k.2; omega
      let k1 : Fin M := ⟨a0 + 2 * ((k.1 - a0) / 2), by omega⟩
      let k2 : Fin M := ⟨a0 + 2 * ((k.1 - a0) / 2) + 1, by omega⟩
      have h1 := h1o ⟨(k.1 - a0) / 2, hidx_lt⟩; have h2 := h2o ⟨(k.1 - a0) / 2, hidx_lt⟩
      rw [hc₁] at h1; rw [hc₂] at h2
      have hmul_eq : e (w₁ k1) + e (w₁ k2) * ρ α =
          ratio * e (w₂ k1) + (ratio * e (w₂ k2)) * ρ α := by
        have hr : ratio * e (w₂ k1) + (ratio * e (w₂ k2)) * ρ α =
            ratio * (e (w₂ k1) + e (w₂ k2) * ρ α) := by ring
        rw [hr]; change _ = ratio * (e (w₂ ⟨a0 + 2 * ((k.1 - a0) / 2), _⟩) +
          e (w₂ ⟨a0 + 2 * ((k.1 - a0) / 2) + 1, _⟩) * ρ α)
        rw [← h2]; change e (w₁ ⟨a0 + 2 * ((k.1 - a0) / 2), _⟩) +
          e (w₁ ⟨a0 + 2 * ((k.1 - a0) / 2) + 1, _⟩) * ρ α = _
        rw [← h1]; dsimp only [ratio]; field_simp [hc2ne]
      obtain ⟨hx_eq, hy_eq⟩ := hcoeff_eq (e (w₁ k1)) (e (w₁ k2)) (ratio * e (w₂ k1)) (ratio * e (w₂ k2))
        (by rw [show e (w₁ k1) = ρ (w₁ k1).val from rfl, hσρ, hP1w])
        (by rw [show e (w₁ k2) = ρ (w₁ k2).val from rfl, hσρ, hP1w])
        (by rw [map_mul, hratio_fix, show e (w₂ k1) = ρ (w₂ k1).val from rfl, hσρ, hP2w])
        (by rw [map_mul, hratio_fix, show e (w₂ k2) = ρ (w₂ k2).val from rfl, hσρ, hP2w]) hmul_eq
      by_cases hev : (k.1 - a0) % 2 = 0
      · have hk1 : k = k1 := Fin.ext (by change k.1 = a0 + 2 * ((k.1 - a0) / 2); omega)
        rw [hk1]; exact hx_eq
      · have hk2 : k = k2 := Fin.ext (by change k.1 = a0 + 2 * ((k.1 - a0) / 2) + 1; omega)
        rw [hk2]; exact hy_eq
  obtain ⟨hpLen, cVec, hcVec, ⟨k0, hk0, hck0⟩, hcFix, hcNull⟩ :=
    rref_complete_dim_one ops hOps hMpos P hP0 hP1 hPadd hPneg hPmul hPinv
      rowsList hrowsP ⟨wB, hwB_ne, hwB_null⟩ hUniq
  have hpivEq : Z.foldl (fun acc z => insertRREF ops M acc (hermRow ops frob α a0 sp (coord z))) [] =
      rowsList.foldl (insertRREF ops M) [] := by simp [rowsList, List.foldl_map]
  set hMat := hMatOfVec ops frob α a0 sp cVec
  have hfind_lt2 : ∀ (i j : Fin a0), i.1 < j.1 →
      sp.findIdx (fun p => p.1 == i && p.2 == j) < sp.length := fun i j h =>
    List.findIdx_lt_length.2 ⟨(i, j), (strictPairs_mem a0 i j).2 h, by simp⟩
  have hhMat_eq : hMat = hMatOfVec ops frob α a0 sp (Array.ofFn fun k : Fin M => cVec.getD k.1 ops.zero) := by
    funext i j; simp only [hMat, hMatOfVec]
    split_ifs with h1 h2
    · exact (getD_ofFn (fun k : Fin M => cVec.getD k.1 ops.zero) ⟨i.1, by omega⟩ ops.zero).symm
    · have hlt := hfind_lt2 i j h2
      rw [getD_ofFn _ ⟨a0 + 2 * _, by omega⟩, getD_ofFn _ ⟨a0 + 2 * _ + 1, by omega⟩]
    · have hgt : j.1 < i.1 := lt_of_le_of_ne (Nat.le_of_not_lt h2) (Fin.val_ne_of_ne (Ne.symm (mt beq_iff_eq.2 h1)))
      have hlt := hfind_lt2 j i hgt
      rw [getD_ofFn _ ⟨a0 + 2 * _, by omega⟩, getD_ofFn _ ⟨a0 + 2 * _ + 1, by omega⟩]
  obtain ⟨hBa, hBs, hBsy, hBd, hBo, hBz⟩ := hHermOfW (fun k : Fin M => ⟨cVec.getD k.1 ops.zero⟩) (fun k => hcFix k.1 k.2)
  rw [← hhMat_eq] at hBa hBs hBsy hBd hBo hBz
  have hZ0 : ∀ z ∈ Z, evalHermMat ops frob a0 hMat (coord z) = ops.zero := fun z hz => by
    have h1 : hermFormOfMat σ ρ hMat (fun j => ρ (coord z j)) (fun j => ρ (coord z j)) = 0 := by
      rw [hBz z hz, hcNull _ (List.mem_map_of_mem hz), map_zero]
    exact congrArg FFCarrier.val (e.injective (by
      conv_lhs =>
        rw [show e ⟨evalHermMat ops frob a0 hMat (coord z)⟩ = e.toRingHom ⟨evalHermMat ops frob a0 hMat (coord z)⟩ from rfl,
          evalHermMat_eq ops frob e.toRingHom σ (map_zero e) (fun a b => map_add e ⟨a⟩ ⟨b⟩)
            (fun a b => map_mul e ⟨a⟩ ⟨b⟩) hσρ]
      rw [show e ⟨ops.zero⟩ = 0 from map_zero e]; exact h1))
  obtain ⟨c, hcfix, hc⟩ := hBuniq (hermFormOfMat σ ρ hMat) hBa hBs hBsy fun z hz => by
    rw [hBz z hz, hcNull _ (List.mem_map_of_mem hz), map_zero]
  have hcne : c ≠ 0 := fun hc0 => by
    have h0v : ∀ u v, hermFormOfMat σ ρ hMat u v = 0 := fun u v => by rw [hc u v, hc0, zero_mul]
    by_cases hk : k0 < a0
    · have hd := hBd ⟨k0, hk⟩; rw [h0v] at hd
      exact hck0 (congrArg FFCarrier.val (e.injective (hd.symm.trans (map_zero e).symm)))
    · have hidx_lt : (k0 - a0) / 2 < sp.length := by omega
      have ho := hBo ⟨(k0 - a0) / 2, hidx_lt⟩; rw [h0v] at ho
      have hfix1 : σ (e ⟨cVec.getD (a0 + 2 * ((k0 - a0) / 2)) ops.zero⟩) = e ⟨cVec.getD (a0 + 2 * ((k0 - a0) / 2)) ops.zero⟩ := by
        rw [hσρ, hcFix _ (by show _ < a0 + 2 * sp.length; omega)]
      have hfix2 : σ (e ⟨cVec.getD (a0 + 2 * ((k0 - a0) / 2) + 1) ops.zero⟩) = e ⟨cVec.getD (a0 + 2 * ((k0 - a0) / 2) + 1) ops.zero⟩ := by
        rw [hσρ, hcFix _ (by show _ < a0 + 2 * sp.length; omega)]
      have hσo := congrArg σ ho.symm; rw [map_zero, map_add, map_mul, hfix1, hfix2] at hσo
      have hy0 : e ⟨cVec.getD (a0 + 2 * ((k0 - a0) / 2) + 1) ops.zero⟩ = 0 :=
        (mul_eq_zero.1 (by linear_combination ho.symm - hσo : _ * (ρ α - σ (ρ α)) = 0)).resolve_right hα_diff
      have hx0 : e ⟨cVec.getD (a0 + 2 * ((k0 - a0) / 2)) ops.zero⟩ = 0 := by linear_combination ho.symm - hy0 * ρ α
      by_cases hev : (k0 - a0) % 2 = 0
      · rw [show a0 + 2 * ((k0 - a0) / 2) = k0 by omega] at hx0
        exact hck0 (congrArg FFCarrier.val (e.injective (hx0.trans (map_zero e).symm)))
      · rw [show a0 + 2 * ((k0 - a0) / 2) + 1 = k0 by omega] at hy0
        exact hck0 (congrArg FFCarrier.val (e.injective (hy0.trans (map_zero e).symm)))
  have hrank : matRank ops a0 (hermRows a0 hMat) = a0 := (matRank_full_iff ops hOps _).2 fun w hw => by
    have hB0 : ∀ i : Fin a0, B (Pi.single i 1) (fun j => e (w j)) = 0 := fun i => by
      have hrow := congrArg e (hw _ (List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩))
      rw [map_zero, map_sum] at hrow
      have hBw0 : hermFormOfMat σ ρ hMat (Pi.single i 1) (fun j => e (w j)) = 0 := by
        have hsum : hermFormOfMat σ ρ hMat (Pi.single i 1) (fun j => e (w j)) =
            ∑ j : Fin a0, ρ (hMat i j) * e (w j) := by
          simp only [hermFormOfMat]
          rw [Finset.sum_eq_single i (fun a _ hai => Finset.sum_eq_zero fun b _ => by simp [hai])
            (fun h => absurd (Finset.mem_univ _) h)]
          exact Finset.sum_congr rfl fun j _ => by simp
        rw [hsum, ← hrow]; exact Finset.sum_congr rfl fun j _ => by rw [getD_ofFn, map_mul]
      rw [hc] at hBw0; exact (mul_eq_zero.1 hBw0).resolve_left hcne
    have hall : ∀ v, B (fun j => e (w j)) v = 0 := fun v => by
      rw [hB.2.2.1]; apply (map_eq_zero_iff σ σ.injective).2
      have hv : v = ∑ i : Fin a0, v i • (Pi.single i 1 : Fin a0 → GaloisField p fDeg) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      have h1 : B (∑ i : Fin a0, v i • (Pi.single i 1 : Fin a0 → GaloisField p fDeg)) (fun j => e (w j)) =
          ∑ i : Fin a0, σ (v i) * B (Pi.single i 1) (fun j => e (w j)) := by
        have hBlSum : ∀ (s : Finset (Fin a0)),
            B (∑ i ∈ s, v i • (Pi.single i 1 : Fin a0 → GaloisField p fDeg)) (fun j => e (w j)) =
            ∑ i ∈ s, σ (v i) * B (Pi.single i 1) (fun j => e (w j)) := fun s => by
          induction s using Finset.induction_on with
          | empty => simp [hermitian_zero_left hB]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, hermitian_add_left hB, hermitian_smul_left hB, ih, Finset.sum_insert ha]
        exact hBlSum Finset.univ
      rw [hv, h1]
      exact Finset.sum_eq_zero fun i _ => by rw [hB0 i, mul_zero]
    have hw0 := hB.2.2.2 _ hall
    funext j; exact e.injective ((congrFun hw0 j).trans (map_zero e).symm)
  refine ⟨hMat, ?_⟩
  unfold solveUnitaryForm?; rw [hfind]; dsimp only
  have hlen_ne : ¬((List.foldl (insertRREF ops M) [] rowsList).length != M - 1) = true := by
    simp only [bne_iff_ne, not_not]; exact hpLen
  have hnz_ok : ¬(!(List.range M).any fun k => cVec.getD k ops.zero != ops.zero) = true := by
    simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, bne_iff_ne, not_not, not_forall]
    exact ⟨k0, hk0, hck0⟩
  have hfix_ok : ¬(!(List.range M).all fun k => frob (cVec.getD k ops.zero) == cVec.getD k ops.zero) = true := by
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_range, beq_iff_eq]
    exact hcFix
  have hz_ok : ¬(Z.any fun z => evalHermMat ops frob a0 hMat (coord z) != ops.zero) = true := by
    simp only [List.any_eq_true, bne_iff_ne, not_exists, not_and, not_not]
    exact hZ0
  have hrk_ok : ¬(matRank ops a0 (hermRows a0 hMat) != a0) = true := by
    simp only [bne_iff_ne, not_not]; exact hrank
  rw [ite_eq_right (fun h => by have := beq_iff_eq.1 h; omega), hpivEq,
    ite_eq_right hlen_ne, hcVec]
  dsimp only
  rw [ite_eq_right hnz_ok, ite_eq_right hfix_ok, ite_eq_right hz_ok, ite_eq_right hrk_ok]

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

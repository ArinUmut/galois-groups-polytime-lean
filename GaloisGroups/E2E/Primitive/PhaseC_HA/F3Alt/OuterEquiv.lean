import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterSLP
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcVAlg
import GaloisGroups.E2E.Primitive.SymPolyNF

set_option autoImplicit false

/-!
# `F3.alt` Outer Equivariance & Parameter Search (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterEquiv`)

Equivariance of `etaSExpr`, `deltaASExpr`, `sigSExpr`, `outerSLPE`, `v_trans_symPolyNFSpec`,
`findParams_complete`, and `outerQuotientHom_spec` used by `OuterCert.lean`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section OuterEquivProofs

private lemma list_prod_map_perm {α : Type*} {l₁ l₂ : List α} (f : α → ℂ)
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) :
    (l₁.map f).prod = (l₂.map f).prod :=
  ((List.perm_ext_iff_of_nodup h1 h2).2 hmem).map f |>.prod_eq

private lemma eval_toSLP_relabel {n : ℕ} {f : ℤ[X]} (hn : f.natDegree = n) (ℓ : Labelling f)
    (E : SExpr f.natDegree) (π : Perm (Fin f.natDegree)) :
    slpVal ℓ (E.toSLP.relabel π) = E.eval (fun k => (ℓ (π k) : ℂ)) := by
  rw [slpVal_relabel, SExpr.eval_toSLP]

private lemma slpVal_var_gate {f : ℤ[X]} (ℓ : Labelling f) (i : Fin f.natDegree) :
    slpVal ℓ (SLP.mk [.var i]) = (ℓ i : ℂ) := by
  simp [slpVal, SLP.eval, SLP.values, slpScan, SLPGate.eval]

private lemma slp_size_relabel {n : ℕ} (Q : SLP n) (π : Perm (Fin n)) :
    (Q.relabel π).size = Q.size := by
  cases Q with
  | mk gs =>
    simp only [SLP.relabel, SLP.size, List.length_map, List.map_map]
    congr 1; congr 1
    refine List.map_congr_left fun g _ => by cases g <;> rfl

private lemma slp_deg_relabel {n : ℕ} (Q : SLP n) (π : Perm (Fin n)) :
    (Q.relabel π).deg = Q.deg := by
  cases Q with
  | mk gs =>
    unfold SLP.deg SLP.degs SLP.relabel; dsimp only
    suffices ∀ (es : List ℕ) (l : List (SLPGate n)),
        slpScan (fun es g => g.deg es) (l.map (SLPGate.relabel π)) es =
        slpScan (fun es g => g.deg es) l es by
      rw [this]
    intro es l
    induction l generalizing es with
    | nil => rfl
    | cons g rest ih =>
      simp only [List.map_cons, slpScan_cons]
      have hg : (g.relabel π).deg es = g.deg es := by cases g <;> rfl
      rw [hg]; exact ih _

lemma slpΔ_relabel {n : ℕ} (Q : SLP n) (π : Perm (Fin n)) :
    slpΔ (Q.relabel π) = slpΔ Q := by
  unfold slpΔ; rw [slp_size_relabel, slp_deg_relabel]

lemma slpMeasure_relabel {n : ℕ} (Q : SLP n) (π : Perm (Fin n)) :
    slpMeasure (Q.relabel π) = slpMeasure Q := by
  unfold slpMeasure; rw [slp_size_relabel, slp_deg_relabel]

/-- Matrix-vector product over `ZMod p`. -/
def matVecZMod (p b : ℕ) (T : Fin b → Fin b → ZMod p) (w : Fin b → ZMod p) : Fin b → ZMod p :=
  fun i => ∑ j : Fin b, T i j * w j

private lemma matVecZMod_apply_col {p b : ℕ} (T T' : Fin b → Fin b → ZMod p) (k : Fin b) :
    matVecZMod p b T (fun j => T' j k) = fun i => matMulZMod p b T T' i k := rfl

private lemma conjPermVia_apply_of_bij {n m : ℕ} {φ : Fin n → Fin m} {φ_inv : Fin m → Fin n}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (π : Perm (Fin m)) (u : Fin n) :
    conjPermVia φ φ_inv π u = φ_inv (π (φ u)) := by
  unfold conjPermVia
  exact permOfTables_apply (fun w => by simp [hbij1, hbij2]) (fun w => by simp [hbij1, hbij2]) u

private lemma tensorActVec_zero {p c b : ℕ} [Fact p.Prime] (hc : 3 ≤ c)
    (σ : Perm (Fin c)) (T : Fin b → Fin b → ZMod p) :
    tensorActVec p c b σ T 0 = 0 := by
  have h := tensorActVec_add (p := p) (c := c) (b := b) hc σ T 0 0
  rw [add_zero] at h
  exact add_left_cancel (show tensorActVec p c b σ T 0 + tensorActVec p c b σ T 0 =
    tensorActVec p c b σ T 0 + 0 by rw [add_zero]; exact h.symm)

private lemma coeff_finset_sum {α : Type*} (s : Finset α) (g : α → ℂ[X]) (k : ℕ) :
    (∑ a ∈ s, g a).coeff k = ∑ a ∈ s, (g a).coeff k := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => simp [Finset.sum_cons, Polynomial.coeff_add, ih]

lemma isIdMatZMod_eq_idMat {p b : ℕ} {A : Fin b → Fin b → ZMod p}
    (h : isIdMatZMod p b A = true) : A = idMatZMod p b := by
  funext i j
  simpa [idMatZMod] using List.all_eq_true.1 (List.all_eq_true.1 h i (List.mem_finRange i)) j (List.mem_finRange j)

lemma matMulZMod_assoc {p b : ℕ} (A B C : Fin b → Fin b → ZMod p) :
    matMulZMod p b (matMulZMod p b A B) C = matMulZMod p b A (matMulZMod p b B C) := by
  funext i j; simp only [matMulZMod, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma matMulZMod_id_left {p b : ℕ} (A : Fin b → Fin b → ZMod p) :
    matMulZMod p b (idMatZMod p b) A = A := by
  funext i j; simp only [matMulZMod, idMatZMod]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [Ne.symm hki]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma matMulZMod_id_right {p b : ℕ} (A : Fin b → Fin b → ZMod p) :
    matMulZMod p b A (idMatZMod p b) = A := by
  funext i j; simp only [matMulZMod, idMatZMod]
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

lemma isIdMatZMod_idMat (p b : ℕ) :
    isIdMatZMod p b (idMatZMod p b) = true := by
  simp [isIdMatZMod, idMatZMod]

lemma isIdMatZMod_mul_inv {p b : ℕ} {T₁ T₁' T₂ T₂' : Fin b → Fin b → ZMod p}
    (h1 : isIdMatZMod p b (matMulZMod p b T₁ T₁') = true)
    (h2 : isIdMatZMod p b (matMulZMod p b T₂ T₂') = true) :
    isIdMatZMod p b (matMulZMod p b (matMulZMod p b T₁ T₂) (matMulZMod p b T₂' T₁')) = true := by
  rw [matMulZMod_assoc, ← matMulZMod_assoc T₂, isIdMatZMod_eq_idMat h2, matMulZMod_id_left,
    isIdMatZMod_eq_idMat h1]
  exact isIdMatZMod_idMat p b

private lemma etaSExpr_relabel {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p)
    (hT1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
    (hT2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true)
    (d₀ : ℤ) (i : Fin c) :
    let π := conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)
    slpVal ℓ ((etaSExpr p c b hp φ_inv d₀ i).toSLP.relabel π) =
      slpVal ℓ (etaSExpr p c b hp φ_inv d₀ (σ i)).toSLP := by
  intro π
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  have hπ_vec : ∀ v : Fin m → ZMod p, π (φ_inv (e v)) = φ_inv (e (tensorActVec p c b σ T v)) := fun v => by
    rw [conjPermVia_apply_of_bij hbij1 hbij2, hbij2]
    have ha := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 v
    simp only [finCongr_refl, Equiv.refl_apply] at ha
    rw [ha]
  rw [eval_toSLP_relabel rfl, slpVal, SExpr.eval_toSLP]
  simp only [etaSExpr, SExpr.eval_prodE, List.map_map, Function.comp_def, SExpr.eval]
  obtain ⟨hst_nd, _, _, hst_img⟩ := starVecs_spec (p := p) (c := c) (b := b) hp (by omega) hb
  have hact_inj : Function.Injective (tensorActVec p c b σ T) := fun u₁ u₂ heq => by
    have hinv : ∀ u, tensorActVec p c b σ⁻¹ Tinv (tensorActVec p c b σ T u) = u := fun u => by
      rw [← tensorActVec_mul (by omega) hb, inv_mul_cancel, isIdMatZMod_eq_idMat hT2]
      exact tensorActVec_one (by omega) hb u
    rw [← hinv u₁, ← hinv u₂, heq]
  have h1 : ((starVecs p c b hp i).map fun v => (d₀ : ℂ) - ℓ (π (φ_inv (e v)))).prod =
      (((starVecs p c b hp i).map (tensorActVec p c b σ T)).map fun v => (d₀ : ℂ) - ℓ (φ_inv (e v))).prod := by
    rw [List.map_map]; congr 1; refine List.map_congr_left fun v _ => by simp [hπ_vec]
  change ((starVecs p c b hp i).map fun v => (d₀ : ℂ) - ℓ (π (φ_inv (e v)))).prod =
    ((starVecs p c b hp (σ i)).map fun v => (d₀ : ℂ) - ℓ (φ_inv (e v))).prod
  rw [h1]
  exact list_prod_map_perm _ ((hst_nd i).map hact_inj) (hst_nd (σ i)) fun v => by
    rw [List.mem_map, hst_img σ T Tinv hT1 hT2 i v]
    exact ⟨fun ⟨u, hu, heq⟩ => ⟨u, hu, heq.symm⟩, fun ⟨u, hu, heq⟩ => ⟨u, hu, heq.symm⟩⟩

private lemma deltaASExpr_relabel {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p)
    (hT1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
    (hT2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true)
    (d₀ : ℤ) :
    let π := conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)
    slpVal ℓ ((deltaASExpr p c b hp φ_inv d₀).toSLP.relabel π) =
      (Perm.sign σ : ℂ) * slpVal ℓ (deltaASExpr p c b hp φ_inv d₀).toSLP := by
  intro π
  rw [eval_toSLP_relabel rfl, slpVal, SExpr.eval_toSLP]
  simp only [deltaASExpr, SExpr.eval_prodE, List.map_flatMap, List.map_map, Function.comp_def, SExpr.eval]
  have heta : ∀ i : Fin c, (etaSExpr p c b hp φ_inv d₀ i).eval (fun k => (ℓ (π k) : ℂ)) =
      (etaSExpr p c b hp φ_inv d₀ (σ i)).eval (fun k => (ℓ k : ℂ)) := fun i => by
    have h := etaSExpr_relabel (ℓ := ℓ) hp hc hb hbij1 hbij2 σ T Tinv hT1 hT2 d₀ i
    dsimp only at h
    rw [eval_toSLP_relabel rfl, slpVal, SExpr.eval_toSLP] at h
    exact h
  simp only [heta]
  exact prod_lt_sub_perm σ fun i => (etaSExpr p c b hp φ_inv d₀ i).eval (fun k => (ℓ k : ℂ))

private lemma sigSExpr_relabel {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p)
    (hT1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
    (hT2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true)
    (d₁ : ℤ) (w : Fin b → ZMod p) :
    let π := conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)
    slpVal ℓ ((sigSExpr p c b hp φ_inv d₁ w).toSLP.relabel π) =
      slpVal ℓ (sigSExpr p c b hp φ_inv d₁ (matVecZMod p b T w)).toSLP := by
  intro π
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  have hπ_vec : ∀ v : Fin m → ZMod p, π (φ_inv (e v)) = φ_inv (e (tensorActVec p c b σ T v)) := fun v => by
    rw [conjPermVia_apply_of_bij hbij1 hbij2, hbij2]
    have ha := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 v
    simp only [finCongr_refl, Equiv.refl_apply] at ha
    rw [ha]
  rw [eval_toSLP_relabel rfl, slpVal, SExpr.eval_toSLP]
  simp only [sigSExpr, SExpr.eval_prodE, List.map_map, Function.comp_def, SExpr.eval]
  obtain ⟨hnd, _, _, hinv, _⟩ := asymOrbitA_spec (p := p) (c := c) hc
  have hpa_inj : Function.Injective (permActA p c σ) := fun u₁ u₂ heq => by
    have h1 : permActA p c σ⁻¹ (permActA p c σ u₁) = permActA p c σ⁻¹ (permActA p c σ u₂) := congrArg _ heq
    rwa [← permActA_mul (by omega), inv_mul_cancel, permActA_one (by omega),
      ← permActA_mul (by omega), inv_mul_cancel, permActA_one (by omega)] at h1
  have hten_eq : ∀ u : Fin (altDim p c) → ZMod p,
      tensorActVec p c b σ T (tensorVec p (altDim p c) b u w) =
        tensorVec p (altDim p c) b (permActA p c σ u) (matVecZMod p b T w) := fun u =>
    tensorActVec_tensorVec (by omega) hb σ T u w
  have h1 : ((asymOrbitA p c).map fun u => (d₁ : ℂ) - ℓ (π (φ_inv (e (tensorVec p (altDim p c) b u w))))).prod =
      (((asymOrbitA p c).map (permActA p c σ)).map fun u =>
        (d₁ : ℂ) - ℓ (φ_inv (e (tensorVec p (altDim p c) b u (matVecZMod p b T w))))).prod := by
    rw [List.map_map]; congr 1
    refine List.map_congr_left fun u _ => by simp [hπ_vec, hten_eq]
  change ((asymOrbitA p c).map fun u => (d₁ : ℂ) - ℓ (π (φ_inv (e (tensorVec p (altDim p c) b u w))))).prod =
    ((asymOrbitA p c).map fun u => (d₁ : ℂ) - ℓ (φ_inv (e (tensorVec p (altDim p c) b u (matVecZMod p b T w))))).prod
  rw [h1]
  exact list_prod_map_perm _ (hnd.map hpa_inj) hnd fun u => by
    rw [List.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact (hinv σ v).1 hv
    · intro hu
      refine ⟨permActA p c σ⁻¹ u, (hinv σ⁻¹ u).1 hu, ?_⟩
      rw [← permActA_mul (by omega), mul_inv_cancel, permActA_one (by omega)]

private lemma outerSLPE_relabel {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p)
    (hT1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
    (hT2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true)
    (d₀ d₁ lam : ℤ) (ε : Bool) (T' : Fin b → Fin b → ZMod p) :
    let π := conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)
    slpVal ℓ ((outerSLPE p c b hp φ_inv d₀ d₁ lam ε T').toSLP.relabel π) =
      slpVal ℓ (outerSLPE p c b hp φ_inv d₀ d₁ lam (xor ε (decide (Perm.sign σ = -1)))
        (matMulZMod p b T T')).toSLP := by
  intro π
  rw [eval_toSLP_relabel rfl, slpVal, SExpr.eval_toSLP]
  simp only [outerSLPE, SExpr.eval, SExpr.eval_sumE, List.map_map, Function.comp_def]
  have hdel : (deltaASExpr p c b hp φ_inv d₀).eval (fun k => (ℓ (π k) : ℂ)) =
      (Perm.sign σ : ℂ) * (deltaASExpr p c b hp φ_inv d₀).eval (fun k => (ℓ k : ℂ)) := by
    have h := deltaASExpr_relabel (ℓ := ℓ) hp hc hb hbij1 hbij2 σ T Tinv hT1 hT2 d₀
    dsimp only at h
    rw [eval_toSLP_relabel rfl, slpVal, SExpr.eval_toSLP] at h
    exact h
  have hsig : ∀ k : Fin b,
      (sigSExpr p c b hp φ_inv d₁ (fun j => T' j k)).eval (fun r => (ℓ (π r) : ℂ)) =
        (sigSExpr p c b hp φ_inv d₁ (fun j => matMulZMod p b T T' j k)).eval (fun r => (ℓ r : ℂ)) := fun k => by
    have h := sigSExpr_relabel (ℓ := ℓ) hp hc hb hbij1 hbij2 σ T Tinv hT1 hT2 d₁ (fun j => T' j k)
    dsimp only at h
    rw [eval_toSLP_relabel rfl, slpVal, SExpr.eval_toSLP, matVecZMod_apply_col] at h
    exact h
  have hsgn : (if ε then (-1 : ℂ) else 1) * (Perm.sign σ : ℂ) =
      if xor ε (decide (Perm.sign σ = -1)) then (-1 : ℂ) else 1 := by
    rcases Int.units_eq_one_or (Perm.sign σ) with hs | hs <;> cases ε <;> simp [hs]
  have hev_sgn : ∀ b' : Bool, (if b' then (SExpr.const (-1) : SExpr f.natDegree) else .const 1).eval
      (fun k => (ℓ (π k) : ℂ)) = if b' then (-1 : ℂ) else 1 := fun b' => by cases b' <;> simp [SExpr.eval]
  have hev_sgn' : ∀ b' : Bool, (if b' then (SExpr.const (-1) : SExpr f.natDegree) else .const 1).eval
      (fun k => (ℓ k : ℂ)) = if b' then (-1 : ℂ) else 1 := fun b' => by cases b' <;> simp [SExpr.eval]
  rw [hev_sgn, hev_sgn', hdel, ← mul_assoc, hsgn]
  congr 1; congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [hsig k]

/-- Build `SymPolyNFSpec` for ANY `G₀`-invariant list of SLPs `E0` by translating with `V ≤ GalLab f ℓ`. -/
lemma v_trans_symPolyNFSpec {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    (hn : f.natDegree = p ^ (altDim p c * b))
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ)
    (E0 : List (SLP f.natDegree))
    (hE0_G0 : ∀ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      (E0.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) = (E0.map (slpVal ℓ) : Multiset ℂ)) :
    let m := altDim p c * b
    let conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)) :=
      (List.finRange (p ^ m)).map fun idx =>
        let x := finToZvec p m hp idx
        let τx := conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl x)
        (SLP.mk [.var (φ_inv idx)], if idx.1 = 0 then E0 else E0.map (·.relabel τx))
    SymPolyNFSpec f a ℓ K₀ conjPairs := by
  intro m conjPairs
  let e := zvecEquivFin p m hp
  have hφinv_inj : Function.Injective φ_inv := Function.LeftInverse.injective hbij2
  have hφinv0 : φ_inv ⟨0, Nat.pow_pos (by omega)⟩ = ⟨0, hpos⟩ := by
    have h0 : e 0 = ⟨0, Nat.pow_pos (by omega)⟩ := zvecToFin_zero p m hp
    rw [← h0, ← hφ0, hbij1]
  have hτ_apply : ∀ (x : Fin m → ZMod p) (u : Fin f.natDegree),
      conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl x) u = φ_inv (e (x + e.symm (φ u))) := fun x u => by
    rw [conjPermVia_apply_of_bij hbij1 hbij2]
    have ht := modelTransPerm_apply p m (p ^ m) hp rfl x (e.symm (φ u))
    simp only [finCongr_refl, Equiv.refl_apply] at ht
    have hφu : φ u = e (e.symm (φ u)) := (e.apply_symm_apply (φ u)).symm
    conv_lhs => rw [hφu]
    rw [ht]
  have hlen : conjPairs.length = K₀.μ.natDegree := by
    rw [hK₀_μ]; simp only [conjPairs, List.length_map, List.length_finRange]; exact hn.symm
  have hhead : conjPairs.head? = some (SLP.mk [.var (φ_inv ⟨0, Nat.pow_pos (by omega)⟩)], E0) := by
    have hfr : (List.finRange (p ^ m)).head? = some ⟨0, Nat.pow_pos (by omega)⟩ := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp; exact Nat.pow_pos (by omega))]; simp
    simp [conjPairs, List.head?_map, hfr]
  have hhead_mem : (SLP.mk [.var (φ_inv ⟨0, Nat.pow_pos (by omega)⟩)], E0) ∈ conjPairs := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hhead
    rw [ht]; exact List.mem_cons_self
  refine ⟨hg, hK₀_valid, hlen, (SLP.mk [.var (φ_inv ⟨0, Nat.pow_pos (by omega)⟩)], E0),
    hhead_mem, hhead, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [slpVal_var_gate, hφinv0, hK₀_gen]
  · intro π hπ hfix
    have hπ0 : π ⟨0, hpos⟩ = ⟨0, hpos⟩ := by
      have hrel : (SLP.mk [.var (φ_inv ⟨0, Nat.pow_pos (by omega)⟩)]).relabel π =
          SLP.mk [.var (π (φ_inv ⟨0, Nat.pow_pos (by omega)⟩))] := rfl
      rw [hrel, slpVal_var_gate, hφinv0, hK₀_gen] at hfix
      exact ℓ.injective (Subtype.ext hfix)
    exact hE0_G0 π hπ hπ0
  · intro pr hpr
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hpr
    split_ifs <;> simp
  · rw [List.map_map]
    refine List.Nodup.map (fun idx₁ idx₂ heq => ?_) (List.nodup_finRange (p ^ m))
    simp only [Function.comp_apply, slpVal_var_gate] at heq
    exact hφinv_inj (ℓ.injective (Subtype.ext heq))
  · intro pr hpr
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hpr
    rw [hK₀_μ, slpVal_var_gate]; exact (ℓ (φ_inv idx)).2
  · intro pr hpr
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hpr
    let x := finToZvec p m hp idx
    let τx := conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl x)
    refine ⟨τx, hV x, ?_, ?_⟩
    · have hrel : (SLP.mk [.var (φ_inv ⟨0, Nat.pow_pos (by omega)⟩)]).relabel τx =
          SLP.mk [.var (τx (φ_inv ⟨0, Nat.pow_pos (by omega)⟩))] := rfl
      rw [hrel, slpVal_var_gate, slpVal_var_gate, hτ_apply, hφinv0, hφ0, e.symm_apply_apply, add_zero]
      have hx : e x = idx := zvecToFin_finToZvec p m hp idx
      rw [hx]
    · split_ifs with h0
      · have hidx0 : idx = ⟨0, Nat.pow_pos (by omega)⟩ := Fin.ext h0
        have hx0 : x = 0 := by
          dsimp only [x]; rw [hidx0, ← zvecToFin_zero p m hp]; exact finToZvec_zvecToFin p m hp 0
        have hτ1 : τx = 1 := Equiv.ext fun u => by
          rw [hτ_apply, hx0, zero_add, e.apply_symm_apply, hbij1]; rfl
        have hrel1 : ∀ Q : SLP f.natDegree, slpVal ℓ (Q.relabel τx) = slpVal ℓ Q := fun Q => by
          rw [hτ1, slpVal_relabel, slpVal]; rfl
        simp [hrel1]
      · rw [List.map_map]; rfl

/-- Reusable completeness lemma for `checkSLPsDistinctP` on any `G₀`-invariant SLP list `E0`. -/
private lemma checkSLPsDistinctP_complete_of_G0 {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p)
    (hn : f.natDegree = p ^ (altDim p c * b))
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ)
    (E0 : List (SLP f.natDegree)) (M_conj : ℕ) (hM : f.natDegree * E0.length ≤ M_conj)
    (hE0_G0 : ∀ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      (E0.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) = (E0.map (slpVal ℓ) : Multiset ℂ))
    (hinj : Function.Injective fun i : Fin E0.length => slpVal ℓ (E0[i.1]'i.2)) :
    (checkSLPsDistinctP f a (slpSepK f E0 M_conj) E0).run O = true := by
  classical
  let m := altDim p c * b
  let conjPairs : List (SLP f.natDegree × List (SLP f.natDegree)) :=
    (List.finRange (p ^ m)).map fun idx =>
      let x := finToZvec p m hp idx
      let τx := conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl x)
      (SLP.mk [.var (φ_inv idx)], if idx.1 = 0 then E0 else E0.map (·.relabel τx))
  have hspec := v_trans_symPolyNFSpec hg hK₀_valid hK₀_μ hp hn hbij1 hbij2 hpos hK₀_gen hφ0 hV E0 hE0_G0
  set R_all : Finset ℂ := ((conjPairs.flatMap Prod.snd).map (slpVal ℓ)).toFinset
  have hcc : ConjClosed R_all := symPolyNF_roots_conjClosed hspec
  have hint : ∀ x ∈ R_all, IsIntegral ℤ x := fun x hx => by
    obtain ⟨Q, _, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    exact slpVal_isIntegral hg.1 ℓ Q
  have hbnd : ∀ x ∈ R_all, ‖x‖ ≤ 2 ^ (((E0.map slpΔ).sum + 1) * (polySize f + 2)) := fun x hx => by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    obtain ⟨pr, hpr, hQp⟩ := List.mem_flatMap.1 hQ
    obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hpr
    have hΔQ : slpΔ Q ≤ (E0.map slpΔ).sum + 1 := by
      dsimp only at hQp
      split_ifs at hQp with h0
      · have hle : slpΔ Q ≤ (E0.map slpΔ).sum := List.le_sum_of_mem (List.mem_map.2 ⟨Q, hQp, rfl⟩)
        omega
      · obtain ⟨Q₀, hQ₀, rfl⟩ := List.mem_map.1 hQp
        rw [slpΔ_relabel]
        have hle : slpΔ Q₀ ≤ (E0.map slpΔ).sum := List.le_sum_of_mem (List.mem_map.2 ⟨Q₀, hQ₀, rfl⟩)
        omega
    have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ polySize f := fun k => norm_root_le hg.1 (ℓ k).2
    exact (slp_val_le Q (fun k => (ℓ k : ℂ)) hroot).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔQ))
  have hcard : R_all.card ≤ M_conj := by
    calc R_all.card ≤ ((conjPairs.flatMap Prod.snd).map (slpVal ℓ)).length := List.toFinset_card_le _
      _ = (conjPairs.flatMap Prod.snd).length := List.length_map _
      _ = (conjPairs.map fun pr => pr.2.length).sum := List.length_flatMap
      _ = conjPairs.length * E0.length := by
          have hmap : conjPairs.map (fun pr => pr.2.length) = List.replicate conjPairs.length E0.length := by
            apply List.eq_replicate_iff.2 ⟨by simp, fun k hk => ?_⟩
            obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hk
            obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hpr
            split_ifs <;> simp
          rw [hmap, List.sum_replicate, smul_eq_mul]
      _ = p ^ m * E0.length := by simp [conjPairs]
      _ = f.natDegree * E0.length := congrArg (· * E0.length) hn.symm
      _ ≤ M_conj := hM
  have hmem : ∀ Q ∈ E0, slpVal ℓ Q ∈ R_all := fun Q hQ => by
    rw [List.mem_toFinset, List.mem_map]
    refine ⟨Q, List.mem_flatMap.2 ⟨(SLP.mk [.var (φ_inv ⟨0, Nat.pow_pos (by omega)⟩)], E0), ?_, hQ⟩, rfl⟩
    exact List.mem_map.2 ⟨⟨0, Nat.pow_pos (by omega)⟩, List.mem_finRange _, by simp⟩
  exact checkSLPsDistinctP_complete hO hg E0 M_conj R_all hcc hint hbnd hcard hmem hinj

/-! ### Section 3: Existence of distinct `d₀`, `d₁`, `lam` (`findD0P`, `findD1P`, `findLambdaP` completeness) -/

/-- Helper: given polynomials `P : Fin N → ℂ[X]` pairwise distinct of degree `≤ D`, there exists
`k ≤ N^2 * D` where `P i` evaluated at `k` are pairwise distinct. -/
private lemma exists_nat_distinct_eval {N D : ℕ} (P : Fin N → ℂ[X])
    (hdeg : ∀ i, (P i).natDegree ≤ D) (hne : ∀ i j : Fin N, i ≠ j → P i ≠ P j) :
    ∃ k : ℕ, k ≤ N ^ 2 * D ∧ Function.Injective fun i : Fin N => (P i).eval (k : ℂ) := by
  classical
  let pairs : Finset (Fin N × Fin N) := Finset.univ.filter fun pr => pr.1 < pr.2
  let Q : ℂ[X] := ∏ pr ∈ pairs, (P pr.1 - P pr.2)
  have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun pr hpr =>
    sub_ne_zero.2 (hne pr.1 pr.2 (ne_of_lt (Finset.mem_filter.1 hpr).2))
  have hQ_deg : Q.natDegree ≤ N ^ 2 * D := by
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hcard : pairs.card ≤ N ^ 2 := by
      calc pairs.card ≤ (Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
        _ = N ^ 2 := by simp [pow_two]
    calc ∑ pr ∈ pairs, (P pr.1 - P pr.2).natDegree
        ≤ ∑ _pr ∈ pairs, D := Finset.sum_le_sum fun pr _ =>
            (Polynomial.natDegree_sub_le _ _).trans (max_le (hdeg pr.1) (hdeg pr.2))
      _ = pairs.card * D := by simp
      _ ≤ N ^ 2 * D := Nat.mul_le_mul_right D hcard
  obtain ⟨k, hk_le, hk_ev⟩ := exists_nat_le_eval_ne_zero hQ_ne hQ_deg
  refine ⟨k, hk_le, fun i j hij => ?_⟩
  by_contra hne_ij
  rcases lt_or_gt_of_ne hne_ij with hlt | hgt
  · apply hk_ev; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), hlt⟩)
      (by simp [hij])
  · apply hk_ev; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (j, i), hgt⟩)
      (by simp [hij])

private lemma list_prod_X_sub_C_eval {α : Type*} (l : List α) (g : α → ℂ) (z : ℂ) :
    (l.map fun x => X - C (g x)).prod.eval z = (l.map fun x => z - g x).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private lemma list_prod_X_sub_C_deg {α : Type*} (l : List α) (g : α → ℂ) :
    (l.map fun x => X - C (g x)).prod.natDegree ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    exact (Polynomial.natDegree_mul_le).trans (by
      have h1 : (X - C (g a)).natDegree ≤ 1 := by simp [Polynomial.natDegree_X_sub_C]
      omega)

private lemma g0_lin_of_lin {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpos : 0 < f.natDegree)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    {π : Perm (Fin f.natDegree)} (hπ : π ∈ GalLab f ℓ) (hπ0 : π ⟨0, hpos⟩ = ⟨0, hpos⟩) :
    ∃ (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      π = conjPermVia φ φ_inv (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) := by
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  obtain ⟨v₀, σ, T, Tinv, hT1, hT2, rfl⟩ := hG_lin π hπ
  have hv0 : v₀ = 0 := by
    have h1 : conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v₀ *
        modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) ⟨0, hpos⟩ = φ_inv (e v₀) := by
      rw [conjPermVia_apply_of_bij hbij1 hbij2, hφ0, Equiv.Perm.mul_apply]
      have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 0
      have ht0 : tensorActVec p c b σ T 0 = 0 := tensorActVec_zero (by omega) σ T
      simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl
      rw [hl]
      have htr := modelTransPerm_apply p m (p ^ m) hp rfl v₀ 0
      simp only [finCongr_refl, Equiv.refl_apply, add_zero] at htr
      rw [htr]
    rw [h1] at hπ0
    have := congrArg φ hπ0; rw [hbij2, hφ0] at this
    exact e.injective this
  subst hv0
  exact ⟨σ, T, Tinv, hT1, hT2, by rw [modelTransPerm_zero, one_mul]⟩

private lemma findD0P_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hok : acvParamsOk p c b = true)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ) :
    ∃ d₀, (findD0P f a p c b hp φ_inv).run O = some d₀ := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  have hφinv_inj : Function.Injective φ_inv := Function.LeftInverse.injective hbij2
  obtain ⟨_, hpb_lt, _, _, _, _⟩ := acvParamsOk_bounds hp hc hb hn hok
  obtain ⟨_, hst_len, hst_diff, _⟩ := starVecs_spec (p := p) (c := c) (b := b) hp (by omega) hb
  let Pη : Fin c → ℂ[X] := fun i => ((starVecs p c b hp i).map fun v => X - C (ℓ (φ_inv (e v)) : ℂ)).prod
  have hPη_deg : ∀ i, (Pη i).natDegree ≤ c ^ 2 := fun i =>
    (list_prod_X_sub_C_deg _ _).trans ((hst_len i).trans (by nlinarith))
  have hPη_ne : ∀ i j : Fin c, i ≠ j → Pη i ≠ Pη j := fun i j hij heq => by
    obtain ⟨v, hvi, hvj⟩ := hst_diff i j hij
    have h1 : (Pη i).eval (ℓ (φ_inv (e v)) : ℂ) = 0 := by
      rw [list_prod_X_sub_C_eval]; exact List.prod_eq_zero (List.mem_map.2 ⟨v, hvi, sub_self _⟩)
    have h2 : (Pη j).eval (ℓ (φ_inv (e v)) : ℂ) ≠ 0 := by
      rw [list_prod_X_sub_C_eval]
      intro hz; obtain ⟨u, huj, hu⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 hz)
      have hvu : v = u := e.injective (hφinv_inj (ℓ.injective (Subtype.ext (sub_eq_zero.1 hu))))
      subst hvu; exact hvj huj
    exact h2 (by rw [← heq]; exact h1)
  obtain ⟨k0, hk0_le, hk0_inj⟩ := exists_nat_distinct_eval Pη hPη_deg hPη_ne
  have hk0_lt : k0 < c ^ 4 + 1 := by
    have h4 : c ^ 2 * c ^ 2 = c ^ 4 := by ring
    omega
  have hmem_cands : (k0 : ℤ) ∈ (List.range (c ^ 4 + 1)).map (fun k : ℕ => (k : ℤ)) :=
    List.mem_map.2 ⟨k0, List.mem_range.2 hk0_lt, rfl⟩
  let Eη := (List.finRange c).map fun i => (etaSExpr p c b hp φ_inv (k0 : ℤ) i).toSLP
  have hEη_G0 : ∀ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      (Eη.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) = (Eη.map (slpVal ℓ) : Multiset ℂ) := by
    intro π hπ hπ0
    obtain ⟨σ, T, Tinv, hT1, hT2, rfl⟩ := g0_lin_of_lin hp hc hb hpos hbij1 hbij2 hφ0 hG_lin hπ hπ0
    have hperm : ((List.finRange c).map fun i => slpVal ℓ (etaSExpr p c b hp φ_inv (k0 : ℤ) (σ i)).toSLP).Perm
        ((List.finRange c).map fun i => slpVal ℓ (etaSExpr p c b hp φ_inv (k0 : ℤ) i).toSLP) := by
      rw [show (fun i => slpVal ℓ (etaSExpr p c b hp φ_inv (k0 : ℤ) (σ i)).toSLP) =
          (fun i => slpVal ℓ (etaSExpr p c b hp φ_inv (k0 : ℤ) i).toSLP) ∘ σ from rfl, ← List.map_map]
      exact ((List.perm_ext_iff_of_nodup ((List.nodup_finRange c).map σ.injective) (List.nodup_finRange c)).2
        (fun x => by simp [σ.surjective x])).map _
    have hmap_eq : Eη.map (fun Q => slpVal ℓ (Q.relabel (conjPermVia φ φ_inv
        (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)))) =
        (List.finRange c).map fun i => slpVal ℓ (etaSExpr p c b hp φ_inv (k0 : ℤ) (σ i)).toSLP := by
      rw [List.map_map]; refine List.map_congr_left fun i _ => ?_
      exact etaSExpr_relabel hp hc hb hbij1 hbij2 σ T Tinv hT1 hT2 (k0 : ℤ) i
    rw [hmap_eq]; simp only [Eη, List.map_map]; exact Quotient.sound hperm
  have hEη_inj : Function.Injective fun i : Fin Eη.length => slpVal ℓ (Eη[i.1]'i.2) := by
    intro i₁ i₂ heq
    have hlenE : Eη.length = c := by simp [Eη]
    have hval : ∀ i : Fin Eη.length, slpVal ℓ (Eη[i.1]'i.2) = (Pη ⟨i.1, by omega⟩).eval (k0 : ℂ) := fun i => by
      simp only [Eη, List.getElem_map, List.getElem_finRange, slpVal, SExpr.eval_toSLP, etaSExpr,
        SExpr.eval_prodE, List.map_map, Function.comp_def, SExpr.eval,
        Int.cast_natCast, Pη, list_prod_X_sub_C_eval]; rfl
    dsimp only at heq; rw [hval i₁, hval i₂] at heq
    have hinj_eq := hk0_inj (a₁ := ⟨i₁.1, by omega⟩) (a₂ := ⟨i₂.1, by omega⟩) heq
    exact Fin.ext (Fin.mk.inj hinj_eq)
  have hok0 := checkSLPsDistinctP_complete_of_G0 hO hg hK₀_valid hK₀_μ hp hn hbij1 hbij2 hpos hK₀_gen hφ0 hV
    Eη (f.natDegree * c) (by simp [Eη]) hEη_G0 hEη_inj
  have hgood : (do
      let E := (List.finRange c).map fun i => (etaSExpr p c b hp φ_inv (k0 : ℤ) i).toSLP
      let K := slpSepK f E (f.natDegree * c)
      let ok ← checkSLPsDistinctP f a K E
      pure (if ok then some (k0 : ℤ) else none)).run O = some (k0 : ℤ) := by
    simp only [Prog.run_bind, Prog.run_pure']; rw [hok0]; rfl
  exact firstSomeM_isSome (by simpa using hmem_cands) hgood

private lemma findD1P_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hok : acvParamsOk p c b = true)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ) :
    ∃ d₁, (findD1P f a p c b hp φ_inv).run O = some d₁ := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  have hφinv_inj : Function.Injective φ_inv := Function.LeftInverse.injective hbij2
  obtain ⟨_, hpb_lt, _, _, _, _⟩ := acvParamsOk_bounds hp hc hb hn hok
  obtain ⟨_, hasym_len, _, _, _⟩ := asymOrbitA_spec (p := p) (c := c) hc
  obtain ⟨_, horb_diff⟩ := orbitA_inj (p := p) (c := c) (b := b) hc hb
  obtain ⟨hws_nd, hws_mem⟩ := nzBVecs_spec (p := p) (b := b) hp
  let ws := nzBVecs p b hp
  have hws_len : ws.length ≤ c := by
    calc ws.length ≤ p ^ b := by simp only [ws, nzBVecs, List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
      _ ≤ c := hpb_lt.le
  let Psig : Fin ws.length → ℂ[X] := fun idx =>
    ((asymOrbitA p c).map fun u => X - C (ℓ (φ_inv (e (tensorVec p (altDim p c) b u (ws[idx.1]'idx.2)))) : ℂ)).prod
  have hPsig_deg : ∀ idx, (Psig idx).natDegree ≤ c ^ 3 := fun idx =>
    (list_prod_X_sub_C_deg _ _).trans hasym_len
  have hPsig_ne : ∀ i j : Fin ws.length, i ≠ j → Psig i ≠ Psig j := fun i j hij heq => by
    have hwi : ws[i.1]'i.2 ≠ 0 := (hws_mem _).1 (List.getElem_mem i.2)
    have hwj : ws[j.1]'j.2 ≠ 0 := (hws_mem _).1 (List.getElem_mem j.2)
    have hne_w : ws[i.1]'i.2 ≠ ws[j.1]'j.2 := fun h => hij (Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hws_nd) h)))
    obtain ⟨v, hvi, hvj⟩ := horb_diff _ _ hwi hwj hne_w
    obtain ⟨u₁, hu₁, rfl⟩ := List.mem_map.1 hvi
    have h1 : (Psig i).eval (ℓ (φ_inv (e (tensorVec p (altDim p c) b u₁ (ws[i.1]'i.2)))) : ℂ) = 0 := by
      rw [list_prod_X_sub_C_eval]; exact List.prod_eq_zero (List.mem_map.2 ⟨u₁, hu₁, sub_self _⟩)
    have h2 : (Psig j).eval (ℓ (φ_inv (e (tensorVec p (altDim p c) b u₁ (ws[i.1]'i.2)))) : ℂ) ≠ 0 := by
      rw [list_prod_X_sub_C_eval]; intro hz
      obtain ⟨u₂, hu₂, hu⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 hz)
      exact hvj (List.mem_map.2 ⟨u₂, hu₂, (e.injective (hφinv_inj (ℓ.injective (Subtype.ext (sub_eq_zero.1 hu))))).symm⟩)
    exact h2 (by rw [← heq]; exact h1)
  obtain ⟨k1, hk1_le, hk1_inj⟩ := exists_nat_distinct_eval Psig hPsig_deg hPsig_ne
  have hk1_lt : k1 < c ^ 5 + 1 := by
    have hsq : ws.length ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left hws_len 2
    have hmul : ws.length ^ 2 * c ^ 3 ≤ c ^ 2 * c ^ 3 := Nat.mul_le_mul_right _ hsq
    have h5 : c ^ 2 * c ^ 3 = c ^ 5 := by ring
    omega
  have hmem_cands : (k1 : ℤ) ∈ (List.range (c ^ 5 + 1)).map (fun k : ℕ => (k : ℤ)) :=
    List.mem_map.2 ⟨k1, List.mem_range.2 hk1_lt, rfl⟩
  let Esig := ws.map fun w => (sigSExpr p c b hp φ_inv (k1 : ℤ) w).toSLP
  have hmv_id : ∀ (A B : Fin b → Fin b → ZMod p) (w : Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b A B) = true → matVecZMod p b A (matVecZMod p b B w) = w := by
    intro A B w hAB; funext i
    simp only [matVecZMod, Finset.mul_sum]; rw [Finset.sum_comm]
    have hm : ∀ j, ∑ k : Fin b, A i k * (B k j * w j) = matMulZMod p b A B i j * w j := fun j => by
      simp only [matMulZMod, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
    simp only [hm, isIdMatZMod_eq_idMat hAB, idMatZMod]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hEsig_G0 : ∀ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      (Esig.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) = (Esig.map (slpVal ℓ) : Multiset ℂ) := by
    intro π hπ hπ0
    obtain ⟨σ, T, Tinv, hT1, hT2, rfl⟩ := g0_lin_of_lin hp hc hb hpos hbij1 hbij2 hφ0 hG_lin hπ hπ0
    have hT_inj : Function.Injective (matVecZMod p b T) := fun w₁ w₂ heq => by
      rw [← hmv_id Tinv T w₁ hT2, ← hmv_id Tinv T w₂ hT2, heq]
    have hT_nz : ∀ w, w ≠ 0 → matVecZMod p b T w ≠ 0 := fun w hw h0 => hw (hT_inj (by rw [h0]; funext i; simp [matVecZMod]))
    have hperm : (ws.map fun w => slpVal ℓ (sigSExpr p c b hp φ_inv (k1 : ℤ) (matVecZMod p b T w)).toSLP).Perm
        (ws.map fun w => slpVal ℓ (sigSExpr p c b hp φ_inv (k1 : ℤ) w).toSLP) := by
      rw [show (fun w => slpVal ℓ (sigSExpr p c b hp φ_inv (k1 : ℤ) (matVecZMod p b T w)).toSLP) =
          (fun w => slpVal ℓ (sigSExpr p c b hp φ_inv (k1 : ℤ) w).toSLP) ∘ (matVecZMod p b T) from rfl, ← List.map_map]
      exact ((List.perm_ext_iff_of_nodup (hws_nd.map hT_inj) hws_nd).2 fun w => by
        rw [List.mem_map, hws_mem]
        constructor
        · rintro ⟨w', hw', rfl⟩; exact hT_nz w' ((hws_mem w').1 hw')
        · intro hw
          have hw' : matVecZMod p b Tinv w ≠ 0 := fun h0 => hw (by
            have h1 := hmv_id T Tinv w hT1; rw [h0] at h1; rw [← h1]; funext i; simp [matVecZMod])
          exact ⟨matVecZMod p b Tinv w, (hws_mem _).2 hw', hmv_id T Tinv w hT1⟩).map _
    have hmap_eq : Esig.map (fun Q => slpVal ℓ (Q.relabel (conjPermVia φ φ_inv
        (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)))) =
        ws.map fun w => slpVal ℓ (sigSExpr p c b hp φ_inv (k1 : ℤ) (matVecZMod p b T w)).toSLP := by
      rw [List.map_map]; refine List.map_congr_left fun w _ => ?_
      exact sigSExpr_relabel hp hc hb hbij1 hbij2 σ T Tinv hT1 hT2 (k1 : ℤ) w
    rw [hmap_eq]; simp only [Esig, List.map_map]; exact Quotient.sound hperm
  have hEsig_inj : Function.Injective fun i : Fin Esig.length => slpVal ℓ (Esig[i.1]'i.2) := by
    intro i₁ i₂ heq
    have hlenE : Esig.length = ws.length := List.length_map _
    have hval : ∀ i : Fin Esig.length, slpVal ℓ (Esig[i.1]'i.2) = (Psig ⟨i.1, by omega⟩).eval (k1 : ℂ) := fun i => by
      simp only [Esig, List.getElem_map, slpVal, SExpr.eval_toSLP, sigSExpr, SExpr.eval_prodE,
        List.map_map, Function.comp_def, SExpr.eval,
        Int.cast_natCast, Psig, list_prod_X_sub_C_eval]; rfl
    dsimp only at heq; rw [hval i₁, hval i₂] at heq
    have hinj_eq := hk1_inj (a₁ := ⟨i₁.1, by omega⟩) (a₂ := ⟨i₂.1, by omega⟩) heq
    exact Fin.ext (Fin.mk.inj hinj_eq)
  have hws_pb : Esig.length ≤ p ^ b := by
    simp only [Esig, ws, nzBVecs, List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  have hok1 := checkSLPsDistinctP_complete_of_G0 hO hg hK₀_valid hK₀_μ hp hn hbij1 hbij2 hpos hK₀_gen hφ0 hV
    Esig (f.natDegree * p ^ b) (Nat.mul_le_mul_left _ hws_pb) hEsig_G0 hEsig_inj
  have hgood : (do
      let E := (nzBVecs p b hp).map fun w => (sigSExpr p c b hp φ_inv (k1 : ℤ) w).toSLP
      let K := slpSepK f E (f.natDegree * p ^ b)
      let ok ← checkSLPsDistinctP f a K E
      pure (if ok then some (k1 : ℤ) else none)).run O = some (k1 : ℤ) := by
    simp only [Prog.run_bind, Prog.run_pure']; rw [hok1]; rfl
  exact firstSomeM_isSome (by simpa using hmem_cands) hgood

private lemma findLambdaP_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b))
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ)
    {d₀ d₁ : ℤ} (hd₀ : (findD0P f a p c b hp φ_inv).run O = some d₀)
    (hd₁ : (findD1P f a p c b hp φ_inv).run O = some d₁) :
    ∃ lam, (findLambdaP f a p c b hp φ_inv d₀ d₁).run O = some lam := by
  classical
  have hΔ_ne0 : (deltaASExpr p c b hp φ_inv d₀).eval (fun k => (ℓ k : ℂ)) ≠ 0 := by
    obtain ⟨d', _, hd'_run⟩ := firstSomeM_eq_some hd₀
    simp only [Prog.run_bind, Prog.run_pure'] at hd'_run
    split_ifs at hd'_run with hchk
    obtain rfl := (Option.some.inj hd'_run).symm
    have hinj0 := checkSLPsDistinctP_sound hO hg _ _ hchk
    simp only [deltaASExpr, SExpr.eval_prodE, List.map_flatMap, List.map_map, Function.comp_def, SExpr.eval]
    intro hz
    obtain ⟨i, _, hj⟩ := List.mem_flatMap.1 (List.prod_eq_zero_iff.1 hz)
    obtain ⟨j, hji, hsub⟩ := List.mem_map.1 hj
    have hij : i < j := by simpa using (List.mem_filter.1 hji).2
    have heq : (etaSExpr p c b hp φ_inv d₀ j).eval (fun k => (ℓ k : ℂ)) =
        (etaSExpr p c b hp φ_inv d₀ i).eval (fun k => (ℓ k : ℂ)) := sub_eq_zero.1 hsub
    have hlenE : ((List.finRange c).map fun t => (etaSExpr p c b hp φ_inv d₀ t).toSLP).length = c := by simp
    have hji_eq := hinj0 (a₁ := ⟨j.1, by omega⟩) (a₂ := ⟨i.1, by omega⟩) (by
      simpa [slpVal, SExpr.eval_toSLP] using heq)
    have hval_eq : j.1 = i.1 := by simpa using congrArg Fin.val hji_eq
    omega
  have hsig_inj : ∀ w₁ w₂ : Fin b → ZMod p, w₁ ≠ 0 → w₂ ≠ 0 →
      (sigSExpr p c b hp φ_inv d₁ w₁).eval (fun k => (ℓ k : ℂ)) =
      (sigSExpr p c b hp φ_inv d₁ w₂).eval (fun k => (ℓ k : ℂ)) → w₁ = w₂ := by
    obtain ⟨d', _, hd'_run⟩ := firstSomeM_eq_some hd₁
    simp only [Prog.run_bind, Prog.run_pure'] at hd'_run
    split_ifs at hd'_run with hchk
    obtain rfl := (Option.some.inj hd'_run).symm
    have hinj1 := checkSLPsDistinctP_sound hO hg _ _ hchk
    obtain ⟨_, hws_mem⟩ := nzBVecs_spec (p := p) (b := b) hp
    intro w₁ w₂ hw1 hw2 heq
    obtain ⟨i₁, hi₁, hget1⟩ := List.getElem_of_mem ((hws_mem w₁).2 hw1)
    obtain ⟨i₂, hi₂, hget2⟩ := List.getElem_of_mem ((hws_mem w₂).2 hw2)
    have h12 := hinj1 (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩) (by
      simpa [slpVal, SExpr.eval_toSLP, hget1, hget2] using heq)
    have hval_eq : i₁ = i₂ := by simpa using congrArg Fin.val h12
    subst hval_eq; rw [← hget1, ← hget2]
  let ops := outerPairs p b hp
  let M := ops.length
  obtain ⟨_, _, _, hops_nd, hops_inv, hops_all⟩ := outerPairs_spec (p := p) (b := b) hp hb
  let Pout : Fin M → ℂ[X] := fun idx =>
    let pr := ops[idx.1]'idx.2
    C ((if pr.1 then (-1 : ℂ) else 1) * (deltaASExpr p c b hp φ_inv d₀).eval (fun k => (ℓ k : ℂ))) +
      ∑ k : Fin b, C ((sigSExpr p c b hp φ_inv d₁ (fun j => pr.2.1 j k)).eval (fun r => (ℓ r : ℂ))) * (X + 1) ^ (k.1 + 1)
  have hPout_deg : ∀ idx : Fin M, (Pout idx).natDegree ≤ b := fun idx => by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k _ => ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_pow_le).trans ?_)
    have h1 : (X + (1 : ℂ[X])).natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans (by simp)
    have := k.isLt; nlinarith
  have hPout_ne : ∀ i j : Fin M, i ≠ j → Pout i ≠ Pout j := fun i j hij heq => by
    let Qp : Fin M → ℂ[X] := fun idx =>
      let pr := ops[idx.1]'idx.2
      C ((if pr.1 then (-1 : ℂ) else 1) * (deltaASExpr p c b hp φ_inv d₀).eval (fun k => (ℓ k : ℂ))) +
        ∑ k : Fin b, C ((sigSExpr p c b hp φ_inv d₁ (fun r => pr.2.1 r k)).eval (fun t => (ℓ t : ℂ))) * X ^ (k.1 + 1)
    have hcomp : ∀ idx, (Pout idx).comp (X - 1) = Qp idx := fun idx => by
      simp only [Pout, Qp, Polynomial.add_comp, Polynomial.C_comp, Polynomial.sum_comp,
        Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, sub_add_cancel]
    have hQeq : Qp i = Qp j := by rw [← hcomp i, ← hcomp j, heq]
    have hpair_ne : ((ops[i.1]'i.2).1, (ops[i.1]'i.2).2.1) ≠ ((ops[j.1]'j.2).1, (ops[j.1]'j.2).2.1) := by
      intro h; apply hij; apply Fin.ext
      have hi' : i.1 < (ops.map fun pr => (pr.1, pr.2.1)).length := by simp only [List.length_map]; exact i.2
      have hj' : j.1 < (ops.map fun pr => (pr.1, pr.2.1)).length := by simp only [List.length_map]; exact j.2
      exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hops_nd)
        (a₁ := ⟨i.1, hi'⟩) (a₂ := ⟨j.1, hj'⟩) (by simp only [List.getElem_map]; exact h))
    have hc0 : (Qp i).coeff 0 = (Qp j).coeff 0 := congrArg (fun P => P.coeff 0) hQeq
    simp only [Qp, Polynomial.coeff_add, Polynomial.coeff_C_zero, coeff_finset_sum,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, show ∀ k : Fin b, (0 : ℕ) ≠ k.1 + 1 by intro k; omega,
      ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero] at hc0
    have hε : (ops[i.1]'i.2).1 = (ops[j.1]'j.2).1 := by
      have h1 := mul_right_cancel₀ hΔ_ne0 hc0
      cases hi : (ops[i.1]'i.2).1 <;> cases hj : (ops[j.1]'j.2).1 <;> simp [hi, hj] at h1 ⊢
      · norm_num at h1
      · norm_num at h1
    have hT : (ops[i.1]'i.2).2.1 = (ops[j.1]'j.2).2.1 := by
      funext r k
      have hck := congrArg (fun P => P.coeff (k.1 + 1)) hQeq
      simp only [Qp, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        coeff_finset_sum, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hck
      have hsum_k : ∀ idx : Fin M,
          ∑ t : Fin b, (sigSExpr p c b hp φ_inv d₁ (fun s => (ops[idx.1]'idx.2).2.1 s t)).eval (fun u => (ℓ u : ℂ)) *
            (if k.1 + 1 = t.1 + 1 then (1 : ℂ) else 0) =
          (sigSExpr p c b hp φ_inv d₁ (fun s => (ops[idx.1]'idx.2).2.1 s k)).eval (fun u => (ℓ u : ℂ)) := fun idx => by
        rw [Finset.sum_eq_single k]
        · simp
        · intro t _ htk
          have hne_tk : k.1 + 1 ≠ t.1 + 1 := fun h => htk (Fin.ext (by omega)).symm
          rw [if_neg hne_tk, mul_zero]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      rw [hsum_k i, hsum_k j] at hck
      have hcol_nz : ∀ idx : Fin M, (fun s => (ops[idx.1]'idx.2).2.1 s k) ≠ 0 := fun idx h0 => by
        have hinv := (hops_inv _ (List.getElem_mem idx.2)).2
        have hkk : matMulZMod p b (ops[idx.1]'idx.2).2.2 (ops[idx.1]'idx.2).2.1 k k = 1 := by
          rw [isIdMatZMod_eq_idMat hinv]; simp [idMatZMod]
        have hz : matMulZMod p b (ops[idx.1]'idx.2).2.2 (ops[idx.1]'idx.2).2.1 k k = 0 := by
          simp only [matMulZMod]
          exact Finset.sum_eq_zero fun s _ => by rw [congrFun h0 s, Pi.zero_apply, mul_zero]
        exact one_ne_zero (hkk.symm.trans hz)
      exact congrFun (hsig_inj _ _ (hcol_nz i) (hcol_nz j) hck) r
    exact hpair_ne (Prod.ext hε hT)
  obtain ⟨kL, hkL_le, hkL_inj⟩ := exists_nat_distinct_eval Pout hPout_deg hPout_ne
  let lam : ℤ := ((kL + 1 : ℕ) : ℤ)
  have hmem_cands : lam ∈ (List.range (M ^ 2 * b + 1)).map (fun k : ℕ => ((k + 1 : ℕ) : ℤ)) :=
    List.mem_map.2 ⟨kL, List.mem_range.2 (by omega), rfl⟩
  let Eout := ops.map fun pr => (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP
  have hEout_G0 : ∀ π ∈ GalLab f ℓ, π ⟨0, hpos⟩ = ⟨0, hpos⟩ →
      (Eout.map fun Q => slpVal ℓ (Q.relabel π) : Multiset ℂ) = (Eout.map (slpVal ℓ) : Multiset ℂ) := by
    intro π hπ hπ0
    obtain ⟨σ, T, Tinv, hT1, hT2, rfl⟩ := g0_lin_of_lin hp hc hb hpos hbij1 hbij2 hφ0 hG_lin hπ hπ0
    let isOdd := decide (Perm.sign σ = -1)
    let actPair : Bool × (Fin b → Fin b → ZMod p) → Bool × (Fin b → Fin b → ZMod p) :=
      fun q => (xor q.1 isOdd, matMulZMod p b T q.2)
    have hact_inj : Function.Injective actPair := fun q₁ q₂ heq => by
      rcases q₁ with ⟨b₁, M₁⟩; rcases q₂ with ⟨b₂, M₂⟩
      have h1 : xor b₁ isOdd = xor b₂ isOdd := congrArg Prod.fst heq
      have h2 : matMulZMod p b T M₁ = matMulZMod p b T M₂ := congrArg Prod.snd heq
      have hb1 : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> cases isOdd <;> simp_all
      have hb2 : M₁ = M₂ := by
        have := congrArg (matMulZMod p b Tinv) h2
        rwa [← matMulZMod_assoc, ← matMulZMod_assoc, isIdMatZMod_eq_idMat hT2,
          matMulZMod_id_left, matMulZMod_id_left] at this
      exact Prod.ext hb1 hb2
    have hperm_keys : ((ops.map fun pr => (pr.1, pr.2.1)).map actPair).Perm (ops.map fun pr => (pr.1, pr.2.1)) := by
      refine (List.perm_ext_iff_of_nodup (hops_nd.map hact_inj) hops_nd).2 fun q => ?_
      rw [List.mem_map]
      constructor
      · rintro ⟨q₀, hq₀, rfl⟩
        obtain ⟨pr, hpr, rfl⟩ := List.mem_map.1 hq₀
        obtain ⟨hpr1, hpr2⟩ := hops_inv pr hpr
        obtain ⟨Tinv', hm', _⟩ := hops_all (xor pr.1 isOdd) (matMulZMod p b T pr.2.1)
          (matMulZMod p b pr.2.2 Tinv) (isIdMatZMod_mul_inv hT1 hpr1) (isIdMatZMod_mul_inv hpr2 hT2)
        exact List.mem_map.2 ⟨(xor pr.1 isOdd, (matMulZMod p b T pr.2.1, Tinv')), hm', rfl⟩
      · intro hq
        obtain ⟨⟨b₀, M₀, M₀'⟩, hpr, rfl⟩ := List.mem_map.1 hq
        obtain ⟨hpr1, hpr2⟩ := hops_inv (b₀, M₀, M₀') hpr
        obtain ⟨Tinv', hm', _⟩ := hops_all (xor b₀ isOdd) (matMulZMod p b Tinv M₀)
          (matMulZMod p b M₀' T) (isIdMatZMod_mul_inv hT2 hpr1) (isIdMatZMod_mul_inv hpr2 hT1)
        refine ⟨(xor b₀ isOdd, matMulZMod p b Tinv M₀),
          List.mem_map.2 ⟨(xor b₀ isOdd, (matMulZMod p b Tinv M₀, Tinv')), hm', rfl⟩, ?_⟩
        refine Prod.ext (by dsimp only [actPair]; cases b₀ <;> cases isOdd <;> rfl) ?_
        dsimp only [actPair]
        rw [← matMulZMod_assoc, isIdMatZMod_eq_idMat hT1, matMulZMod_id_left]
    have hmap_eq : Eout.map (fun Q => slpVal ℓ (Q.relabel (conjPermVia φ φ_inv
        (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv)))) =
        ((ops.map fun pr => (pr.1, pr.2.1)).map actPair).map
          fun q => slpVal ℓ (outerSLPE p c b hp φ_inv d₀ d₁ lam q.1 q.2).toSLP := by
      simp only [Eout, List.map_map]
      refine List.map_congr_left fun pr _ => ?_
      exact outerSLPE_relabel hp hc hb hbij1 hbij2 σ T Tinv hT1 hT2 d₀ d₁ lam pr.1 pr.2.1
    rw [hmap_eq]
    have hmap_rhs : Eout.map (slpVal ℓ) =
        (ops.map fun pr => (pr.1, pr.2.1)).map
          fun q => slpVal ℓ (outerSLPE p c b hp φ_inv d₀ d₁ lam q.1 q.2).toSLP := by
      simp only [Eout, List.map_map]; rfl
    rw [hmap_rhs]
    exact Quotient.sound (hperm_keys.map _)
  have hEout_inj : Function.Injective fun i : Fin Eout.length => slpVal ℓ (Eout[i.1]'i.2) := by
    intro i₁ i₂ heq
    have hlenE : Eout.length = M := List.length_map _
    have hval : ∀ i : Fin Eout.length, slpVal ℓ (Eout[i.1]'i.2) = (Pout ⟨i.1, by omega⟩).eval (kL : ℂ) := fun i => by
      simp only [Eout, List.getElem_map, slpVal, SExpr.eval_toSLP, outerSLPE, SExpr.eval,
        SExpr.eval_sumE, List.map_map, Function.comp_def,
        Pout, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, lam]
      have hsgn : (if (ops[i.1]'(by omega)).1 then (SExpr.const (-1) : SExpr f.natDegree) else .const 1).eval
          (fun k => (ℓ k : ℂ)) = if (ops[i.1]'(by omega)).1 then (-1 : ℂ) else 1 := by
        cases (ops[i.1]'(by omega)).1 <;> simp [SExpr.eval]
      rw [hsgn]
      congr 1
      have hsum_fr : ∀ g : Fin b → ℂ, ((List.finRange b).map g).sum = ∑ k : Fin b, g k := fun g => by
        rw [← Fin.sum_univ_def]
      rw [hsum_fr]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    dsimp only at heq; rw [hval i₁, hval i₂] at heq
    have hinj_eq := hkL_inj (a₁ := ⟨i₁.1, by omega⟩) (a₂ := ⟨i₂.1, by omega⟩) heq
    exact Fin.ext (Fin.mk.inj hinj_eq)
  have hokL := checkSLPsDistinctP_complete_of_G0 hO hg hK₀_valid hK₀_μ hp hn hbij1 hbij2 hpos hK₀_gen hφ0 hV
    Eout (f.natDegree * M) (by simp [Eout, M]) hEout_G0 hEout_inj
  have hgood : (do
      let E := (outerPairs p b hp).map fun (pr : Bool × ((Fin b → Fin b → ZMod p) × (Fin b → Fin b → ZMod p))) =>
        (outerSLPE p c b hp φ_inv d₀ d₁ lam pr.1 pr.2.1).toSLP
      let K := slpSepK f E (f.natDegree * (outerPairs p b hp).length)
      let ok ← checkSLPsDistinctP f a K E
      pure (if ok then some lam else none)).run O = some lam := by
    simp only [Prog.run_bind, Prog.run_pure']; rw [hokL]; rfl
  exact firstSomeM_isSome hmem_cands hgood

/-- Completeness of `findD0P`, `findD1P`, `findLambdaP` under `acvParamsOk` and `V ≤ G ≤ V ⋊ (S_c × GL_b)`. -/
lemma findParams_complete {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {K₀ : NFData}
    (hg : GoodInput f a ℓ) (hK₀_valid : K₀.Valid) (hK₀_μ : K₀.μ = f)
    {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hok : acvParamsOk p c b = true)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hpos : 0 < f.natDegree) (hK₀_gen : K₀.gen = (ℓ ⟨0, hpos⟩ : ℂ))
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (hV : ∀ v : Fin (altDim p c * b) → ZMod p,
      conjPermVia φ φ_inv (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v) ∈ GalLab f ℓ) :
    ∃ d₀ d₁ lam : ℤ,
      (findD0P f a p c b hp φ_inv).run O = some d₀ ∧
      (findD1P f a p c b hp φ_inv).run O = some d₁ ∧
      (findLambdaP f a p c b hp φ_inv d₀ d₁).run O = some lam := by
  obtain ⟨d₀, hd₀⟩ := findD0P_complete hO hg hK₀_valid hK₀_μ hp hc hb hn hok hbij1 hbij2 hpos hK₀_gen hφ0 hG_lin hV
  obtain ⟨d₁, hd₁⟩ := findD1P_complete hO hg hK₀_valid hK₀_μ hp hc hb hn hok hbij1 hbij2 hpos hK₀_gen hφ0 hG_lin hV
  obtain ⟨lam, hlam⟩ := findLambdaP_complete hO hg hK₀_valid hK₀_μ hp hc hb hn hbij1 hbij2 hpos hK₀_gen hφ0 hG_lin hV hd₀ hd₁
  exact ⟨d₀, d₁, lam, hd₀, hd₁, hlam⟩

/-! ### Section 4: Outer quotient homomorphism, soundness, completeness, and cost -/

/-- Build the outer quotient homomorphism `τ : GalLab f ℓ →* Perm (Fin M)` acting on `outerPairs`
by left multiplication `(ε, T') ↦ (ε ^^ isOdd σ, T * T')`, together with its equivariance on `E0`
and its `≤ M` cardinality bound. -/
lemma outerQuotientHom_spec {f : ℤ[X]} {ℓ : Labelling f} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hn : f.natDegree = p ^ (altDim p c * b)) (hpos : 0 < f.natDegree)
    {φ : Fin f.natDegree → Fin (p ^ (altDim p c * b))}
    {φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree}
    (hbij1 : ∀ u, φ_inv (φ u) = u) (hbij2 : ∀ x, φ (φ_inv x) = x)
    (hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0)
    (hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
      (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      g = conjPermVia φ φ_inv
        (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
         modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv))
    (d₀ d₁ lam : ℤ) :
    let ops := outerPairs p b hp
    let M := ops.length
    ∃ (hM : 0 < M) (τ : GalLab f ℓ →* Perm (Fin M)),
      (∀ (g : GalLab f ℓ) (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
        (T Tinv : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T Tinv) = true →
        isIdMatZMod p b (matMulZMod p b Tinv T) = true →
        g.1 = conjPermVia φ φ_inv
          (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
           modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) →
        ∀ idx : Fin M,
          (ops[(τ g idx).1]'(τ g idx).2).1 = xor (ops[idx.1]'idx.2).1 (decide (Perm.sign σ = -1)) ∧
          (ops[(τ g idx).1]'(τ g idx).2).2.1 = matMulZMod p b T (ops[idx.1]'idx.2).2.1) ∧
      (∀ (π : GalLab f ℓ), π.1 ⟨0, hpos⟩ = ⟨0, hpos⟩ → ∀ idx : Fin M,
        slpVal ℓ (((outerSLPE p c b hp φ_inv d₀ d₁ lam (ops[idx.1]'idx.2).1 (ops[idx.1]'idx.2).2.1).toSLP).relabel π.1) =
        slpVal ℓ (outerSLPE p c b hp φ_inv d₀ d₁ lam (ops[(τ π idx).1]'(τ π idx).2).1 (ops[(τ π idx).1]'(τ π idx).2).2.1).toSLP) ∧
      (∀ g : GalLab f ℓ, g.1 ⟨0, hpos⟩ = ⟨0, hpos⟩ → τ g = 1 →
        ∃ σ ∈ alternatingGroup (Fin c),
          g.1 = conjPermVia φ φ_inv
            (modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ (idMatZMod p b) (idMatZMod p b))) ∧
      Nat.card τ.range ≤ M := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let ops := outerPairs p b hp
  let M := ops.length
  obtain ⟨hM, _, hops_head, hops_nd, hops_inv, hops_all⟩ := outerPairs_spec (p := p) (b := b) hp hb
  have hkey_inj : ∀ i j : Fin M,
      (ops[i.1]'i.2).1 = (ops[j.1]'j.2).1 → (ops[i.1]'i.2).2.1 = (ops[j.1]'j.2).2.1 → i = j := fun i j h1 h2 => by
    apply Fin.ext
    have hi' : i.1 < (ops.map fun pr => (pr.1, pr.2.1)).length := by simp only [List.length_map]; exact i.2
    have hj' : j.1 < (ops.map fun pr => (pr.1, pr.2.1)).length := by simp only [List.length_map]; exact j.2
    exact Fin.mk.inj ((List.nodup_iff_injective_getElem.1 hops_nd)
      (a₁ := ⟨i.1, hi'⟩) (a₂ := ⟨j.1, hj'⟩) (by simp only [List.getElem_map]; exact Prod.ext h1 h2))
  -- Uniqueness of `(Perm.sign σ, T)` for any `g = conjPermVia (trans v₀ * lin σ T Tinv)`!
  have huniq : ∀ (v₁ v₂ : Fin m → ZMod p) (σ₁ σ₂ : Perm (Fin c)) (T₁ T₁' T₂ T₂' : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T₁ T₁') = true → isIdMatZMod p b (matMulZMod p b T₁' T₁) = true →
      isIdMatZMod p b (matMulZMod p b T₂ T₂') = true → isIdMatZMod p b (matMulZMod p b T₂' T₂) = true →
      conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v₁ * modelLinPerm p c b (p ^ m) hp rfl σ₁ T₁ T₁') =
      conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v₂ * modelLinPerm p c b (p ^ m) hp rfl σ₂ T₂ T₂') →
      v₁ = v₂ ∧ Perm.sign σ₁ = Perm.sign σ₂ ∧ T₁ = T₂ := by
    intro v₁ v₂ σ₁ σ₂ T₁ T₁' T₂ T₂' h11 h12 h21 h22 heq
    have hact : ∀ x : Fin m → ZMod p, v₁ + tensorActVec p c b σ₁ T₁ x = v₂ + tensorActVec p c b σ₂ T₂ x := fun x => by
      have hx := congrArg (fun π : Perm (Fin f.natDegree) => φ (π (φ_inv (e x)))) heq
      have heval : ∀ v σ T T' (hA : isIdMatZMod p b (matMulZMod p b T T') = true)
          (hB : isIdMatZMod p b (matMulZMod p b T' T) = true),
          φ (conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v * modelLinPerm p c b (p ^ m) hp rfl σ T T') (φ_inv (e x))) =
          e (v + tensorActVec p c b σ T x) := fun v σ T T' hA hB => by
        rw [conjPermVia_apply_of_bij hbij1 hbij2, hbij2, hbij2, Equiv.Perm.mul_apply]
        have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T T' hA hB x
        have ht := modelTransPerm_apply p m (p ^ m) hp rfl v (tensorActVec p c b σ T x)
        simp only [finCongr_refl, Equiv.refl_apply] at hl ht
        rw [hl, ht]
      rw [heval v₁ σ₁ T₁ T₁' h11 h12, heval v₂ σ₂ T₂ T₂' h21 h22] at hx
      exact e.injective hx
    have hv : v₁ = v₂ := by
      have h0 := hact 0
      rw [tensorActVec_zero (by omega), tensorActVec_zero (by omega), add_zero, add_zero] at h0
      exact h0
    subst hv
    have hten : ∀ x : Fin m → ZMod p, tensorActVec p c b σ₁ T₁ x = tensorActVec p c b σ₂ T₂ x :=
      fun x => add_left_cancel (hact x)
    -- Apply to `rootVecA i j ⊗ e_k`!
    have hprod_eq : ∀ (i j : Fin c) (k : Fin b), i ≠ j →
        tensorVec p (altDim p c) b (rootVecA p c (σ₁ i) (σ₁ j)) (fun r => T₁ r k) =
        tensorVec p (altDim p c) b (rootVecA p c (σ₂ i) (σ₂ j)) (fun r => T₂ r k) := fun i j k hij => by
      have h := hten (tensorVec p (altDim p c) b (rootVecA p c i j) (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))
      rw [tensorActVec_tensorVec (by omega) hb, tensorActVec_tensorVec (by omega) hb,
        permActA_rootVecA (by omega), permActA_rootVecA (by omega)] at h
      have hcol : ∀ T : Fin b → Fin b → ZMod p,
          (fun r => ∑ j : Fin b, T r j * Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) j) = fun r => T r k := fun T => by
        funext r; rw [Finset.sum_eq_single k]
        · simp
        · intro j _ hjk; simp [Pi.single_apply, hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      simpa [hcol] using h
    have hcol_nz : ∀ (T T' : Fin b → Fin b → ZMod p),
        isIdMatZMod p b (matMulZMod p b T' T) = true → ∀ k : Fin b, (fun r => T r k) ≠ 0 := fun T T' hA k h0 => by
      have hkk : matMulZMod p b T' T k k = 1 := by rw [isIdMatZMod_eq_idMat hA]; simp [idMatZMod]
      have hz : matMulZMod p b T' T k k = 0 := by
        simp only [matMulZMod]; exact Finset.sum_eq_zero fun s _ => by rw [congrFun h0 s, Pi.zero_apply, mul_zero]
      exact one_ne_zero (hkk.symm.trans hz)
    -- `tensorVec_rootVecA_eq_iff` forces `σ₁ = σ₂` (since `c ≥ 10`, pick a 3rd index to kill the swap case!)
    have hσ_eq : σ₁ = σ₂ := by
      refine Equiv.ext fun i => ?_
      let j : Fin c := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let l : Fin c := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hij : i ≠ j := by intro h; dsimp only [j] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
      have hil : i ≠ l := by intro h; dsimp only [l] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
      have hjl : j ≠ l := by by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [j, l, h0, h1, Fin.ext_iff]
      have hc1 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hij) (σ₂.injective.ne hij)
        (hcol_nz T₁ T₁' h12 ⟨0, hb⟩) (hcol_nz T₂ T₂' h22 ⟨0, hb⟩)).1 (hprod_eq i j ⟨0, hb⟩ hij)
      have hc2 := (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne hil) (σ₂.injective.ne hil)
        (hcol_nz T₁ T₁' h12 ⟨0, hb⟩) (hcol_nz T₂ T₂' h22 ⟨0, hb⟩)).1 (hprod_eq i l ⟨0, hb⟩ hil)
      rcases hc1 with ⟨hA, _, _⟩ | ⟨hA, hB, _⟩
      · exact hA
      · rcases hc2 with ⟨hC, _, _⟩ | ⟨hC, hD, _⟩
        · exact hC
        · exact absurd (σ₂.injective (hA.symm.trans hC)) hjl
    subst hσ_eq
    have hT_eq : T₁ = T₂ := by
      funext r k
      have h01 : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ₁.injective.ne h01) (σ₁.injective.ne h01)
        (hcol_nz T₁ T₁' h12 k) (hcol_nz T₂ T₂' h22 k)).1 (hprod_eq ⟨0, by omega⟩ ⟨1, by omega⟩ k h01) with
        ⟨_, _, hw⟩ | ⟨habs, _, _⟩
      · exact congrFun hw r
      · exact absurd (σ₁.injective habs) h01
    exact ⟨rfl, rfl, hT_eq⟩
  -- Build left-multiplication `Perm (Fin M)` for any `(ε₀, T, Tinv)`:
  have hmul_ex : ∀ (ε₀ : Bool) (T Tinv : Fin b → Fin b → ZMod p)
      (_h1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
      (_h2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true) (idx : Fin M),
      ∃ j : Fin M, (ops[j.1]'j.2).1 = xor (ops[idx.1]'idx.2).1 ε₀ ∧
        (ops[j.1]'j.2).2.1 = matMulZMod p b T (ops[idx.1]'idx.2).2.1 := fun ε₀ T Tinv h1 h2 idx => by
    obtain ⟨hpr1, hpr2⟩ := hops_inv (ops[idx.1]'idx.2) (List.getElem_mem idx.2)
    obtain ⟨Tinv', hm', _⟩ := hops_all (xor (ops[idx.1]'idx.2).1 ε₀) (matMulZMod p b T (ops[idx.1]'idx.2).2.1)
      (matMulZMod p b (ops[idx.1]'idx.2).2.2 Tinv) (isIdMatZMod_mul_inv h1 hpr1) (isIdMatZMod_mul_inv hpr2 h2)
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hm'
    exact ⟨⟨j, hj⟩, by rw [hget], by rw [hget]⟩
  let mkPerm (ε₀ : Bool) (T Tinv : Fin b → Fin b → ZMod p)
      (h1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
      (h2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true) : Perm (Fin M) :=
    let toF : Fin M → Fin M := fun idx => (hmul_ex ε₀ T Tinv h1 h2 idx).choose
    have htoF : ∀ idx : Fin M, (ops[(toF idx).1]'(toF idx).2).1 = xor (ops[idx.1]'idx.2).1 ε₀ ∧
        (ops[(toF idx).1]'(toF idx).2).2.1 = matMulZMod p b T (ops[idx.1]'idx.2).2.1 := fun idx =>
      (hmul_ex ε₀ T Tinv h1 h2 idx).choose_spec
    have hinj : Function.Injective toF := fun i₁ i₂ heq => by
      have hA := htoF i₁; have hB := htoF i₂; rw [heq] at hA
      have hε : (ops[i₁.1]'i₁.2).1 = (ops[i₂.1]'i₂.2).1 := by
        have h := hA.1.symm.trans hB.1
        generalize (ops[i₁.1]'i₁.2).1 = x1 at h ⊢
        generalize (ops[i₂.1]'i₂.2).1 = x2 at h ⊢
        cases x1 <;> cases x2 <;> cases ε₀ <;> first | rfl | cases h
      have hT : (ops[i₁.1]'i₁.2).2.1 = (ops[i₂.1]'i₂.2).2.1 := by
        have h := congrArg (matMulZMod p b Tinv) (hA.2.symm.trans hB.2)
        rwa [← matMulZMod_assoc, ← matMulZMod_assoc, isIdMatZMod_eq_idMat h2, matMulZMod_id_left, matMulZMod_id_left] at h
      exact hkey_inj i₁ i₂ hε hT
    Equiv.ofBijective toF (Finite.injective_iff_bijective.1 hinj)
  have hmkPerm : ∀ ε₀ T Tinv h1 h2 idx,
      (ops[(mkPerm ε₀ T Tinv h1 h2 idx).1]'(mkPerm ε₀ T Tinv h1 h2 idx).2).1 = xor (ops[idx.1]'idx.2).1 ε₀ ∧
      (ops[(mkPerm ε₀ T Tinv h1 h2 idx).1]'(mkPerm ε₀ T Tinv h1 h2 idx).2).2.1 = matMulZMod p b T (ops[idx.1]'idx.2).2.1 :=
    fun ε₀ T Tinv h1 h2 idx => (hmul_ex ε₀ T Tinv h1 h2 idx).choose_spec
  let τFun (g : GalLab f ℓ) : Perm (Fin M) :=
    let h := hG_lin g.1 g.2
    let σ := h.choose_spec.choose
    let T := h.choose_spec.choose_spec.choose
    let Tinv := h.choose_spec.choose_spec.choose_spec.choose
    mkPerm (decide (Perm.sign σ = -1)) T Tinv
      h.choose_spec.choose_spec.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hτFun : ∀ (g : GalLab f ℓ) (v₀ : Fin m → ZMod p) (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p)
      (h1 : isIdMatZMod p b (matMulZMod p b T Tinv) = true)
      (h2 : isIdMatZMod p b (matMulZMod p b Tinv T) = true),
      g.1 = conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v₀ * modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) →
      ∀ idx : Fin M,
        (ops[(τFun g idx).1]'(τFun g idx).2).1 = xor (ops[idx.1]'idx.2).1 (decide (Perm.sign σ = -1)) ∧
        (ops[(τFun g idx).1]'(τFun g idx).2).2.1 = matMulZMod p b T (ops[idx.1]'idx.2).2.1 := by
    intro g v₀ σ T Tinv h1 h2 hg idx
    have h := hG_lin g.1 g.2
    have hspec := h.choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨_, hsign, hTeq⟩ := huniq _ v₀ _ σ _ _ T Tinv hspec.1 hspec.2.1 h1 h2 (hspec.2.2.symm.trans hg)
    have hmk := hmkPerm (decide (Perm.sign h.choose_spec.choose = -1)) _ _ hspec.1 hspec.2.1 idx
    exact ⟨hmk.1.trans (by rw [hsign]), hmk.2.trans (by rw [hTeq])⟩
  -- Verify `τFun` is a `MonoidHom`!
  have hτ_mul : ∀ g₁ g₂ : GalLab f ℓ, τFun (g₁ * g₂) = τFun g₁ * τFun g₂ := by
    intro g₁ g₂
    obtain ⟨v₁, σ₁, T₁, T₁', h11, h12, hg1⟩ := hG_lin g₁.1 g₁.2
    obtain ⟨v₂, σ₂, T₂, T₂', h21, h22, hg2⟩ := hG_lin g₂.1 g₂.2
    have hprod : (g₁ * g₂).1 = conjPermVia φ φ_inv
        (modelTransPerm p m (p ^ m) hp rfl (v₁ + tensorActVec p c b σ₁ T₁ v₂) *
         modelLinPerm p c b (p ^ m) hp rfl (σ₁ * σ₂) (matMulZMod p b T₁ T₂) (matMulZMod p b T₂' T₁')) := by
      change g₁.1 * g₂.1 = _
      rw [hg1, hg2]
      apply Equiv.ext; intro u; obtain ⟨x, rfl⟩ : ∃ x, u = φ_inv (e x) := ⟨e.symm (φ u), by simp [hbij1]⟩
      have heval : ∀ v σ T T' hA hB (y : Fin m → ZMod p),
          conjPermVia φ φ_inv (modelTransPerm p m (p ^ m) hp rfl v * modelLinPerm p c b (p ^ m) hp rfl σ T T') (φ_inv (e y)) =
          φ_inv (e (v + tensorActVec p c b σ T y)) := fun v σ T T' hA hB y => by
        rw [conjPermVia_apply_of_bij hbij1 hbij2, hbij2, Equiv.Perm.mul_apply]
        have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T T' hA hB y
        have ht := modelTransPerm_apply p m (p ^ m) hp rfl v (tensorActVec p c b σ T y)
        simp only [finCongr_refl, Equiv.refl_apply] at hl ht
        rw [hl, ht]
      rw [Equiv.Perm.mul_apply, heval v₂ σ₂ T₂ T₂' h21 h22 x, heval v₁ σ₁ T₁ T₁' h11 h12,
        heval _ _ _ _ (isIdMatZMod_mul_inv h11 h21) (isIdMatZMod_mul_inv h22 h12) x,
        tensorActVec_add (by omega), ← add_assoc, tensorActVec_mul (by omega) hb]
    apply Equiv.ext; intro idx
    have hL := hτFun (g₁ * g₂) _ _ _ _ (isIdMatZMod_mul_inv h11 h21) (isIdMatZMod_mul_inv h22 h12) hprod idx
    have hR2 := hτFun g₂ v₂ σ₂ T₂ T₂' h21 h22 hg2 idx
    have hR1 := hτFun g₁ v₁ σ₁ T₁ T₁' h11 h12 hg1 (τFun g₂ idx)
    refine hkey_inj _ _ ?_ ?_
    · rw [hL.1, Equiv.Perm.mul_apply, hR1.1, hR2.1, map_mul]
      rcases Int.units_eq_one_or (Perm.sign σ₁) with hs1 | hs1 <;>
        rcases Int.units_eq_one_or (Perm.sign σ₂) with hs2 | hs2 <;>
        cases hb0 : (ops[idx.1]'idx.2).1 <;> simp [hs1, hs2]
    · rw [hL.2, Equiv.Perm.mul_apply, hR1.2, hR2.2, matMulZMod_assoc]
  have hτ_one : τFun 1 = 1 := by
    have h1 := hτ_mul 1 1; rw [mul_one] at h1
    exact mul_left_cancel (a := τFun 1) (by rw [mul_one]; exact h1.symm)
  let τ : GalLab f ℓ →* Perm (Fin M) := { toFun := τFun, map_one' := hτ_one, map_mul' := hτ_mul }
  refine ⟨hM, τ, hτFun, ?_, ?_, ?_⟩
  · intro π hπ0 idx
    obtain ⟨v₀, σ, T, Tinv, hT1, hT2, hπeq⟩ := hG_lin π.1 π.2
    have hv0 : v₀ = 0 := by
      have h1 : π.1 ⟨0, hpos⟩ = φ_inv (e v₀) := by
        rw [hπeq, conjPermVia_apply_of_bij hbij1 hbij2, hφ0, Equiv.Perm.mul_apply]
        have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 0
        have ht0 : tensorActVec p c b σ T 0 = 0 := tensorActVec_zero (by omega) σ T
        simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl
        rw [hl]
        have htr := modelTransPerm_apply p m (p ^ m) hp rfl v₀ 0
        simp only [finCongr_refl, Equiv.refl_apply, add_zero] at htr
        rw [htr]
      rw [h1] at hπ0
      have := congrArg φ hπ0; rw [hbij2, hφ0] at this; exact e.injective this
    have hlin : π.1 = conjPermVia φ φ_inv (modelLinPerm p c b (p ^ m) hp rfl σ T Tinv) := by
      rw [hπeq, hv0, modelTransPerm_zero, one_mul]
    have hτidx := hτFun π v₀ σ T Tinv hT1 hT2 hπeq idx
    change slpVal ℓ _ = slpVal ℓ (outerSLPE p c b hp φ_inv d₀ d₁ lam
      (ops[(τFun π idx).1]'(τFun π idx).2).1 (ops[(τFun π idx).1]'(τFun π idx).2).2.1).toSLP
    rw [hτidx.1, hτidx.2, hlin]
    exact outerSLPE_relabel hp hc hb hbij1 hbij2 σ T Tinv hT1 hT2 d₀ d₁ lam _ _
  · intro g hg0 hτ1
    obtain ⟨v₀, σ, T, Tinv, hT1, hT2, hgeq⟩ := hG_lin g.1 g.2
    have hv0 : v₀ = 0 := by
      have h1 : g.1 ⟨0, hpos⟩ = φ_inv (e v₀) := by
        rw [hgeq, conjPermVia_apply_of_bij hbij1 hbij2, hφ0, Equiv.Perm.mul_apply]
        have hl := modelLinPerm_apply_vec (by omega) hb hp rfl σ T Tinv hT1 hT2 0
        have ht0 : tensorActVec p c b σ T 0 = 0 := tensorActVec_zero (by omega) σ T
        simp only [finCongr_refl, Equiv.refl_apply, ht0] at hl
        rw [hl]
        have htr := modelTransPerm_apply p m (p ^ m) hp rfl v₀ 0
        simp only [finCongr_refl, Equiv.refl_apply, add_zero] at htr
        rw [htr]
      rw [h1] at hg0
      have := congrArg φ hg0; rw [hbij2, hφ0] at this; exact e.injective this
    have h0 := hτFun g v₀ σ T Tinv hT1 hT2 hgeq ⟨0, hM⟩
    have hτ0 : τ g ⟨0, hM⟩ = ⟨0, hM⟩ := by rw [hτ1]; rfl
    have hops0 : ops[0]'hM = (false, (idMatZMod p b, idMatZMod p b)) := by
      have hhd := List.head?_eq_getElem? (l := ops)
      rw [hops_head, List.getElem?_eq_getElem hM] at hhd
      exact Option.some.inj hhd.symm
    change (ops[(τ g ⟨0, hM⟩).1]'(τ g ⟨0, hM⟩).2).1 = _ ∧ (ops[(τ g ⟨0, hM⟩).1]'(τ g ⟨0, hM⟩).2).2.1 = _ at h0
    rw [hτ0, hops0] at h0
    have hsign : Perm.sign σ = 1 := by
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h
      · exact h
      · simp [h] at h0
    have hT_eq : T = idMatZMod p b := by
      have h := h0.2; rw [matMulZMod_id_right] at h; exact h.symm
    have hTinv_eq : Tinv = idMatZMod p b := by
      have := isIdMatZMod_eq_idMat hT1; rwa [hT_eq, matMulZMod_id_left] at this
    refine ⟨σ, Perm.mem_alternatingGroup.2 hsign, ?_⟩
    rw [hgeq, hv0, modelTransPerm_zero, one_mul, hT_eq, hTinv_eq]
  · -- `Nat.card τ.range ≤ M` via injectivity of `ρ ↦ ρ ⟨0, hM⟩` on `τ.range`!
    have hinj0 : Function.Injective (fun ρ : τ.range => ρ.1 ⟨0, hM⟩) := by
      rintro ⟨_, ⟨g₁, rfl⟩⟩ ⟨_, ⟨g₂, rfl⟩⟩ h0
      apply Subtype.ext; apply Equiv.ext; intro idx
      obtain ⟨v₁, σ₁, T₁, T₁', h11, h12, hg1⟩ := hG_lin g₁.1 g₁.2
      obtain ⟨v₂, σ₂, T₂, T₂', h21, h22, hg2⟩ := hG_lin g₂.1 g₂.2
      have h01 := hτFun g₁ v₁ σ₁ T₁ T₁' h11 h12 hg1 ⟨0, hM⟩
      have h02 := hτFun g₂ v₂ σ₂ T₂ T₂' h21 h22 hg2 ⟨0, hM⟩
      have hEq1 : (ops[(τ g₁ ⟨0, hM⟩).1]'(τ g₁ ⟨0, hM⟩).2) = ops[(τ g₂ ⟨0, hM⟩).1]'(τ g₂ ⟨0, hM⟩).2 := by
        congr 1; exact congrArg Fin.val h0
      have hops0 : ops[0]'hM = (false, (idMatZMod p b, idMatZMod p b)) := by
        have hhd := List.head?_eq_getElem? (l := ops)
        rw [hops_head, List.getElem?_eq_getElem hM] at hhd
        exact Option.some.inj hhd.symm
      have hε_eq : decide (Perm.sign σ₁ = -1) = decide (Perm.sign σ₂ = -1) := by
        have := (h01.1.symm.trans (congrArg Prod.fst hEq1)).trans h02.1
        simpa [hops0] using this
      have hT_eq : T₁ = T₂ := by
        have := (h01.2.symm.trans (congrArg (fun q => q.2.1) hEq1)).trans h02.2
        simpa [hops0, matMulZMod_id_right] using this
      have hi1 := hτFun g₁ v₁ σ₁ T₁ T₁' h11 h12 hg1 idx
      have hi2 := hτFun g₂ v₂ σ₂ T₂ T₂' h21 h22 hg2 idx
      exact hkey_inj _ _ (hi1.1.trans (by rw [hε_eq]; exact hi2.1.symm))
        (hi1.2.trans (by rw [hT_eq]; exact hi2.2.symm))
    have hle := Fintype.card_le_of_injective _ hinj0
    simpa [Nat.card_eq_fintype_card] using hle

end OuterEquivProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA

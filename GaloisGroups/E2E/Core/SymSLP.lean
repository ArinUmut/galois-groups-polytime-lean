import Mathlib
import GaloisGroups.E2E.Core.SymPoly
import GaloisGroups.E2E.Core.Values
import GaloisGroups.E2E.Interface.Contracts2

/-!
# Symmetric polynomials of straight-line expressions (B.6–B.8 with the SLP measure)

For straight-line programs `E_j` (`E2E.Interface.SLP`) the exponent `slpΔ E_j = (size + 1)² (deg + 1) + 1`
plays the role of `mvSize` in `SymPoly.lean`:

* `depth_le_length`: the depth of an SLP is at most its number of gates;
* `slp_val_le`, `slp_err`: at points `|x_i| ≤ 2^s`, the value has norm at most `2^{Δ(s+2)}`, and the
  approximate evaluation at precision `p` from inputs within `2^{-p}` is within `2^{-p} 2^{Δ(s+4)}`.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

/-- The exponent of an SLP. -/
def slpΔ {n : ℕ} (P : SLP n) : ℕ := (P.size + 1) ^ 2 * (P.deg + 1) + 1

section Depth

variable {n : ℕ}

theorem depth_scan_le :
    ∀ (gs : List (SLPGate n)) (ds : List ℕ), (∀ i, ds.getD i 0 ≤ i + 1) →
      ∀ i, (slpScan (fun ds g => g.depth ds) gs ds).getD i 0 ≤ i + 1
  | [], ds, h => h
  | g :: gs, ds, h => by
    rw [slpScan_cons]
    refine depth_scan_le gs _ fun i => ?_
    rw [getD_snoc]
    split_ifs with h1 h2
    · exact h i
    · subst h2
      have h3 : ∀ j, ds.getD j 0 ≤ ds.length := fun j => by
        by_cases hj : j < ds.length
        · exact (h j).trans (by omega)
        · rw [List.getD_eq_default _ _ (by omega)]; omega
      cases g with
      | const c => simp [SLPGate.depth]
      | var v => simp [SLPGate.depth]
      | add j k => have := h3 j; have := h3 k; simp only [SLPGate.depth]; omega
      | sub j k => have := h3 j; have := h3 k; simp only [SLPGate.depth]; omega
      | mul j k => have := h3 j; have := h3 k; simp only [SLPGate.depth]; omega
    · omega

theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ d ∈ l, d ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.foldr_cons]
    exact max_le (h d List.mem_cons_self) (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem depth_le_length (P : SLP n) : P.depth ≤ P.gates.length := by
  have key := depth_scan_le P.gates [] (fun i => by simp)
  have hlen := length_slpScan (fun ds g => g.depth ds) P.gates []
  unfold SLP.depth SLP.depths
  set l := slpScan (fun ds g => g.depth ds) P.gates []
  have : ∀ d ∈ l, d ≤ P.gates.length := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have := key i
    rw [List.getD_eq_getElem _ _ hi] at this
    simp only [l, hlen, List.length_nil, zero_add] at hi
    omega
  exact foldr_max_le this

theorem depth_le_size (P : SLP n) : P.depth ≤ P.size :=
  (depth_le_length P).trans (by unfold SLP.size; omega)

end Depth

section Bounds

variable {n : ℕ}

theorem norm_eval_le_of_values (P : SLP n) (x : Fin n → ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v ∈ P.values x, ‖v‖ ≤ B) : ‖P.eval x‖ ≤ B := by
  unfold SLP.eval
  rcases (P.values x).eq_nil_or_concat with h0 | ⟨L, b, hb⟩
  · rw [h0]; simpa using hB
  · have hmem : b ∈ P.values x := by rw [hb]; simp
    have hlast : (P.values x).getLastD 0 = b := by rw [hb]; simp
    rw [hlast]; exact h b hmem

theorem exp_val_le (S d s : ℕ) : (S + 1 + s) * d ≤ ((S + 1) ^ 2 * (d + 1) + 1) * (s + 2) := by
  have h0 : S + 1 + s ≤ (S + 1) * (s + 2) := by ring_nf; omega
  have h1 : S + 1 + s ≤ (S + 1) ^ 2 * (s + 2) :=
    h0.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _))
  have h2 : (S + 1 + s) * d ≤ (S + 1) ^ 2 * (s + 2) * (d + 1) := Nat.mul_le_mul h1 (by omega)
  calc (S + 1 + s) * d ≤ (S + 1) ^ 2 * (s + 2) * (d + 1) := h2
    _ ≤ (S + 1) ^ 2 * (s + 2) * (d + 1) + (s + 2) := Nat.le_add_right _ _
    _ = ((S + 1) ^ 2 * (d + 1) + 1) * (s + 2) := by ring

theorem exp_err_le (S D d s : ℕ) (hD : D ≤ S) :
    D * (2 + (S + 1 + s) * d) + 1 ≤ ((S + 1) ^ 2 * (d + 1) + 1) * (s + 4) := by
  have h1 : D * (2 + (S + 1 + s) * d) ≤ S * (2 + (S + 1 + s) * d) := Nat.mul_le_mul_right _ hD
  have a0 : S ≤ (S + 1) ^ 2 := (Nat.le_succ S).trans (Nat.le_self_pow (by norm_num) _)
  have a1 : 2 * S + 1 ≤ 4 * (S + 1) ^ 2 := by
    have : S + 1 ≤ (S + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have a2 : S * (S + 1) * d ≤ 4 * (S + 1) ^ 2 * d := by
    refine Nat.mul_le_mul_right _ ?_
    calc S * (S + 1) ≤ (S + 1) * (S + 1) := Nat.mul_le_mul_right _ (by omega)
      _ = (S + 1) ^ 2 := (sq _).symm
      _ ≤ 4 * (S + 1) ^ 2 := by omega
  have a3 : S * s * d ≤ (S + 1) ^ 2 * (d * s) := by
    calc S * s * d = S * (d * s) := by ring
      _ ≤ (S + 1) ^ 2 * (d * s) := Nat.mul_le_mul_right _ a0
  calc D * (2 + (S + 1 + s) * d) + 1 ≤ S * (2 + (S + 1 + s) * d) + 1 := by omega
    _ = (2 * S + 1) + S * (S + 1) * d + S * s * d := by ring
    _ ≤ 4 * (S + 1) ^ 2 + 4 * (S + 1) ^ 2 * d + (S + 1) ^ 2 * (d * s) := by omega
    _ ≤ 4 * (S + 1) ^ 2 + 4 * (S + 1) ^ 2 * d + (S + 1) ^ 2 * (d * s) +
        ((S + 1) ^ 2 * s + s + 4) := Nat.le_add_right _ _
    _ = ((S + 1) ^ 2 * (d + 1) + 1) * (s + 4) := by ring

/-- **Size of a value.** -/
theorem slp_val_le (P : SLP n) (x : Fin n → ℂ) {s : ℕ} (hx : ∀ i, ‖x i‖ ≤ 2 ^ s) :
    ‖P.eval x‖ ≤ 2 ^ (slpΔ P * (s + 2)) := by
  have h := SLP.norm_values_le_deg P x (R := 2 ^ s) (one_le_pow₀ (by norm_num)) hx
  refine (norm_eval_le_of_values P x (by positivity) h).trans ?_
  rw [← pow_add, ← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) (exp_val_le _ _ _)

/-- **Error of the approximate evaluation.** -/
theorem slp_err (P : SLP n) (x : Fin n → ℂ) (y : Fin n → ℚ × ℚ) {s p : ℕ}
    (hx : ∀ i, ‖x i‖ ≤ 2 ^ s) (hxy : ∀ i, ‖toC (y i) - x i‖ ≤ ((2 : ℝ) ^ p)⁻¹)
    (hp : slpΔ P * (s + 4) ≤ p) :
    ‖toC (P.evalApprox p y) - P.eval x‖ ≤ ((2 : ℝ) ^ p)⁻¹ * 2 ^ (slpΔ P * (s + 4)) := by
  set D := P.depth
  set S := P.size
  set d := P.deg
  have hD : D ≤ S := depth_le_size P
  have hE : (4 * (2 ^ (S + 1) * (2 : ℝ) ^ s) ^ d) ^ D * (((2 : ℝ) ^ p)⁻¹ + 2 ^ (-(p : ℤ))) =
      ((2 : ℝ) ^ p)⁻¹ * 2 ^ (D * (2 + (S + 1 + s) * d) + 1) := by
    rw [zpow_neg, zpow_natCast, ← pow_add, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num,
      ← pow_add, ← pow_mul, pow_succ]
    ring
  have hle : ((2 : ℝ) ^ p)⁻¹ * 2 ^ (D * (2 + (S + 1 + s) * d) + 1) ≤
      ((2 : ℝ) ^ p)⁻¹ * 2 ^ (slpΔ P * (s + 4)) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (exp_err_le S D d s hD))
      (by positivity)
  have hone : ((2 : ℝ) ^ p)⁻¹ * 2 ^ (slpΔ P * (s + 4)) ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) hp
  have h := SLP.norm_evalApprox_sub_eval_le_of_deg P x y p (R := 2 ^ s) (δ := ((2 : ℝ) ^ p)⁻¹)
    (one_le_pow₀ (by norm_num)) hx (by positivity) hxy (by rw [hE]; exact hle.trans hone)
  rw [hE] at h
  exact h.trans hle

end Bounds

/-! ### Magnitudes of the approximate values -/

section ApproxMag

variable {n : ℕ}

theorem toC_eq_zero_iff (z : ℚ × ℚ) : toC z = 0 ↔ z = (0, 0) := by
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp [toC] at h1 h2
    exact Prod.ext h1 h2
  · rintro rfl; exact toC_zero

theorem roundC_zero (p : ℕ) : GaloisGroups.E2E.roundC p ((0 : ℚ), (0 : ℚ)) = (0, 0) := by
  simp [GaloisGroups.E2E.roundC, roundGrid]

theorem norm_roundC_le (p : ℕ) (z : ℚ × ℚ) :
    ‖toC (GaloisGroups.E2E.roundC p z)‖ ≤ ‖toC z‖ + 1 := by
  have h1 := norm_toC_roundC_sub p z
  have h2 : (2 : ℝ) ^ (-(p : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have := norm_le_norm_add_norm_sub' (toC (GaloisGroups.E2E.roundC p z)) (toC z)
  linarith

/-- One gate: the bound `|w| ≤ C^deg - 1` propagates. -/
theorem gate_magA (p : ℕ) (y : Fin n → ℚ × ℚ) {C : ℝ} (hC : 2 ≤ C) (hy : ∀ i, ‖toC (y i)‖ + 2 ≤ C)
    (ws : List (ℚ × ℚ)) (es : List ℕ)
    (hinv : ∀ i, ‖toC (ws.getD i (0, 0))‖ ≤ C ^ es.getD i 0 - 1) (g : SLPGate n)
    (hc : ∀ c, g = .const c → ‖(c : ℂ)‖ + 1 ≤ C) :
    ‖toC (g.evalApprox p y ws)‖ ≤ C ^ g.deg es - 1 := by
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have hpow1 : ∀ m, (1 : ℝ) ≤ C ^ m := fun m => one_le_pow₀ hC1
  cases g with
  | const c =>
    simp only [SLPGate.evalApprox, SLPGate.deg, pow_one, toC_intCast]
    linarith [hc c rfl]
  | var i =>
    simp only [SLPGate.evalApprox, SLPGate.deg, pow_one]
    linarith [norm_roundC_le p (y i), hy i]
  | add j k =>
    simp only [SLPGate.evalApprox, SLPGate.deg]
    set m := max (es.getD j 0) (es.getD k 0)
    have ha := (hinv j).trans (by linarith [pow_le_pow_right₀ hC1 (le_max_left (es.getD j 0)
      (es.getD k 0))] : C ^ es.getD j 0 - 1 ≤ C ^ m - 1)
    have hb := (hinv k).trans (by linarith [pow_le_pow_right₀ hC1 (le_max_right (es.getD j 0)
      (es.getD k 0))] : C ^ es.getD k 0 - 1 ≤ C ^ m - 1)
    have h := norm_roundC_le p (caddQ (ws.getD j (0, 0)) (ws.getD k (0, 0)))
    rw [toC_caddQ] at h
    have hab := norm_add_le (toC (ws.getD j (0, 0))) (toC (ws.getD k (0, 0)))
    rw [pow_succ]
    nlinarith [hpow1 m]
  | sub j k =>
    simp only [SLPGate.evalApprox, SLPGate.deg]
    set m := max (es.getD j 0) (es.getD k 0)
    have ha := (hinv j).trans (by linarith [pow_le_pow_right₀ hC1 (le_max_left (es.getD j 0)
      (es.getD k 0))] : C ^ es.getD j 0 - 1 ≤ C ^ m - 1)
    have hb := (hinv k).trans (by linarith [pow_le_pow_right₀ hC1 (le_max_right (es.getD j 0)
      (es.getD k 0))] : C ^ es.getD k 0 - 1 ≤ C ^ m - 1)
    have h := norm_roundC_le p (csubQ (ws.getD j (0, 0)) (ws.getD k (0, 0)))
    rw [toC_csubQ] at h
    have hab := norm_sub_le (toC (ws.getD j (0, 0))) (toC (ws.getD k (0, 0)))
    rw [pow_succ]
    nlinarith [hpow1 m]
  | mul j k =>
    simp only [SLPGate.evalApprox, SLPGate.deg]
    set da := es.getD j 0
    set db := es.getD k 0
    have ha : ‖toC (ws.getD j (0, 0))‖ ≤ C ^ da - 1 := hinv j
    have hb : ‖toC (ws.getD k (0, 0))‖ ≤ C ^ db - 1 := hinv k
    rcases Nat.eq_zero_or_pos da with h0 | h0
    · have hz : toC (ws.getD j (0, 0)) = 0 := by
        rw [h0, pow_zero, sub_self] at ha; exact norm_le_zero_iff.1 ha
      rw [toC_eq_zero_iff] at hz
      rw [hz]
      have : cmulQ ((0 : ℚ), (0 : ℚ)) (ws.getD k (0, 0)) = (0, 0) := by simp [cmulQ]
      rw [this, roundC_zero, toC_zero, norm_zero]
      linarith [hpow1 (da + db)]
    rcases Nat.eq_zero_or_pos db with h1 | h1
    · have hz : toC (ws.getD k (0, 0)) = 0 := by
        rw [h1, pow_zero, sub_self] at hb; exact norm_le_zero_iff.1 hb
      rw [toC_eq_zero_iff] at hz
      rw [hz]
      have : cmulQ (ws.getD j (0, 0)) ((0 : ℚ), (0 : ℚ)) = (0, 0) := by simp [cmulQ]
      rw [this, roundC_zero, toC_zero, norm_zero]
      linarith [hpow1 (da + db)]
    have h := norm_roundC_le p (cmulQ (ws.getD j (0, 0)) (ws.getD k (0, 0)))
    rw [toC_cmulQ, norm_mul] at h
    have hCa : C ≤ C ^ da := le_self_pow₀ hC1 (by omega)
    have hCb : C ≤ C ^ db := le_self_pow₀ hC1 (by omega)
    have hm := mul_le_mul ha hb (norm_nonneg _) (by linarith)
    rw [pow_add]
    nlinarith

theorem scan_magA (p : ℕ) (y : Fin n → ℚ × ℚ) {C : ℝ} (hC : 2 ≤ C)
    (hy : ∀ i, ‖toC (y i)‖ + 2 ≤ C) :
    ∀ (gs : List (SLPGate n)) (ws : List (ℚ × ℚ)) (es : List ℕ), es.length = ws.length →
      (∀ c, SLPGate.const c ∈ gs → ‖(c : ℂ)‖ + 1 ≤ C) →
      (∀ i, ‖toC (ws.getD i (0, 0))‖ ≤ C ^ es.getD i 0 - 1) →
      ∀ i, ‖toC ((slpScan (fun ws g => g.evalApprox p y ws) gs ws).getD i (0, 0))‖ ≤
        C ^ (slpScan (fun es g => g.deg es) gs es).getD i 0 - 1
  | [], ws, es, _, _, hinv => hinv
  | g :: gs, ws, es, hl, hc, hinv => by
    simp only [slpScan_cons]
    refine scan_magA p y hC hy gs _ _ (by simp [hl]) (fun c h => hc c (List.mem_cons_of_mem _ h)) ?_
    intro i
    rw [getD_snoc, getD_snoc, hl]
    split_ifs with h1 h2
    · exact hinv i
    · exact gate_magA p y hC hy ws es hinv g fun c hgc => hc c (by rw [hgc]; exact List.mem_cons_self)
    · simp [toC_zero]

/-- **Magnitude of an approximate value**: `|evalApprox p y| ≤ C^deg - 1` when the constants and
the inputs are below `C - 1` and `C - 2`. -/
theorem norm_evalApprox_le (P : SLP n) (p : ℕ) (y : Fin n → ℚ × ℚ) {C : ℝ} (hC : 2 ≤ C)
    (hy : ∀ i, ‖toC (y i)‖ + 2 ≤ C) (hc : ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ + 1 ≤ C) :
    ‖toC (P.evalApprox p y)‖ ≤ C ^ P.deg - 1 := by
  have hC1 : (1 : ℝ) ≤ C := by linarith
  have key := scan_magA p y hC hy P.gates [] [] rfl hc (fun i => by simp [toC_zero])
  have hlen1 := length_slpScan (fun ws g => g.evalApprox p y ws) P.gates []
  have hlen2 := length_slpScan (fun es g => g.deg es) P.gates []
  unfold SLP.evalApprox SLP.approxValues SLP.deg SLP.degs
  rw [getLastD_eq_getD]
  refine (key _).trans ?_
  have := getD_le_foldr_max (slpScan (fun es g => g.deg es) P.gates [])
    ((slpScan (fun ws g => g.evalApprox p y ws) P.gates []).length - 1)
  linarith [pow_le_pow_right₀ hC1 this]

end ApproxMag

/-! ### The program -/

/-- The precision of `symPolySLPP`. -/
def slpPrec (f : ℤ[X]) (E : List (SLP f.natDegree)) : ℕ :=
  symExp E.length (E.map slpΔ).sum (polySize f)

/-- **`∏_j (X - E_j(α))` for straight-line expressions** (B.6–B.8).

Uncharged local steps:
* `SLP.evalApprox (slpPrec f E)` of each `E_j` at the labelled approximations: one rounded complex
  operation per gate, `Σ_j size E_j` in all, charged by `stepsP (Σ_j size E_j)`; the values lie on
  the grid `2^{-P}(ℤ + ℤi)`. -/
def symPolySLPP (f : ℤ[X]) (a : List (ℚ × ℚ)) (E : List (SLP f.natDegree)) : GProg ℤ[X] := do
  let c ← labApproxP f a (slpPrec f E)
  stepsP ((E.map SLP.size).sum)
  let pc ← prodLinP (E.map fun P => P.evalApprox (slpPrec f E) fun i => c.getD i (0, 0))
  let zs ← roundListP pc
  pure (intPoly zs)

variable {O : GOracle}

theorem run_symPolySLPP (hO : Level0Spec O) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (E : List (SLP f.natDegree)) :
    (symPolySLPP f a E).run O = intPoly ((prodLin (E.map fun P => P.evalApprox (slpPrec f E)
      fun i => ((labApproxP f a (slpPrec f E)).run O).getD i (0, 0))).map fun z => round z.1) := by
  simp only [symPolySLPP, Prog.run_bind, run_prodLinP hO, run_roundListP hO, Prog.run_pure']

theorem slpΔ_le_sum {n : ℕ} {E : List (SLP n)} {P : SLP n} (h : P ∈ E) :
    slpΔ P ≤ (E.map slpΔ).sum :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- **Correctness of `symPolySLPP`.** -/
theorem symPolySLP_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (E : List (SLP f.natDegree))
    (hstab : ∀ π ∈ GalLab f ℓ, (E.map fun P => slpVal ℓ (P.relabel π) : Multiset ℂ) =
      (E.map (slpVal ℓ) : Multiset ℂ)) :
    ((symPolySLPP f a E).run O).map (Int.castRingHom ℂ) =
      (E.map fun P => X - C (slpVal ℓ P)).prod := by
  have ⟨hm, hirr, _, _⟩ := hg
  have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hirr).separable
  set E' := E.map SLP.toMvPolynomial
  have hstab' : ∀ π ∈ GalLab f ℓ, (E'.map fun Ej => exprVal ℓ (MvPolynomial.rename π Ej) :
      Multiset ℂ) = (E'.map (exprVal ℓ) : Multiset ℂ) := by
    intro π hπ
    have h := hstab π hπ
    simp only [E', List.map_map]
    convert h using 2
    · congr 1; funext P; exact (slpVal_relabel_eq_exprVal_rename ℓ P π).symm
    · congr 1; funext P; exact (slpVal_eq_exprVal ℓ P).symm
  obtain ⟨R, -, hR⟩ := exists_int_poly_of_stable hm hsep ℓ E' hstab'
  have hR' : R.map (Int.castRingHom ℂ) = (E.map fun P => X - C (slpVal ℓ P)).prod := by
    rw [hR, List.map_map]
    congr 1
    refine List.map_congr_left fun P _ => ?_
    simp [slpVal_eq_exprVal]
  have hPΔ' : (E.map slpΔ).sum * (polySize f + 4) ≤ slpPrec f E := by
    simp only [slpPrec, symExp]; omega
  set P := slpPrec f E
  set c := (labApproxP f a P).run O
  obtain ⟨-, hc⟩ := labApprox_spec hO hg P
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  set vals := E.map fun Q => Q.evalApprox P y
  rw [run_symPolySLPP hO, intPoly_round_eq, length_prodLin, List.length_map, Nat.add_sub_cancel,
    cpoly_prodLin]
  set M := E.length
  set Δ := (E.map slpΔ).sum
  set s := polySize f
  set e : Fin M → ℂ := fun i => slpVal ℓ E[i]
  set e' : Fin M → ℂ := fun i => toC (E[i].evalApprox P y)
  have hval : (vals.map fun z => X - C (toC z)).prod = ∏ i ∈ Finset.univ, (X - C (e' i)) := by
    rw [List.map_map, list_prod_eq_fin_prod]
    rfl
  have hRf : R.map (Int.castRingHom ℂ) = ∏ i ∈ Finset.univ, (X - C (e i)) := by
    rw [hR', list_prod_eq_fin_prod]
  rw [hval]
  have hcard : (Finset.univ : Finset (Fin M)).card = M := by simp
  have hroot : ∀ k, ‖(ℓ k : ℂ)‖ ≤ 2 ^ s := fun k => norm_root_le hm (ℓ k).2
  have hbnd : ∀ i ∈ (Finset.univ : Finset (Fin M)), ‖e i‖ ≤ 2 ^ (Δ * (s + 2)) := by
    intro i _
    have hΔi : slpΔ E[i] ≤ Δ := slpΔ_le_sum (List.getElem_mem i.2)
    refine (slp_val_le E[i] (fun k => (ℓ k : ℂ)) hroot).trans ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ hΔi)
  have hPΔ : Δ * (s + 4) ≤ P := hPΔ'
  have herr : ∀ i ∈ (Finset.univ : Finset (Fin M)),
      ‖e' i - e i‖ ≤ ((2 : ℝ) ^ P)⁻¹ * 2 ^ (Δ * (s + 4)) := by
    intro i _
    have hΔi : slpΔ E[i] ≤ Δ := slpΔ_le_sum (List.getElem_mem i.2)
    have hxy : ∀ k, ‖toC (y k) - (ℓ k : ℂ)‖ ≤ ((2 : ℝ) ^ P)⁻¹ := fun k => by
      have := (hc k).le
      rwa [zpow_neg, zpow_natCast] at this
    have hp : slpΔ E[i] * (s + 4) ≤ P := (Nat.mul_le_mul_right _ hΔi).trans hPΔ
    refine (slp_err E[i] (fun k => (ℓ k : ℂ)) y hroot hxy hp).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ hΔi)) (by positivity)
  have hsmall := rounding_condition M Δ s P le_rfl
  rw [← hcard] at hsmall
  have key := roundPoly_prod_eq Finset.univ e e' hRf (by positivity) (by positivity) hbnd herr
    hsmall
  rw [hcard] at key
  rw [key, hR']

/-! ### Sizes and cost -/

section Cost

theorem norm_toC_le_two_pow' (z : ℚ × ℚ) : ‖toC z‖ ≤ 2 ^ approxSize z := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_le_two_pow_ratSize z.1
  have h2 := abs_le_two_pow_ratSize z.2
  have r1 : 1 ≤ ratSize z.1 := by unfold ratSize bitLen; omega
  have r2 : 1 ≤ ratSize z.2 := by unfold ratSize bitLen; omega
  have e1 : (2 : ℝ) ≤ 2 ^ ratSize z.1 := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) r1
  have e2 : (2 : ℝ) ≤ 2 ^ ratSize z.2 := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) r2
  simp only [toC]
  unfold approxSize
  rw [pow_add]
  nlinarith

theorem den_evalApprox_dvd {n : ℕ} (P : SLP n) (p : ℕ) (y : Fin n → ℚ × ℚ) :
    (P.evalApprox p y).1.den ∣ 2 ^ p ∧ (P.evalApprox p y).2.den ∣ 2 ^ p := by
  unfold SLP.evalApprox
  rcases (P.approxValues p y).eq_nil_or_concat with h0 | ⟨L, b, hb⟩
  · rw [h0]; simp
  · have hlast : (P.approxValues p y).getLastD (0, 0) = b := by rw [hb]; simp
    rw [hlast]
    exact SLP.den_dvd_of_mem_approxValues P p y b (by rw [hb]; simp)

theorem constBits_le_size {n : ℕ} (P : SLP n) {c : ℤ} (hc : SLPGate.const c ∈ P.gates) :
    bitLen c ≤ P.size := by
  have : bitLen c ≤ (P.gates.map SLPGate.constBits).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨_, hc, rfl⟩)
  unfold SLP.size; omega

/-- Values `q` on the grid `2^{-p}` with `|q| ≤ 2^m` are `Small (2^p) 1 m`. -/
theorem small_of_dyadic (q : ℚ) (p m : ℕ) (hq : q.den ∣ 2 ^ p) (hm : |q| ≤ 2 ^ m) :
    Small (2 ^ p) 1 m q := by
  obtain ⟨k, hk⟩ := hq
  refine ⟨⟨q.num * k, ?_⟩, hm⟩
  have hk' : ((2 : ℚ) ^ p) = (q.den : ℚ) * k := by exact_mod_cast hk
  rw [pow_one]
  push_cast
  rw [hk', ← mul_assoc, Rat.mul_den_eq_num]

/-- **Size invariant of the approximate values.** If the inputs have bit size at most `W`, the
value of `P` at precision `p` is `CSmall (2^p) 1 ((S + W + 2) d)` for `S ≥ size P`, `d ≥ deg P`. -/
theorem cSmall_evalApprox {n : ℕ} (P : SLP n) (p : ℕ) (y : Fin n → ℚ × ℚ) {W S d : ℕ}
    (hy : ∀ i, approxSize (y i) ≤ W) (hS : P.size ≤ S) (hd : P.deg ≤ d) :
    CSmall (2 ^ p) 1 ((S + W + 2) * d) (P.evalApprox p y) := by
  set C : ℝ := 2 ^ (S + W + 2)
  have hC : (2 : ℝ) ≤ C := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ C := pow_le_pow_right₀ (by norm_num) (by omega)
  have hy' : ∀ i, ‖toC (y i)‖ + 2 ≤ C := fun i => by
    have h1 := norm_toC_le_two_pow' (y i)
    have h2 : (2 : ℝ) ^ approxSize (y i) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) (hy i)
    have h3 : (2 : ℝ) ^ W * 4 ≤ C := by
      simp only [C]
      calc (2 : ℝ) ^ W * 4 = 2 ^ (W + 2) := by rw [pow_add]; norm_num
        _ ≤ 2 ^ (S + W + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (1 : ℝ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
    nlinarith
  have hc : ∀ c, SLPGate.const c ∈ P.gates → ‖(c : ℂ)‖ + 1 ≤ C := fun c hc => by
    have h1 := SLP.abs_le_two_pow_bitLen c
    have h2 : (2 : ℝ) ^ bitLen c ≤ 2 ^ S :=
      pow_le_pow_right₀ (by norm_num) ((constBits_le_size P hc).trans hS)
    have h3 : (2 : ℝ) ^ S * 2 ≤ C := by
      simp only [C]; rw [pow_add, pow_add, pow_succ]
      have : (1 : ℝ) ≤ 2 ^ W := one_le_pow₀ (by norm_num)
      have : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
      nlinarith
    have : (1 : ℝ) ≤ 2 ^ S := one_le_pow₀ (by norm_num)
    nlinarith
  have hmag := norm_evalApprox_le P p y hC hy' hc
  have hmag' : ‖toC (P.evalApprox p y)‖ ≤ 2 ^ ((S + W + 2) * d) := by
    refine hmag.trans ?_
    have : C ^ P.deg ≤ 2 ^ ((S + W + 2) * d) := by
      simp only [C]; rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hd)
    linarith
  obtain ⟨h1, h2⟩ := den_evalApprox_dvd P p y
  refine ⟨small_of_dyadic _ p _ h1 ?_, small_of_dyadic _ p _ h2 ?_⟩
  · have : |((P.evalApprox p y).1 : ℝ)| ≤ 2 ^ ((S + W + 2) * d) := by
      refine le_trans ?_ hmag'
      have := Complex.abs_re_le_norm (toC (P.evalApprox p y))
      simpa [toC] using this
    exact_mod_cast this
  · have : |((P.evalApprox p y).2 : ℝ)| ≤ 2 ^ ((S + W + 2) * d) := by
      refine le_trans ?_ hmag'
      have := Complex.abs_im_le_norm (toC (P.evalApprox p y))
      simpa [toC] using this
    exact_mod_cast this

theorem slpΔ_le {n : ℕ} (P : SLP n) {X : ℕ} (h : slpMeasure P ≤ X) :
    slpΔ P ≤ (X + 1) ^ 2 * (X + 1) + 1 := by
  unfold slpΔ
  unfold slpMeasure at h
  have e1 : (P.size + 1) ^ 2 ≤ (X + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have e2 := Nat.mul_le_mul e1 (by omega : P.deg + 1 ≤ X + 1)
  omega

theorem sum_slpΔ_le {n : ℕ} (E : List (SLP n)) {X : ℕ} (hM : E.length ≤ X)
    (h : (E.map slpMeasure).sum ≤ X) :
    (E.map slpΔ).sum ≤ X * ((X + 1) ^ 2 * (X + 1) + 1) := by
  have hs := List.sum_le_card_nsmul (E.map slpΔ) ((X + 1) ^ 2 * (X + 1) + 1) fun d hd => by
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hd
    exact slpΔ_le P ((List.le_sum_of_mem (List.mem_map_of_mem hP)).trans h)
  rw [List.length_map, smul_eq_mul] at hs
  exact hs.trans (Nat.mul_le_mul_right _ hM)

variable {O : GOracle}

/-- **Output size and cost of `symPolySLPP`**, polynomial in `n + size f + size a + |E| + Σ (size +
deg)`. -/
theorem symPolySLP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a (E : List (SLP f.natDegree)),
      polySize ((symPolySLPP f a E).run O) ≤
          K * (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + 2) ^ K ∧
        (symPolySLPP f a E).cost O ≤
          K * (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labApprox_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let ΔB : ℕ → ℕ := fun X => X * ((X + 1) ^ 2 * (X + 1) + 1)
  let SP : ℕ → ℕ := fun X => symExp X (ΔB X) X
  let E' : ℕ → ℕ := fun X => (X + SP X) + matchExp (X + SP X) (X + SP X + 2) + 2
  let W : ℕ → ℕ := fun X => KA * (X + E' X + 2) ^ KA + 12
  let m : ℕ → ℕ := fun X => (X + W X + 2) * X
  let S1 : ℕ → ℕ := fun X => prodSize X 1 (m X) (SP X)
  let S2 : ℕ → ℕ := fun X => 1 + X * (m X + 2) + 2 * (X * SP X) + 4
  let G : ℕ → ℕ := fun X => K₁ * (X + SP X + 2) ^ K₁ + (X * (K₀ * 3 ^ K₀) +
    (X * (8 * (X + 1)) * (K₀ * (S1 X + 2) ^ K₀) + (X + 1) * (K₀ * (S2 X + 2) ^ K₀))) +
    ((X + 1) * (S2 X + 1) + 2)
  have hΔB : PolyB ΔB := polyB_mul polyB_id (polyB_add (polyB_mul (polyB_pow (polyB_add polyB_id
    (polyB_const 1)) 2) (polyB_add polyB_id (polyB_const 1))) (polyB_const 1))
  have hSP : PolyB SP := by
    have := polyB_add (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1))
      (polyB_add (polyB_mul hΔB (polyB_add polyB_id (polyB_const 2))) (polyB_const 3)))
      (polyB_mul hΔB (polyB_add polyB_id (polyB_const 4)))) (polyB_const 2)
    exact polyB_mono this fun X => by simp only [SP, symExp]; omega
  have hXS : PolyB fun X => X + SP X := polyB_add polyB_id hSP
  have hE' : PolyB E' := polyB_add (polyB_add hXS (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun X => X + SP X) polyB_matchExp hXS)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hm : PolyB m := polyB_mul (polyB_add (polyB_add polyB_id hW) (polyB_const 2)) polyB_id
  have hS1 : PolyB S1 := by
    have := polyB_mul (polyB_const 2) (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_add (polyB_const 1) (polyB_mul polyB_id (polyB_add hm (polyB_const 2)))) hm)
      (polyB_const 1)) (polyB_mul (polyB_const 2) (polyB_mul (polyB_mul (polyB_add polyB_id
        (polyB_const 1)) (polyB_const 1)) hSP))) (polyB_const 4))
    exact polyB_mono this fun X => le_rfl
  have hS2 : PolyB S2 := polyB_add (polyB_add (polyB_add (polyB_const 1) (polyB_mul polyB_id
    (polyB_add hm (polyB_const 2)))) (polyB_mul (polyB_const 2) (polyB_mul polyB_id hSP)))
    (polyB_const 4)
  have hG : PolyB G := polyB_add (polyB_add (polyB_mul (polyB_const K₁) (polyB_pow
    (polyB_add hXS (polyB_const 2)) K₁)) (polyB_add (polyB_mul polyB_id (polyB_const _))
      (polyB_add (polyB_mul (polyB_mul polyB_id (polyB_mul (polyB_const 8) (polyB_add polyB_id
        (polyB_const 1)))) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS1
          (polyB_const 2)) K₀))) (polyB_mul (polyB_add polyB_id (polyB_const 1))
            (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hS2 (polyB_const 2)) K₀))))))
    (polyB_add (polyB_mul (polyB_add polyB_id (polyB_const 1)) (polyB_add hS2 (polyB_const 1)))
      (polyB_const 2))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a E => ?_⟩
  set X := f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum
  have hKX := hK X
  have hM : E.length ≤ X := by omega
  have hin : inSize f a ≤ X := by omega
  have hps : polySize f ≤ X := by unfold inSize at hin; omega
  have hmeas : (E.map slpMeasure).sum ≤ X := by omega
  have hmemX : ∀ Q ∈ E, Q.size ≤ X ∧ Q.deg ≤ X := fun Q hQ => by
    have h1 := List.le_sum_of_mem (List.mem_map_of_mem (f := slpMeasure) hQ)
    have h2 : Q.size + Q.deg = slpMeasure Q := rfl
    omega
  have hP : slpPrec f E ≤ SP X :=
    symExp_mono hM (sum_slpΔ_le E hM hmeas) hps
  set P := slpPrec f E
  set c := (labApproxP f a P).run O
  set P' := matchPrec f a P
  have hP' : P' ≤ E' X := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := X + SP X)
      (T := inSize f a + P + 2) (T' := X + SP X + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ c, approxSize w ≤ KA * (X + E' X + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (X + E' X + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  set y : Fin f.natDegree → ℚ × ℚ := fun i => c.getD i (0, 0)
  have hy : ∀ i, approxSize (y i) ≤ W X := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  set vals := E.map fun Q => Q.evalApprox P y
  have hvlen : vals.length = E.length := List.length_map _
  have hvals : ∀ v ∈ vals, CSmall (2 ^ P) 1 (m X) v := by
    intro v hv
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.1 hv
    exact cSmall_evalApprox Q P y hy (hmemX Q hQ).1 (hmemX Q hQ).2
  have hD0 : 0 < 2 ^ P := by positivity
  have hDd : 2 ^ P ≤ 2 ^ SP X := Nat.pow_le_pow_right (by norm_num) hP
  have hpc := cSmall_prodLin vals hvals
  rw [hvlen] at hpc
  have hround : ∀ z ∈ prodLin vals, ratSize z.1 ≤ S2 X := by
    intro z hz
    have h := ratSize_le_of_small hD0 hDd (hpc z hz).1
    have e1 : E.length * 1 ≤ X := by omega
    have e2 : 1 + E.length * (m X + 2) ≤ 1 + X * (m X + 2) := by
      have := Nat.mul_le_mul_right (m X + 2) hM; omega
    have e3 : E.length * 1 * SP X ≤ X * SP X := Nat.mul_le_mul_right _ e1
    simp only [S2]; omega
  constructor
  · -- output size
    rw [run_symPolySLPP hO]
    refine (polySize_intPoly_le _).trans ?_
    have hz : ∀ z ∈ prodLin vals, bitLen (round z.1) ≤ S2 X + 1 := fun z hz =>
      (bitLen_round_le z.1).trans (by have := hround z hz; omega)
    have hsum := List.sum_le_sum (l := prodLin vals) (f := fun z => bitLen (round z.1))
      (g := fun _ => S2 X + 1) hz
    rw [List.map_map] at *
    simp only [List.map_const', List.sum_replicate, smul_eq_mul, length_prodLin, hvlen] at hsum
    have : (E.length + 1) * (S2 X + 1) ≤ (X + 1) * (S2 X + 1) := Nat.mul_le_mul_right _ (by omega)
    change ((prodLin vals).map (bitLen ∘ fun z => round z.1)).sum + 2 ≤ _
    have e : ((prodLin vals).map (bitLen ∘ fun z => round z.1)).sum =
        ((prodLin vals).map fun z => bitLen (round z.1)).sum := rfl
    refine le_trans ?_ hKX
    simp only [G]
    omega
  · -- cost
    have hc1 : (labApproxP f a P).cost O ≤ K₁ * (X + SP X + 2) ^ K₁ :=
      (hK₁ f a P).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc2 : (stepsP (E.map SLP.size).sum).cost O ≤ X * (K₀ * 3 ^ K₀) := by
      refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
      have : (E.map SLP.size).sum ≤ (E.map slpMeasure).sum :=
        List.sum_le_sum fun Q _ => by
          have h2 : Q.size + Q.deg = slpMeasure Q := rfl
          omega
      omega
    have hc3 : (prodLinP vals).cost O ≤ (X * (8 * (X + 1))) * (K₀ * (S1 X + 2) ^ K₀) := by
      refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
      · refine allQ_mono O (fun q hq => ?_) _ (allQ_prodLinP hO hD0 hDd vals hvals)
        have := prodSize_mono (M := vals.length) (M' := X) (K := 1) (K' := 1) (Me := m X)
          (Me' := m X) (d := SP X) (d' := SP X) (by omega) le_rfl le_rfl le_rfl
        simp only [S1]; omega
      · refine (queries_prodLinP vals).trans ?_
        rw [hvlen]
        exact Nat.mul_le_mul hM (Nat.mul_le_mul_left _ (by omega))
    have hc4 : (roundListP (prodLin vals)).cost O ≤ (X + 1) * (K₀ * (S2 X + 2) ^ K₀) := by
      refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
      · rw [roundListP, allQ_mapM]
        intro z hz
        change Query.size (.prim (.qround z.1)) ≤ S2 X ∧ True
        exact ⟨by simp only [Query.size, PrimOp.size]; exact hround z hz, trivial⟩
      · rw [queries_roundListP, length_prodLin, hvlen]; omega
    simp only [symPolySLPP, Prog.cost_bind, Prog.cost_pure', run_prodLinP hO]
    change (labApproxP f a P).cost O + ((stepsP (E.map SLP.size).sum).cost O +
      ((prodLinP vals).cost O + ((roundListP (prodLin vals)).cost O + 0))) ≤ _
    refine le_trans ?_ hKX
    simp only [G]
    omega

end Cost

/-! ### The contract -/

/-- **`IsSymPolySLPAlg` with the number of expressions in the measure.** The predicate of
`Contracts2` bounds output size and cost by a polynomial in `n + inSize f a + Σ_j slpMeasure E_j`; a
program without gates has `slpMeasure = 0` and value `0`, so `E = [⟨[]⟩, …, ⟨[]⟩]` (`N` copies) has
measure `0` while `∏_j (X - E_j(α)) = X^N` has size `N + 2`. The corrected measure adds `|E|`; the
correctness clause is the one of `IsSymPolySLPAlg`. -/
def IsSymPolySLPAlgL (prog : SymPolySLPProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ (E : List (SLP f.natDegree)), GoodInput f a ℓ →
      (∀ π ∈ GalLab f ℓ, (E.map fun P => slpVal ℓ (P.relabel π) : Multiset ℂ) =
        (E.map (slpVal ℓ) : Multiset ℂ)) →
      ((prog f a E).run O).map (Int.castRingHom ℂ) = (E.map fun P => X - C (slpVal ℓ P)).prod) ∧
    (AnsSizeBound O → ∃ K : ℕ,
      (∀ f a E, polySize ((prog f a E).run O) ≤
        K * (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + 2) ^ K) ∧
      ∀ f a E, (prog f a E).cost O ≤
        K * (f.natDegree + inSize f a + E.length + (E.map slpMeasure).sum + 2) ^ K)

/-- **Contract `IsSymPolySLPAlg`** (corrected measure) for `symPolySLPP`. -/
theorem symPolySLPP_isSymPolySLPAlgL : IsSymPolySLPAlgL symPolySLPP := by
  intro O hO
  refine ⟨fun f a ℓ E hg hstab => symPolySLP_spec hO hg E hstab, fun hA => ?_⟩
  obtain ⟨K, hK⟩ := symPolySLP_cost hO hA
  exact ⟨K, fun f a E => (hK f a E).1, fun f a E => (hK f a E).2⟩

end GaloisGroups.E2E.Core
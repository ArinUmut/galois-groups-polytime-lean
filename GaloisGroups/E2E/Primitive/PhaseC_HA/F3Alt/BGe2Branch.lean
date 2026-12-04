import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.ModelBridge
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Recog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcV
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterCert

set_option autoImplicit false

/-!
# `F3.alt` `b ≥ 2` Branch (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Branch`)

Computable `f3AltBGe2ModelP` and `f3AltBGe2P`, plus the QRH-free branch theorem
`f3AltBGe2P_isHABranchQRHFreeAlg`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `f3AltBGe2ModelP` and `f3AltBGe2P` -/

/-- Run `F3.alt` `b ≥ 2` two-graph tensor recognition, `(A_c, V)` certification, and outer recovery
on a single candidate `(Γ, Γ_diag, b, c)`.

Uncharged local steps:
* `primePowerDecomp`, `alignTensorModel`, coordinate transport: charged by `stepsP (f.natDegree * f.natDegree + 1)`;
* `certAcVP` and `buildPOutGeneralP`: charged by their own oracle queries and `stepsP`. -/
def f3AltBGe2ModelP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K₀ : NFData)
    (Γ Γ_diag : GraphData) (b c : ℕ) :
    GProg (Option (List (Perm (Fin f.natDegree)))) :=
  match primePowerDecomp f.natDegree with
  | none => pure none
  | some (p, m_tot) =>
    if hp : 2 ≤ p then
      if hb : 2 ≤ b then
        if hc : 10 ≤ c then
          if hdim : altDim p c * b = m_tot then
            if hn : f.natDegree = p ^ (altDim p c * b) then
              if hΓN : Γ.N = p ^ (altDim p c * b) then
                if hΓdN : Γ_diag.N = p ^ (altDim p c * b) then
                  if !acvParamsOk p c b then
                    pure none
                  else do
                    stepsP (f.natDegree * f.natDegree + 1)
                    match alignTensorModel Γ Γ_diag p c b hp hc hb hΓN hΓdN with
                    | none => pure none
                    | some (_, _, φ_Γ, φ_inv_Γ) =>
                      let φ : Fin f.natDegree → Fin (p ^ (altDim p c * b)) := fun u =>
                        φ_Γ (finCongr (hn.trans hΓN.symm) u)
                      let φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree := fun x =>
                        finCongr (hΓN.trans hn.symm) (φ_inv_Γ x)
                      let hpos : 0 < f.natDegree := by rw [hn]; exact Nat.pow_pos (by omega)
                      if !(φ ⟨0, hpos⟩ == zvecEquivFin p (altDim p c * b) hp 0) then
                        pure none
                      else do
                        let ok ← certAcVP f a K₀ p c b hp hc (by omega) hn φ_inv
                        if !ok then
                          pure none
                        else
                          buildPOutGeneralP f a K₀ p c b hp hc (by omega) hn φ φ_inv
                else pure none
              else pure none
            else pure none
          else pure none
        else pure none
      else pure none
    else pure none

/-- QRH-free `F3.alt` `b ≥ 2` branch program.

Uncharged local steps:
* `frontEnd`, `mkK0P`, `symOrbitalGraphsP`, and `firstSomeM` calls to `f3AltBGe2ModelP`: charged by
  their oracle queries and `stepsP`. -/
def f3AltBGe2P (frontEnd : BranchProg) (_galExp : PrimProg) : BranchProg := fun f a => do
  match ← frontEnd f a with
  | some gens => pure (some gens)
  | none =>
    match primePowerDecomp f.natDegree with
    | none => pure none
    | some (_, m_tot) =>
      let K₀ ← mkK0P f a
      let graphs ← symOrbitalGraphsP f a
      let bList : List ℕ :=
        (List.range (m_tot + 1)).filter fun b => decide (2 ≤ b) && decide (b ∣ m_tot) && decide (2 * b < m_tot / b)
      let cands : List (GraphData × GraphData × ℕ × ℕ) :=
        graphs.flatMap fun Γ =>
          graphs.flatMap fun Γ_diag =>
            bList.flatMap fun b =>
              [m_tot / b + 1, m_tot / b + 2].map fun c => (Γ, Γ_diag, b, c)
      firstSomeM (fun q => f3AltBGe2ModelP f a K₀ q.1 q.2.1 q.2.2.1 q.2.2.2) cands

section BGe2BranchComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3AltBGe2ModelP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3AltBGe2P
end BGe2BranchComputable

/-! ### Section 2: `b ≥ 2` soundness, completeness, cost, and `f3AltBGe2P_isHABranchQRHFreeAlg` -/

noncomputable section BGe2BranchProofs

/-- Soundness of `f3AltBGe2ModelP` on any pair of `GalLab f ℓ`-invariant graphs `(Γ, Γ_diag)`. -/
lemma f3AltBGe2ModelP_sound {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hPrim : IsPrimitiveGal f)
    {Γ Γ_diag : GraphData} {b c : ℕ}
    (hΓ_inv : ∃ hN : Γ.N = f.natDegree, ∀ g ∈ GalLab f ℓ, ∀ i j : Fin f.natDegree,
      Γ.toGraph.Adj (finCongr hN.symm (g i)) (finCongr hN.symm (g j)) ↔
        Γ.toGraph.Adj (finCongr hN.symm i) (finCongr hN.symm j))
    (hΓd_inv : ∃ hNd : Γ_diag.N = f.natDegree, ∀ g ∈ GalLab f ℓ, ∀ i j : Fin f.natDegree,
      Γ_diag.toGraph.Adj (finCongr hNd.symm (g i)) (finCongr hNd.symm (g j)) ↔
        Γ_diag.toGraph.Adj (finCongr hNd.symm i) (finCongr hNd.symm j))
    {gens : List (Perm (Fin f.natDegree))}
    (hres : (f3AltBGe2ModelP f a ((mkK0P f a).run O) Γ Γ_diag b c).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  classical
  unfold f3AltBGe2ModelP at hres
  cases hpp : primePowerDecomp f.natDegree with
  | none => rw [hpp] at hres; cases hres
  | some pm =>
    rcases pm with ⟨p, m_tot⟩
    obtain ⟨hp_prime, _, _⟩ := primePowerDecomp_spec hpp
    haveI : Fact p.Prime := ⟨hp_prime⟩
    rw [hpp] at hres; dsimp only at hres
    by_cases hp : 2 ≤ p
    swap; · rw [dite_eq_right hp] at hres; simp only [Prog.run_pure'] at hres; cases hres
    rw [dite_eq_left hp] at hres
    by_cases hb : 2 ≤ b
    swap; · rw [dite_eq_right hb] at hres; simp only [Prog.run_pure'] at hres; cases hres
    rw [dite_eq_left hb] at hres
    by_cases hc : 10 ≤ c
    swap; · rw [dite_eq_right hc] at hres; simp only [Prog.run_pure'] at hres; cases hres
    rw [dite_eq_left hc] at hres
    by_cases hdim : altDim p c * b = m_tot
    swap; · rw [dite_eq_right hdim] at hres; simp only [Prog.run_pure'] at hres; cases hres
    rw [dite_eq_left hdim] at hres
    by_cases hn : f.natDegree = p ^ (altDim p c * b)
    swap; · rw [dite_eq_right hn] at hres; simp only [Prog.run_pure'] at hres; cases hres
    rw [dite_eq_left hn] at hres
    by_cases hΓN : Γ.N = p ^ (altDim p c * b)
    swap; · rw [dite_eq_right hΓN] at hres; simp only [Prog.run_pure'] at hres; cases hres
    rw [dite_eq_left hΓN] at hres
    by_cases hΓdN : Γ_diag.N = p ^ (altDim p c * b)
    swap; · rw [dite_eq_right hΓdN] at hres; simp only [Prog.run_pure'] at hres; cases hres
    rw [dite_eq_left hΓdN] at hres
    by_cases hacv' : acvParamsOk p c b = true
    swap; · simp only [Bool.eq_false_iff.2 hacv', Bool.not_false, ↓reduceIte, Prog.run_pure'] at hres; cases hres
    simp only [hacv', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hres
    cases hrec : alignTensorModel Γ Γ_diag p c b hp hc hb hΓN hΓdN with
      | none => rw [hrec] at hres; simp only [Prog.run_pure'] at hres; cases hres
      | some quad =>
        rcases quad with ⟨OB, OB_diag, φ_Γ, φ_inv_Γ⟩
        rw [hrec] at hres; dsimp only at hres
        let φ : Fin f.natDegree → Fin (p ^ (altDim p c * b)) := fun u => φ_Γ (finCongr (hn.trans hΓN.symm) u)
        let φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree := fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x)
        have hpos : 0 < f.natDegree := by rw [hn]; exact Nat.pow_pos (by omega)
        by_cases hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * b) hp 0
        swap
        · have hne : (φ_Γ (finCongr (hn.trans hΓN.symm) ⟨0, hpos⟩) == zvecEquivFin p (altDim p c * b) hp 0) = false :=
            beq_false_of_ne hφ0
          simp only [hne, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hres; cases hres
        have heq0 : (φ_Γ (finCongr (hn.trans hΓN.symm) ⟨0, hpos⟩) == zvecEquivFin p (altDim p c * b) hp 0) = true :=
          beq_iff_eq.2 hφ0
        simp only [heq0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hres
        change (if !(certAcVP f a ((mkK0P f a).run O) p c b hp hc (by omega) hn φ_inv).run O then pure none
          else buildPOutGeneralP f a ((mkK0P f a).run O) p c b hp hc (by omega) hn φ φ_inv).run O = some gens at hres
        by_cases hcert : (certAcVP f a ((mkK0P f a).run O) p c b hp hc (by omega) hn φ_inv).run O = true
        swap
        · have hcf : (certAcVP f a ((mkK0P f a).run O) p c b hp hc (by omega) hn φ_inv).run O = false :=
            Bool.eq_false_iff.2 hcert
          simp only [hcf, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hres; cases hres
        simp only [hcert, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        obtain ⟨_, hOB0, hOB_basis, hOBd0, hOBd_one, hbij1_Γ, hbij2_Γ, hadj1_Γ, hadj2_Γ⟩ :=
          alignTensorModel_sound hp hc hb hΓN hΓdN hrec
        have hbij1 : ∀ u, φ_inv (φ u) = u := fun u => by simp [φ, φ_inv, hbij1_Γ]
        have hbij2 : ∀ x, φ (φ_inv x) = x := fun x => by simp [φ, φ_inv, hbij2_Γ]
        obtain ⟨_, hpb_lt, _, _, _, _⟩ := acvParamsOk_bounds hp hc (by omega) hn hacv'
        have hpb3 : p ^ b + 3 < c := by
          unfold acvParamsOk at hacv'
          have hnot1 : b ≠ 1 := by omega
          simp only [hnot1, decide_false, Bool.false_and, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hacv'
          have hp2b : p ^ (2 * b) < c := hacv'.2
          have hle : p ^ b * p ^ b = p ^ (2 * b) := by rw [← pow_add, two_mul]
          have hpge4 : 4 ≤ p ^ b := by
            have h1 : 2 ^ 2 ≤ p ^ b := (Nat.pow_le_pow_right (by norm_num) hb).trans (Nat.pow_le_pow_left hp b)
            omega
          nlinarith
        obtain ⟨hN_eq, hinv1_G⟩ := hΓ_inv
        obtain ⟨hNd_eq, hinv2_G⟩ := hΓd_inv
        -- `hG_lin` from `aut_model_bGe2_of_diag_iso` (ZERO circularity)!
        have hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
            (T Tinv : Fin b → Fin b → ZMod p),
            isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
            isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
            g = conjPermVia φ φ_inv
              (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
               modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) := by
          intro g hg
          let φE : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b)) := ⟨φ, φ_inv, hbij1, hbij2⟩
          let ψg : Perm (Fin (p ^ (altDim p c * b))) := φE.permCongr g
          have hψg_aut1 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψg x) (ψg y) =
              gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) x y := fun x y => by
            have h1 := hadj1_Γ (finCongr (hn.trans hΓN.symm) (g (φ_inv x))) (finCongr (hn.trans hΓN.symm) (g (φ_inv y)))
            have h2 := hadj1_Γ (finCongr (hn.trans hΓN.symm) (φ_inv x)) (finCongr (hn.trans hΓN.symm) (φ_inv y))
            have hx : φ_Γ (finCongr (hn.trans hΓN.symm) (φ_inv x)) = x := hbij2 x
            have hy : φ_Γ (finCongr (hn.trans hΓN.symm) (φ_inv y)) = y := hbij2 y
            rw [hx, hy] at h2; rw [← h2]
            change gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (φ (g (φ_inv x))) (φ (g (φ_inv y))) = _
            rw [← h1]; apply Bool.eq_iff_iff.2; rw [gAdj_eq_true_iff_toGraph, gAdj_eq_true_iff_toGraph]
            exact hinv1_G g hg (φ_inv x) (φ_inv y)
          have hψg_aut2 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) (ψg x) (ψg y) =
              gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) x y := fun x y => by
            have h1 := hadj2_Γ (finCongr (hn.trans hΓdN.symm) (g (φ_inv x))) (finCongr (hn.trans hΓdN.symm) (g (φ_inv y)))
            have h2 := hadj2_Γ (finCongr (hn.trans hΓdN.symm) (φ_inv x)) (finCongr (hn.trans hΓdN.symm) (φ_inv y))
            have hc1 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn.trans hΓdN.symm) (g (φ_inv x))) =
                finCongr (hn.trans hΓN.symm) (g (φ_inv x)) := Fin.ext (by simp)
            have hc2 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn.trans hΓdN.symm) (g (φ_inv y))) =
                finCongr (hn.trans hΓN.symm) (g (φ_inv y)) := Fin.ext (by simp)
            have hc3 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn.trans hΓdN.symm) (φ_inv x)) =
                finCongr (hn.trans hΓN.symm) (φ_inv x) := Fin.ext (by simp)
            have hc4 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn.trans hΓdN.symm) (φ_inv y)) =
                finCongr (hn.trans hΓN.symm) (φ_inv y) := Fin.ext (by simp)
            rw [hc1, hc2] at h1; rw [hc3, hc4] at h2
            have hx : φ_Γ (finCongr (hn.trans hΓN.symm) (φ_inv x)) = x := hbij2 x
            have hy : φ_Γ (finCongr (hn.trans hΓN.symm) (φ_inv y)) = y := hbij2 y
            rw [hx, hy] at h2; rw [← h2]
            change gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) (φ (g (φ_inv x))) (φ (g (φ_inv y))) = _
            rw [← h1]; apply Bool.eq_iff_iff.2; rw [gAdj_eq_true_iff_toGraph, gAdj_eq_true_iff_toGraph]
            exact hinv2_G g hg (φ_inv x) (φ_inv y)
          obtain ⟨v₀, σ, T, Tinv, hT1, hT2, hψeq⟩ :=
            aut_model_bGe2_of_diag_iso hp hc (by omega) hpb3 hOB0 hOB_basis hOBd0 hOBd_one ψg hψg_aut1 hψg_aut2
          refine ⟨v₀, σ, T, Tinv, hT1, hT2, ?_⟩
          ext u; rw [← hψeq]; unfold conjPermVia
          rw [permOfTables_apply (fun w => by simp [hbij1, hbij2]) (fun w => by simp [hbij1, hbij2])]
          simp [ψg, φE, Equiv.permCongr_apply, hbij1]
        obtain ⟨_, hAc, hV⟩ := certAcVP_sound hO hLit hPrimLit hg hPrim hp hc (by omega) hn hbij1 hbij2 hpos hφ0 hG_lin hcert
        obtain ⟨hK₀_valid, hK₀_μ, hpos', hK₀_gen, hK₀_field⟩ := mkK0P_valid hO hg
        have hK₀_gen' : ((mkK0P f a).run O).gen = (ℓ ⟨0, hpos⟩ : ℂ) := hK₀_gen
        have hK₀_field' : ((mkK0P f a).run O).field =
            IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)} := hK₀_field
        exact buildPOutGeneralP_sound hO hg hK₀_valid hK₀_μ hp hc (by omega) hn hpos hK₀_gen' hK₀_field'
          hbij1 hbij2 hG_lin hV hAc hres

/-- Polynomial cost of `f3AltBGe2ModelP`. -/
lemma f3AltBGe2ModelP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ f a K₀ Γ Γ_diag b c,
      (f3AltBGe2ModelP f a K₀ Γ Γ_diag b c).cost O ≤ C * (f.natDegree + inSize f a + K₀.size + 2) ^ C := by
  obtain ⟨K₀c, hK₀c⟩ := hO.cost
  obtain ⟨KC, hKC⟩ := certAcVP_cost hO hA
  obtain ⟨KO, hKO⟩ := buildPOutGeneralP_cost hO hA
  let B : ℕ → ℕ := fun X =>
    (X * X + 1) * (K₀c * 3 ^ K₀c) + KC * (X + 2) ^ KC + KO * (X + 2) ^ KO
  have hB : PolyB B :=
    polyB_add (polyB_add (polyB_mul (polyB_add (polyB_mul polyB_id polyB_id) (polyB_const 1))
      (polyB_const (K₀c * 3 ^ K₀c)))
      (polyB_mul (polyB_const KC) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KC)))
      (polyB_mul (polyB_const KO) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KO))
  obtain ⟨C, hC⟩ := hB
  refine ⟨C, fun f a K₀ Γ Γ_diag b c => le_trans ?_ (hC (f.natDegree + inSize f a + K₀.size))⟩
  set X := f.natDegree + inSize f a + K₀.size
  unfold f3AltBGe2ModelP
  cases hpp : primePowerDecomp f.natDegree with
  | none => simp
  | some pm =>
    rcases pm with ⟨p, m_tot⟩
    obtain ⟨hp_prime, _, _⟩ := primePowerDecomp_spec hpp
    haveI : Fact p.Prime := ⟨hp_prime⟩
    dsimp only
    by_cases hp : 2 ≤ p
    · rw [dite_eq_left hp]
      by_cases hb : 2 ≤ b
      · rw [dite_eq_left hb]
        by_cases hc : 10 ≤ c
        · rw [dite_eq_left hc]
          by_cases hdim : altDim p c * b = m_tot
          · rw [dite_eq_left hdim]
            by_cases hn : f.natDegree = p ^ (altDim p c * b)
            · rw [dite_eq_left hn]
              by_cases hΓN : Γ.N = p ^ (altDim p c * b)
              · rw [dite_eq_left hΓN]
                by_cases hΓdN : Γ_diag.N = p ^ (altDim p c * b)
                · rw [dite_eq_left hΓdN]
                  by_cases hacv : acvParamsOk p c b = true
                  · simp only [hacv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
                    have hst : (stepsP (f.natDegree * f.natDegree + 1)).cost O ≤ (X * X + 1) * (K₀c * 3 ^ K₀c) :=
                      (cost_stepsP hK₀c _).trans (Nat.mul_le_mul_right _ (by
                        have : f.natDegree * f.natDegree ≤ X * X := Nat.mul_le_mul (by omega) (by omega); omega))
                    cases hrec : alignTensorModel Γ Γ_diag p c b hp hc hb hΓN hΓdN with
                    | none => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
                    | some quad =>
                      rcases quad with ⟨_, _, φ_Γ, φ_inv_Γ⟩; dsimp only
                      split_ifs
                      · simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
                      · rw [Prog.cost_bind]
                        have h1 : (certAcVP f a K₀ p c b hp hc (by omega) hn
                            (fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x))).cost O ≤ KC * (X + 2) ^ KC :=
                          hKC f a K₀ p c b hp hc (by omega) hn _
                        cases hok : (certAcVP f a K₀ p c b hp hc (by omega) hn
                            (fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x))).run O with
                        | false => simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]; dsimp only [B]; omega
                        | true =>
                          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                          have h2 : (buildPOutGeneralP f a K₀ p c b hp hc (by omega) hn
                              (fun u => φ_Γ (finCongr (hn.trans hΓN.symm) u))
                              (fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x))).cost O ≤ KO * (X + 2) ^ KO :=
                            hKO f a K₀ p c b hp hc (by omega) hn _ _
                          dsimp only [B]; omega
                  · simp [hacv]
                · rw [dite_eq_right hΓdN]; simp
              · rw [dite_eq_right hΓN]; simp
            · rw [dite_eq_right hn]; simp
          · rw [dite_eq_right hdim]; simp
        · rw [dite_eq_right hc]; simp
      · rw [dite_eq_right hb]; simp
    · rw [dite_eq_right hp]; simp

/-- **Main `b ≥ 2` branch theorem**: `f3AltBGe2P frontEnd galExp` is a QRH-free polynomial-time
`HA` branch for `IsF3AltGalBGe2`. -/
theorem f3AltBGe2P_isHABranchQRHFreeAlg {frontEnd : BranchProg} {galExp : PrimProg}
    (hFront : IsPolyOrderCutoffAlg frontEnd) (_hGalExp : IsSingleExpGalAlg galExp) :
    IsHABranchQRHFreeAlg IsF3AltGalBGe2 (f3AltBGe2P frontEnd galExp) := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hPrim => ⟨?_, ?_⟩, ?_⟩
  · -- Soundness
    intro gens hres
    unfold f3AltBGe2P at hres
    rw [Prog.run_bind] at hres
    cases hf : (frontEnd f a).run O with
    | some gens0 =>
      rw [hf] at hres; simp only [Prog.run_pure', Option.some.injEq] at hres
      rw [← hres]; exact ((hFront O hO).1 hLit hPrimLit f a ℓ hg hPrim).1 gens0 hf
    | none =>
      rw [hf] at hres; dsimp only at hres
      cases hpp : primePowerDecomp f.natDegree with
      | none => rw [hpp] at hres; cases hres
      | some pm =>
        rw [hpp] at hres; simp only [Prog.run_bind] at hres
        obtain ⟨⟨Γ, Γ_diag, b, c⟩, hmem, hmod⟩ := firstSomeM_eq_some hres
        obtain ⟨Γ', hΓ', h1⟩ := List.mem_flatMap.1 hmem
        obtain ⟨Γ_diag', hΓ_diag', h2⟩ := List.mem_flatMap.1 h1
        obtain ⟨b', _, h3⟩ := List.mem_flatMap.1 h2
        obtain ⟨c', _, heq⟩ := List.mem_map.1 h3
        obtain ⟨rfl, h234⟩ := Prod.mk.inj heq
        obtain ⟨rfl, h34⟩ := Prod.mk.inj h234
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h34
        obtain ⟨hN_eq, _, _, hinv1_G, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ' hΓ'
        obtain ⟨hNd_eq, _, _, hinv2_G, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ_diag' hΓ_diag'
        exact f3AltBGe2ModelP_sound hO hLit hPrimLit hg hPrim ⟨hN_eq, hinv1_G⟩ ⟨hNd_eq, hinv2_G⟩ hmod
  · -- Completeness on `IsF3AltGalBGe2`
    intro _ hAltBGe2
    unfold f3AltBGe2P; rw [Prog.run_bind]
    cases hf : (frontEnd f a).run O with
    | some gens => exact ⟨gens, by rw [Prog.run_pure']⟩
    | none =>
      dsimp only
      obtain ⟨hcard_gt, p, a_dim, b, c, hp_fact, hn_pab, hb2, hba, hpos, ψ, hψ0, hV_in, hAlt⟩ := hAltBGe2
      have hp_prime : p.Prime := Fact.out
      have hp : 2 ≤ p := hp_prime.two_le
      have ⟨ha3, _, _, hc5, hdim_or, _⟩ := hAlt
      have hcard_le : Nat.card (GalLab f ℓ) ≤ p ^ (a_dim * b) * (Nat.factorial c ^ 2 * p ^ (b ^ 2)) := by
        have hmap_card : Nat.card ((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) = Nat.card (GalLab f ℓ) :=
          Subgroup.card_map_of_injective (permCongrHom ψ).injective
        rw [← hmap_card]
        exact card_gal_le_of_f3AltParams (p := p) (m := a_dim * b) (a := a_dim) (b := b) (c := c) hAlt
      obtain ⟨hp2b_lt, hc17, h2ba, _⟩ :=
        alt_bGe2_bounds_of_order ha3 hb2 hba hc5 hdim_or hn_pab (hcard_gt.trans_le hcard_le)
      have hc10 : 10 ≤ c := by omega
      have hpp : primePowerDecomp f.natDegree = some (p, a_dim * b) := by
        rw [hn_pab]; exact primePowerDecomp_complete hp_prime (by nlinarith)
      rw [hpp]; simp only [Prog.run_bind]
      obtain ⟨hdim, e_model, he_zero, hV_m, hAc_m, hG_lin_m⟩ :=
        f3AltParams_to_model hp (by omega) (by omega) hn_pab hpos ψ hψ0 hV_in hAlt
      have hdim_mul : altDim p c * b = a_dim * b := by rw [hdim]
      have hn_dim : f.natDegree = p ^ (altDim p c * b) := by rw [hdim]; exact hn_pab
      have hacv : acvParamsOk p c b = true := by
        unfold acvParamsOk; rw [hdim]; simp [hb2, show b ≠ 1 by omega, h2ba, hp2b_lt]
      have hpb3 : p ^ b + 3 < c := by
        have hle : p ^ b * p ^ b = p ^ (2 * b) := by rw [← pow_add, two_mul]
        have hpge4 : 4 ≤ p ^ b := by
          have : 2 ^ 2 ≤ p ^ b := (Nat.pow_le_pow_right (by norm_num) hb2).trans (Nat.pow_le_pow_left hp b)
          omega
        nlinarith
      let e := zvecEquivFin p (altDim p c * b) hp
      -- 1. Build base orbital graph `Γ ∈ graphs` for `w₀ := Pi.single 0 1`!
      let w₀ : Fin b → ZMod p := Pi.single (M := fun _ => ZMod p) ⟨0, by omega⟩ (1 : ZMod p)
      have hw₀ : w₀ ≠ 0 := fun h => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa [w₀] using congrFun h ⟨0, by omega⟩)
      let x₀ : Fin 2 ↪ Fin f.natDegree :=
        ⟨fun t => if t = 0 then e_model.symm (e 0)
          else e_model.symm (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₀)),
         fun t₁ t₂ h => by
          fin_cases t₁ <;> fin_cases t₂ <;> simp_all
          · exact absurd h.symm (tensorVec_rootVecA_ne_zero (by omega) (by omega) (by simp [Fin.ext_iff]) hw₀)
          · exact absurd h (tensorVec_rootVecA_ne_zero (by omega) (by omega) (by simp [Fin.ext_iff]) hw₀)⟩
      obtain ⟨Γ, hΓ_mem, hN_eq, _, _, hΓ_orb⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
      obtain ⟨OB₀, hw₀_in, hOB0, hOB_closed, hΓ_iso⟩ :=
        orbitalGraph_is_modelGraph hp hc10 (by omega) e_model hV_m hAc_m hG_lin_m w₀ hw₀ Γ hN_eq
          (fun i j => by simpa [x₀, e, Function.Embedding.coeFn_mk] using hΓ_orb i j)
      have hOB_span : Submodule.span (ZMod p) (OB₀.toFinset : Set (Fin b → ZMod p)) = ⊤ :=
        orbitalGraph_OB_spans hPrim hp hc10 (by omega) e_model hG_lin_m hw₀_in hw₀ hOB_closed
      have hΓN : Γ.N = p ^ (altDim p c * b) := hN_eq.trans hn_dim
      -- 2. Run `reconRawTensor` on `Γ` to extract the basis `w : Fin b → Fin b → ZMod p`!
      obtain ⟨φ_raw, φ_raw_inv, σ_raw, w_raw, hraw, hw_OB, hind, hbij1_r, hbij2_r, hφraw_vec⟩ :=
        reconRawTensor_complete hp hc10 (by omega) hpb3 hΓN hOB0 hOB_span ((finCongr hN_eq).trans e_model) hΓ_iso
      -- 3. Build diagonal orbital graph `Γ_diag ∈ graphs` for `w_sum := ∑ k, w_raw k ≠ 0`!
      let w_sum : Fin b → ZMod p := ∑ k : Fin b, w_raw k
      have hw_sum_nz : w_sum ≠ 0 := fun h0 => by
        have hlin : ∑ k : Fin b, (1 : ZMod p) • w_raw k = 0 := by simpa [w_sum] using h0
        exact one_ne_zero (Fintype.linearIndependent_iff.1 hind (fun _ => 1) hlin ⟨0, by omega⟩)
      let x_d : Fin 2 ↪ Fin f.natDegree :=
        ⟨fun t => if t = 0 then e_model.symm (e 0)
          else e_model.symm (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w_sum)),
         fun t₁ t₂ h => by
          fin_cases t₁ <;> fin_cases t₂ <;> simp_all
          · exact absurd h.symm (tensorVec_rootVecA_ne_zero (by omega) (by omega) (by simp [Fin.ext_iff]) hw_sum_nz)
          · exact absurd h (tensorVec_rootVecA_ne_zero (by omega) (by omega) (by simp [Fin.ext_iff]) hw_sum_nz)⟩
      obtain ⟨Γ_diag, hΓd_mem, hNd_eq, _, _, hΓd_orb⟩ := (symOrbitalGraphsP_spec hO hg).2 x_d
      obtain ⟨OB_diag₀, hw_sum_in, hOBd0, _, hΓd_iso⟩ :=
        orbitalGraph_is_modelGraph hp hc10 (by omega) e_model hV_m hAc_m hG_lin_m w_sum hw_sum_nz Γ_diag hNd_eq
          (fun i j => by simpa [x_d, e, Function.Embedding.coeFn_mk] using hΓd_orb i j)
      have hΓdN : Γ_diag.N = p ^ (altDim p c * b) := hNd_eq.trans hn_dim
      have hΓd_iso' : ∀ u v : Fin Γ_diag.N, gAdj Γ_diag u v =
          gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag₀))
            (((finCongr hN_eq).trans e_model) (finCongr (hΓdN.trans hΓN.symm) u))
            (((finCongr hN_eq).trans e_model) (finCongr (hΓdN.trans hΓN.symm) v)) := fun u v => by
        rw [hΓd_iso u v]
        have hu : finCongr hN_eq (finCongr (hΓdN.trans hΓN.symm) u) = finCongr hNd_eq u := Fin.ext (by simp)
        have hv : finCongr hN_eq (finCongr (hΓdN.trans hΓN.symm) v) = finCongr hNd_eq v := Fin.ext (by simp)
        simp only [Equiv.trans_apply, hu, hv]
      -- 4. Verify `(Γ, Γ_diag, b, c)` is in `cands` and `alignTensorModel` succeeds!
      have hb_in : b ∈ (List.range (a_dim * b + 1)).filter
          fun b' => decide (2 ≤ b') && decide (b' ∣ a_dim * b) && decide (2 * b' < (a_dim * b) / b') := by
        rw [List.mem_filter, List.mem_range]
        refine ⟨by nlinarith, ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.mul_div_cancel a_dim (by omega : 0 < b)]
        exact ⟨⟨hb2, dvd_mul_left b a_dim⟩, h2ba⟩
      have hc_in : c ∈ [(a_dim * b) / b + 1, (a_dim * b) / b + 2] := by
        rw [Nat.mul_div_cancel a_dim (by omega : 0 < b)]
        rcases hdim_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
      have hcand_mem : (Γ, Γ_diag, b, c) ∈ ((symOrbitalGraphsP f a).run O).flatMap fun Γ =>
          ((symOrbitalGraphsP f a).run O).flatMap fun Γ_diag =>
            ((List.range (a_dim * b + 1)).filter fun b' =>
              decide (2 ≤ b') && decide (b' ∣ a_dim * b) && decide (2 * b' < (a_dim * b) / b')).flatMap fun b' =>
                [(a_dim * b) / b' + 1, (a_dim * b) / b' + 2].map fun c' => (Γ, Γ_diag, b', c') :=
        List.mem_flatMap.2 ⟨Γ, hΓ_mem, List.mem_flatMap.2 ⟨Γ_diag, hΓd_mem,
          List.mem_flatMap.2 ⟨b, hb_in, List.mem_map.2 ⟨c, hc_in, rfl⟩⟩⟩⟩
      have halign_some := alignTensorModel_complete hp hc10 hb2 hpb3 hΓN hΓdN hOB0 hOB_span hOBd0
        ((finCongr hN_eq).trans e_model) hΓ_iso hΓd_iso' hraw hw_OB hind hbij1_r hbij2_r hφraw_vec hw_sum_in
      cases hrec : alignTensorModel Γ Γ_diag p c b hp hc10 hb2 hΓN hΓdN with
      | none => rw [hrec] at halign_some; cases halign_some
      | some quad =>
        rcases quad with ⟨OB, OB_diag, φ_Γ, φ_inv_Γ⟩
        obtain ⟨hbase_Γ, hOB0', hOB_basis', hOBd0', hOBd_one', hbij1_Γ, hbij2_Γ, hadj1_Γ, hadj2_Γ⟩ :=
          alignTensorModel_sound hp hc10 hb2 hΓN hΓdN hrec
        let φ : Fin f.natDegree → Fin (p ^ (altDim p c * b)) := fun u => φ_Γ (finCongr (hn_dim.trans hΓN.symm) u)
        let φ_inv : Fin (p ^ (altDim p c * b)) → Fin f.natDegree := fun x => finCongr (hΓN.trans hn_dim.symm) (φ_inv_Γ x)
        have hbij1 : ∀ u, φ_inv (φ u) = u := fun u => by simp [φ, φ_inv, hbij1_Γ]
        have hbij2 : ∀ x, φ (φ_inv x) = x := fun x => by simp [φ, φ_inv, hbij2_Γ]
        have hφ0 : φ ⟨0, hpos⟩ = e 0 := hbase_Γ
        let φE : Fin f.natDegree ≃ Fin (p ^ (altDim p c * b)) := ⟨φ, φ_inv, hbij1, hbij2⟩
        have hG_lin_φ : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c))
            (T Tinv : Fin b → Fin b → ZMod p),
            isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
            isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
            g = conjPermVia φ φ_inv
              (modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
               modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv) := by
          intro g hg_mem
          obtain ⟨_, _, _, hinv1_G, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ_mem
          obtain ⟨_, _, _, hinv2_G, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ_diag hΓd_mem
          let ψg : Perm (Fin (p ^ (altDim p c * b))) := φE.permCongr g
          have hψg_aut1 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψg x) (ψg y) =
              gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) x y := fun x y => by
            have h1 := hadj1_Γ (finCongr (hn_dim.trans hΓN.symm) (g (φ_inv x))) (finCongr (hn_dim.trans hΓN.symm) (g (φ_inv y)))
            have h2 := hadj1_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv x)) (finCongr (hn_dim.trans hΓN.symm) (φ_inv y))
            have hx : φ_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv x)) = x := hbij2 x
            have hy : φ_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv y)) = y := hbij2 y
            rw [hx, hy] at h2; rw [← h2]
            change gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (φ (g (φ_inv x))) (φ (g (φ_inv y))) = _
            rw [← h1]; apply Bool.eq_iff_iff.2; rw [gAdj_eq_true_iff_toGraph, gAdj_eq_true_iff_toGraph]
            exact hinv1_G g hg_mem (φ_inv x) (φ_inv y)
          have hψg_aut2 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) (ψg x) (ψg y) =
              gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) x y := fun x y => by
            have h1 := hadj2_Γ (finCongr (hn_dim.trans hΓdN.symm) (g (φ_inv x))) (finCongr (hn_dim.trans hΓdN.symm) (g (φ_inv y)))
            have h2 := hadj2_Γ (finCongr (hn_dim.trans hΓdN.symm) (φ_inv x)) (finCongr (hn_dim.trans hΓdN.symm) (φ_inv y))
            have hc1 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn_dim.trans hΓdN.symm) (g (φ_inv x))) =
                finCongr (hn_dim.trans hΓN.symm) (g (φ_inv x)) := Fin.ext (by simp)
            have hc2 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn_dim.trans hΓdN.symm) (g (φ_inv y))) =
                finCongr (hn_dim.trans hΓN.symm) (g (φ_inv y)) := Fin.ext (by simp)
            have hc3 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn_dim.trans hΓdN.symm) (φ_inv x)) =
                finCongr (hn_dim.trans hΓN.symm) (φ_inv x) := Fin.ext (by simp)
            have hc4 : finCongr (hΓdN.trans hΓN.symm) (finCongr (hn_dim.trans hΓdN.symm) (φ_inv y)) =
                finCongr (hn_dim.trans hΓN.symm) (φ_inv y) := Fin.ext (by simp)
            rw [hc1, hc2] at h1; rw [hc3, hc4] at h2
            have hx : φ_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv x)) = x := hbij2 x
            have hy : φ_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv y)) = y := hbij2 y
            rw [hx, hy] at h2; rw [← h2]
            change gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) (φ (g (φ_inv x))) (φ (g (φ_inv y))) = _
            rw [← h1]; apply Bool.eq_iff_iff.2; rw [gAdj_eq_true_iff_toGraph, gAdj_eq_true_iff_toGraph]
            exact hinv2_G g hg_mem (φ_inv x) (φ_inv y)
          obtain ⟨v₀, σ, T, Tinv, hT1, hT2, hψeq⟩ :=
            aut_model_bGe2_of_diag_iso hp hc10 (by omega) hpb3 hOB0' hOB_basis' hOBd0' hOBd_one' ψg hψg_aut1 hψg_aut2
          refine ⟨v₀, σ, T, Tinv, hT1, hT2, ?_⟩
          ext u; rw [← hψeq]; unfold conjPermVia
          rw [permOfTables_apply (fun w => by simp [hbij1, hbij2]) (fun w => by simp [hbij1, hbij2])]
          simp [ψg, φE, Equiv.permCongr_apply, hbij1]
        obtain ⟨_, _, hpb2_fac, _, _, _⟩ := acvParamsOk_bounds hp hc10 (by omega) hn_dim hacv
        have hAc_φ := ac_in_phi_of_ac_in_model hp hc10 (by omega) hpb2_fac hpos e_model he_zero hAc_m
          hbij1 hbij2 hφ0 hG_lin_φ
        have hcert_true : (certAcVP f a ((mkK0P f a).run O) p c b hp hc10 (by omega) hn_dim φ_inv).run O = true :=
          certAcVP_complete hO hLit hg hp hc10 (by omega) hn_dim hacv hbij1 hbij2 hpos hφ0 hG_lin_φ hAc_φ
        obtain ⟨_, _, hV_φ⟩ := certAcVP_sound hO hLit hPrimLit hg hPrim hp hc10 (by omega) hn_dim
          hbij1 hbij2 hpos hφ0 hG_lin_φ hcert_true
        obtain ⟨hK₀_valid, hK₀_μ, hpos', hK₀_gen, hK₀_field⟩ := mkK0P_valid hO hg
        have hK₀_gen' : ((mkK0P f a).run O).gen = (ℓ ⟨0, hpos⟩ : ℂ) := hK₀_gen
        have hK₀_field' : ((mkK0P f a).run O).field =
            IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)} := hK₀_field
        obtain ⟨gens, hgens⟩ := buildPOutGeneralP_complete hO hg hK₀_valid hK₀_μ hp hc10 (by omega) hn_dim
          hacv hpos hK₀_gen' hK₀_field' hbij1 hbij2 hφ0 hG_lin_φ hV_φ
        have hmod_run : (f3AltBGe2ModelP f a ((mkK0P f a).run O) Γ Γ_diag b c).run O = some gens := by
          unfold f3AltBGe2ModelP
          rw [hpp]; dsimp only
          rw [dif_pos hp, dif_pos hb2, dif_pos hc10, dif_pos hdim_mul, dif_pos hn_dim, dif_pos hΓN, dif_pos hΓdN]
          simp only [hacv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
          rw [hrec]; dsimp only
          have hφ0_eq : φ_Γ (finCongr (hn_dim.trans hΓN.symm) ⟨0, hpos⟩) = zvecEquivFin p (altDim p c * b) hp 0 := hφ0
          simp only [hφ0_eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
          change (if !(certAcVP f a ((mkK0P f a).run O) p c b hp hc10 (by omega) hn_dim φ_inv).run O then pure none
            else buildPOutGeneralP f a ((mkK0P f a).run O) p c b hp hc10 (by omega) hn_dim φ φ_inv).run O = some gens
          simp only [hcert_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hgens
        exact firstSomeM_isSome hcand_mem hmod_run
  · -- Polynomial cost
    intro hA
    obtain ⟨KF, hKF⟩ := (hFront O hO).2 hA
    obtain ⟨KK0, hKK0⟩ := mkK0P_size_cost hO hA
    obtain ⟨KGr, hKGr⟩ := symOrbitalGraphsP_cost hO hA
    obtain ⟨KOrb, hKOrb⟩ := tupleOrbFastP_size hO hA 2
    obtain ⟨KM, hKM⟩ := f3AltBGe2ModelP_cost hO hA
    let K0sz : ℕ → ℕ := fun X => KK0 * (X + 2) ^ KK0
    let Gcnt : ℕ → ℕ := fun X => KOrb * (X ^ 2 + X + 2) ^ KOrb
    let B : ℕ → ℕ := fun X =>
      KF * (X + 2) ^ KF + K0sz X + KGr * (X ^ 2 + X + 2) ^ KGr +
      (2 * (X + 1) * Gcnt X * Gcnt X) * (KM * (X + X + K0sz X + 2) ^ KM)
    have hK0 : PolyB K0sz := polyB_mul (polyB_const KK0) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KK0)
    have hGc : PolyB Gcnt := polyB_mul (polyB_const KOrb) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) KOrb)
    have hB : PolyB B :=
      polyB_add (polyB_add (polyB_add
        (polyB_mul (polyB_const KF) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KF)) hK0)
        (polyB_mul (polyB_const KGr) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) KGr)))
        (polyB_mul (polyB_mul (polyB_mul (polyB_mul (polyB_const 2) (polyB_add polyB_id (polyB_const 1))) hGc) hGc)
          (polyB_mul (polyB_const KM) (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hK0) (polyB_const 2)) KM)))
    obtain ⟨K, hK⟩ := hB
    refine ⟨K, fun f a => le_trans ?_ (hK (inSize f a))⟩
    set X := inSize f a
    have hdegX : f.natDegree ≤ X := (Core.natDegree_le_polySize f).trans (by unfold X inSize; omega)
    unfold f3AltBGe2P; rw [Prog.cost_bind]
    have hcF : (frontEnd f a).cost O ≤ KF * (X + 2) ^ KF := hKF f a
    cases hf : (frontEnd f a).run O with
    | some gens => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
    | none =>
      dsimp only
      cases hpp : primePowerDecomp f.natDegree with
      | none => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
      | some pm =>
        obtain ⟨hp_prime, _, hdeg_eq⟩ := primePowerDecomp_spec hpp
        have hm_le_deg : pm.2 ≤ f.natDegree := by
          rw [hdeg_eq]
          have h2le : 2 ^ pm.2 ≤ pm.1 ^ pm.2 := Nat.pow_le_pow_left hp_prime.two_le _
          exact (Nat.lt_two_pow_self (n := pm.2)).le.trans h2le
        dsimp only; rw [Prog.cost_bind]
        obtain ⟨hK0s, hK0c⟩ := hKK0 f a
        set K₀ := (mkK0P f a).run O
        have hK0s' : K₀.size ≤ K0sz X := hK0s
        have hK0c' : (mkK0P f a).cost O ≤ K0sz X := hK0c
        rw [Prog.cost_bind]
        set graphs := (symOrbitalGraphsP f a).run O
        have hcGr : (symOrbitalGraphsP f a).cost O ≤ KGr * (X ^ 2 + X + 2) ^ KGr :=
          (hKGr f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
            have := Nat.pow_le_pow_left hdegX 2; omega) _))
        have hglen : graphs.length ≤ Gcnt X := by
          change ((symOrbitalGraphsP f a).run O).length ≤ Gcnt X
          unfold symOrbitalGraphsP; simp only [Prog.run_bind, Prog.run_pure', List.length_map]
          exact (length_filterMap_head_le_sum _).trans ((hKOrb f a).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hdegX 2; omega) _)))
        have hfm_le : ∀ {α β : Type} (l : List α) (g : α → List β) (M : ℕ),
            (∀ x ∈ l, (g x).length ≤ M) → (l.flatMap g).length ≤ l.length * M := fun l g M hM => by
          rw [List.length_flatMap]
          have h1 := List.sum_le_length_nsmul (l.map fun x => (g x).length) M fun v hv => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv; exact hM x hx
          simpa [List.length_map, smul_eq_mul] using h1
        set bList := (List.range (pm.2 + 1)).filter
          fun b => decide (2 ≤ b) && decide (b ∣ pm.2) && decide (2 * b < pm.2 / b)
        have hblen : bList.length ≤ X + 1 := by
          refine (List.length_filter_le _ _).trans ?_; rw [List.length_range]; omega
        set cands : List (GraphData × GraphData × ℕ × ℕ) :=
          graphs.flatMap fun Γ => graphs.flatMap fun Γ_diag =>
            bList.flatMap fun b => [pm.2 / b + 1, pm.2 / b + 2].map fun c => (Γ, Γ_diag, b, c)
        have hcands_len : cands.length ≤ 2 * (X + 1) * Gcnt X * Gcnt X := by
          have h0 : ∀ Γ Γ_diag : GraphData,
              (bList.flatMap fun b => [pm.2 / b + 1, pm.2 / b + 2].map fun c => (Γ, Γ_diag, b, c)).length ≤
              (X + 1) * 2 := fun Γ Γ_diag =>
            (hfm_le bList (fun b => [pm.2 / b + 1, pm.2 / b + 2].map fun c => (Γ, Γ_diag, b, c)) 2
              (fun b _ => by simp)).trans (Nat.mul_le_mul_right 2 hblen)
          have h1 : ∀ Γ : GraphData,
              (graphs.flatMap fun Γ_diag =>
                bList.flatMap fun b => [pm.2 / b + 1, pm.2 / b + 2].map fun c => (Γ, Γ_diag, b, c)).length ≤
              Gcnt X * ((X + 1) * 2) := fun Γ =>
            (hfm_le graphs (fun Γ_diag => bList.flatMap fun b => [pm.2 / b + 1, pm.2 / b + 2].map fun c => (Γ, Γ_diag, b, c))
              ((X + 1) * 2) (fun Γ_diag _ => h0 Γ Γ_diag)).trans (Nat.mul_le_mul_right _ hglen)
          have h2 : cands.length ≤ Gcnt X * (Gcnt X * ((X + 1) * 2)) :=
            (hfm_le graphs (fun Γ => graphs.flatMap fun Γ_diag =>
              bList.flatMap fun b => [pm.2 / b + 1, pm.2 / b + 2].map fun c => (Γ, Γ_diag, b, c))
              (Gcnt X * ((X + 1) * 2)) (fun Γ _ => h1 Γ)).trans (Nat.mul_le_mul_right _ hglen)
          calc cands.length ≤ Gcnt X * (Gcnt X * ((X + 1) * 2)) := h2
            _ = 2 * (X + 1) * Gcnt X * Gcnt X := by ring
        have hloop : (firstSomeM (fun q => f3AltBGe2ModelP f a K₀ q.1 q.2.1 q.2.2.1 q.2.2.2) cands).cost O ≤
            (2 * (X + 1) * Gcnt X * Gcnt X) * (KM * (X + X + K0sz X + 2) ^ KM) := by
          refine (cost_firstSomeM_le O _ cands (c := KM * (X + X + K0sz X + 2) ^ KM) fun q _ => ?_).trans
            (Nat.mul_le_mul_right _ hcands_len)
          exact (hKM f a K₀ q.1 q.2.1 q.2.2.1 q.2.2.2).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        change (frontEnd f a).cost O + ((mkK0P f a).cost O + ((symOrbitalGraphsP f a).cost O +
          (firstSomeM (fun q => f3AltBGe2ModelP f a K₀ q.1 q.2.1 q.2.2.1 q.2.2.2) cands).cost O)) ≤ B X
        dsimp only [B]; omega

end BGe2BranchProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA

import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.Rigidity
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.ModelBridge
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.B1Recog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.CertAcV
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterCert

set_option autoImplicit false

/-!
# `F3.alt` `b = 1` Branch (`GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.B1Branch`)

Computable `f3AltB1ModelP` and `f3AltB1P`, plus the QRH-free branch theorem
`f3AltB1P_isHABranchQRHFreeAlg`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `f3AltB1ModelP` and `f3AltB1P` -/

/-- Run `F3.alt` `b = 1` recognition, `(A_c, V)` certification, and outer recovery on a single
candidate `(Γ, c)`.

Uncharged local steps:
* `primePowerDecomp`, `reconPGe5B1`, coordinate transport: charged by `stepsP (f.natDegree * f.natDegree + 1)`;
* `certAcVP` and `buildPOutGeneralP`: charged by their own oracle queries and `stepsP`. -/
def f3AltB1ModelP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K₀ : NFData) (Γ : GraphData) (c : ℕ) :
    GProg (Option (List (Perm (Fin f.natDegree)))) :=
  match primePowerDecomp f.natDegree with
  | none => pure none
  | some (p, a_dim) =>
    if hp : 2 ≤ p then
      if hc : 10 ≤ c then
        if hdim : altDim p c = a_dim then
          if hn : f.natDegree = p ^ (altDim p c * 1) then
            if hΓN : Γ.N = p ^ (altDim p c * 1) then
              if !acvParamsOk p c 1 then
                pure none
              else do
                stepsP (f.natDegree * f.natDegree + 1)
                match reconPGe5B1 Γ p c hp hc hΓN with
                | none => pure none
                | some (_, φ_Γ, φ_inv_Γ) =>
                  let φ : Fin f.natDegree → Fin (p ^ (altDim p c * 1)) := fun u =>
                    φ_Γ (finCongr (hn.trans hΓN.symm) u)
                  let φ_inv : Fin (p ^ (altDim p c * 1)) → Fin f.natDegree := fun x =>
                    finCongr (hΓN.trans hn.symm) (φ_inv_Γ x)
                  let hpos : 0 < f.natDegree := by rw [hn]; exact Nat.pow_pos (by omega)
                  if !(φ ⟨0, hpos⟩ == zvecEquivFin p (altDim p c * 1) hp 0) then
                    pure none
                  else do
                    let ok ← certAcVP f a K₀ p c 1 hp hc le_rfl hn φ_inv
                    if !ok then
                      pure none
                    else
                      buildPOutGeneralP f a K₀ p c 1 hp hc le_rfl hn φ φ_inv
            else pure none
          else pure none
        else pure none
      else pure none
    else pure none

/-- QRH-free `F3.alt` `b = 1` branch program.

Uncharged local steps:
* `frontEnd`, `mkK0P`, `symOrbitalGraphsP`, and `firstSomeM` calls to `f3AltB1ModelP`: charged by
  their oracle queries and `stepsP`. -/
def f3AltB1P (frontEnd : BranchProg) : BranchProg := fun f a => do
  match ← frontEnd f a with
  | some gens => pure (some gens)
  | none =>
    match primePowerDecomp f.natDegree with
    | none => pure none
    | some (_, a_dim) =>
      let K₀ ← mkK0P f a
      let graphs ← symOrbitalGraphsP f a
      let cands : List (GraphData × ℕ) :=
        graphs.flatMap fun Γ => [a_dim + 1, a_dim + 2].map fun c => (Γ, c)
      firstSomeM (fun pr => f3AltB1ModelP f a K₀ pr.1 pr.2) cands

section B1BranchComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3AltB1ModelP
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.f3AltB1P
end B1BranchComputable

/-! ### Section 2: `b = 1` soundness, completeness, cost, and `f3AltB1P_isHABranchQRHFreeAlg` -/

noncomputable section B1BranchProofs

private lemma expandSliceTree_head {Γ : GraphData} {p c : ℕ} (hp : 2 ≤ p) (hc : 3 ≤ c) :
    ∀ (k : ℕ) (hk : k ≤ altDim p c) (x : Fin Γ.N) (Sx : Fin c → Fin c → Fin Γ.N) (L : List (Fin Γ.N)),
      expandSliceTree Γ p c hc k hk x Sx = some L → L.head? = some x
  | 0, _, x, _, L, h => by simp [expandSliceTree] at h; rw [← h]; rfl
  | k + 1, hk, x, Sx, L, h => by
    unfold expandSliceTree at h
    have hloop : ∀ (rem : ℕ) (curX : Fin Γ.N) (curSx : Fin c → Fin c → Fin Γ.N)
        (acc L' : List (Fin Γ.N)), 1 ≤ rem →
        expandSliceTree.loop Γ p c hc k hk (basisPair p c hc ⟨k, by omega⟩) rem curX curSx acc = some L' →
        (acc = [] → L'.head? = some curX) ∧ (acc ≠ [] → L'.head? = acc.head?) := by
      intro rem
      induction rem with
      | zero => intro _ _ _ _ h1 _; omega
      | succ rem' ih =>
        intro curX curSx acc L' _ hl
        unfold expandSliceTree.loop at hl
        cases hex : expandSliceTree Γ p c hc k (by omega) curX curSx with
        | none => rw [hex] at hl; cases hl
        | some chunk =>
          rw [hex] at hl; dsimp only at hl
          have hch := expandSliceTree_head hp hc k (by omega) curX curSx chunk hex
          have hch_ne : chunk ≠ [] := fun h0 => by rw [h0] at hch; cases hch
          split_ifs at hl with hr0
          · obtain rfl := Option.some.inj hl
            constructor
            · intro ha; rw [ha, List.nil_append]; exact hch
            · intro ha; cases acc with | nil => exact absurd rfl ha | cons a t => rfl
          · cases hst : stepSameSlice Γ p c curX curSx (basisPair p c hc ⟨k, by omega⟩).1
                (basisPair p c hc ⟨k, by omega⟩).2 with
            | none => rw [hst] at hl; cases hl
            | some nextSx =>
              rw [hst] at hl
              have hacc'_ne : acc ++ chunk ≠ [] := List.append_ne_nil_of_right_ne_nil acc hch_ne
              have hres := (ih _ _ (acc ++ chunk) L' (by omega) hl).2 hacc'_ne
              constructor
              · intro ha; rw [ha, List.nil_append] at hres; exact hres.trans hch
              · intro ha; cases acc with | nil => exact absurd rfl ha | cons a t => exact hres
    exact (hloop p x Sx [] L (by omega) h).1 rfl

/-- Every output `(OB, φ, φ_inv)` of `reconPGe5B1` maps `base = 0` to `zvecEquivFin 0`. -/
lemma reconPGe5B1_base_zero {Γ : GraphData} {p c : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hN : Γ.N = p ^ (altDim p c * 1))
    {OB : List (Fin 1 → ZMod p)} {φ : Fin Γ.N → Fin (p ^ (altDim p c * 1))}
    {φ_inv : Fin (p ^ (altDim p c * 1)) → Fin Γ.N}
    (hres : reconPGe5B1 Γ p c hp hc hN = some (OB, φ, φ_inv)) :
    φ ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩ = zvecEquivFin p (altDim p c * 1) hp 0 := by
  have hbij2 := (reconPGe5B1_sound hp hc hN hres).2.2.2.1
  unfold reconPGe5B1 at hres; dsimp only at hres
  let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
  cases hN0 : nbrList Γ base with
  | nil => rw [hN0] at hres; dsimp only at hres; cases hres
  | cons u us =>
    rw [hN0] at hres; dsimp only at hres
    cases hsc : reconSliceCore Γ base p c (heavyCompOf Γ base c (u :: us) u) with
    | none => rw [hsc] at hres; cases hres
    | some S₀ =>
      rw [hsc, Option.bind_some] at hres
      unfold reconB1FromSlice at hres
      cases hexp : expandSliceTree Γ p c (by omega) (altDim p c) le_rfl base S₀ with
      | none => rw [hexp] at hres; cases hres
      | some invList =>
        rw [hexp] at hres; dsimp only at hres
        split_ifs at hres with hlen _ _
        obtain ⟨rfl, h23⟩ := Prod.mk.inj (Option.some.inj hres)
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h23
        have hhd := expandSliceTree_head hp (by omega) (altDim p c) le_rfl base S₀ invList hexp
        have h0 : zvecEquivFin p (altDim p c * 1) hp 0 = ⟨0, Nat.pow_pos (by omega)⟩ :=
          zvecToFin_zero p (altDim p c * 1) hp
        have hinv0 : invList.get (finCongr hlen.symm (zvecEquivFin p (altDim p c * 1) hp 0)) = base := by
          rw [h0, List.get_eq_getElem]
          have hhd' := List.head?_eq_getElem? (l := invList)
          rw [hhd, List.getElem?_eq_getElem (by rw [hlen]; exact Nat.pow_pos (by omega))] at hhd'
          exact Option.some.inj hhd'.symm
        calc _ = _ := congrArg _ hinv0.symm
          _ = zvecEquivFin p (altDim p c * 1) hp 0 := hbij2 _

/-- Convert `b = 1` rigidity output (`modelTransPerm * modelLinPermB1`) into the general `b = 1`
`modelTransPerm * modelLinPerm` form expected by `certAcVP_sound` and `buildPOutGeneralP_sound`. -/
private lemma b1_rigidity_to_lin {p c : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c)
    (v : Fin (altDim p c) → ZMod p) (σ : Perm (Fin c)) (r : ZMod p) (hr : r ≠ 0) :
    let v1 : Fin (altDim p c * 1) → ZMod p := fun k => v ⟨k.1, by simpa using k.isLt⟩
    let T : Fin 1 → Fin 1 → ZMod p := fun _ _ => r
    let Tinv : Fin 1 → Fin 1 → ZMod p := fun _ _ => r⁻¹
    isIdMatZMod p 1 (matMulZMod p 1 T Tinv) = true ∧
    isIdMatZMod p 1 (matMulZMod p 1 Tinv T) = true ∧
    (Equiv.permCongr (finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1))))
      (modelTransPerm p (altDim p c) (p ^ altDim p c) hp rfl v *
       modelLinPermB1 p c (p ^ altDim p c) hp rfl σ r) =
    modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl v1 *
    modelLinPerm p c 1 (p ^ (altDim p c * 1)) hp rfl σ T Tinv := by
  intro v1 T Tinv
  have h1 : isIdMatZMod p 1 (matMulZMod p 1 T Tinv) = true := by
    simp [isIdMatZMod, matMulZMod, T, Tinv, mul_inv_cancel₀ hr]
  have h2 : isIdMatZMod p 1 (matMulZMod p 1 Tinv T) = true := by
    simp [isIdMatZMod, matMulZMod, T, Tinv, inv_mul_cancel₀ hr]
  refine ⟨h1, h2, Equiv.ext fun x => ?_⟩
  let e1 := zvecEquivFin p (altDim p c * 1) hp
  obtain ⟨u1, rfl⟩ := e1.surjective x
  let u : Fin (altDim p c) → ZMod p := fun k => u1 ⟨k.1, by omega⟩
  have hcast : ∀ w : Fin (altDim p c) → ZMod p,
      finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1)) (zvecEquivFin p (altDim p c) hp w) =
      e1 (fun k => w ⟨k.1, by simpa using k.isLt⟩) := fun w => by
    apply Fin.ext
    simp only [finCongr_apply, Fin.val_cast, e1, zvecEquivFin, Equiv.coe_fn_mk, zvecToFin]
    exact digitsToNat_eq_of_eq (mul_one (altDim p c)).symm _ _ fun _ => rfl
  have hback : (finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1))).symm (e1 u1) =
      zvecEquivFin p (altDim p c) hp u := by
    apply (finCongr (by simp : p ^ altDim p c = p ^ (altDim p c * 1))).injective
    rw [Equiv.apply_symm_apply, hcast u]
  simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  rw [hback]
  have hL1 := modelLinPermB1_apply_vec (by omega) hp rfl σ hr u
  have hL2 := modelTransPerm_apply p (altDim p c) (p ^ altDim p c) hp rfl v (r • permActA p c σ u)
  have hR1 := modelLinPerm_apply_vec (by omega) le_rfl hp rfl σ T Tinv h1 h2 u1
  have hR2 := modelTransPerm_apply p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl v1 (tensorActVec p c 1 σ T u1)
  simp only [finCongr_refl, Equiv.refl_apply] at hL1 hL2 hR1 hR2
  rw [hL1, hL2, hcast, hR1, hR2]
  congr 1; funext k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v1, tensorActVec, matToVec, vecToMat, T]
  have hdiv : (⟨k.1 / 1, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using k.isLt)⟩ : Fin (altDim p c)) =
      ⟨k.1, by simpa using k.isLt⟩ := Fin.ext (Nat.div_one k.1)
  have hvec : (fun r_idx : Fin (altDim p c) => u1 ⟨r_idx.1 * 1 + (0 : Fin 1).1, by have := r_idx.isLt; omega⟩) = u := by
    funext r_idx; simp [u]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hdiv, hvec]
  ring

/-- Soundness of `f3AltB1ModelP` on any `GalLab f ℓ`-invariant graph `Γ`. -/
lemma f3AltB1ModelP_sound {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hPrim : IsPrimitiveGal f)
    {Γ : GraphData} {c : ℕ}
    (hΓ_inv : ∃ hN : Γ.N = f.natDegree, ∀ g ∈ GalLab f ℓ, ∀ i j : Fin f.natDegree,
      Γ.toGraph.Adj (finCongr hN.symm (g i)) (finCongr hN.symm (g j)) ↔
        Γ.toGraph.Adj (finCongr hN.symm i) (finCongr hN.symm j))
    {gens : List (Perm (Fin f.natDegree))}
    (hres : (f3AltB1ModelP f a ((mkK0P f a).run O) Γ c).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  classical
  unfold f3AltB1ModelP at hres
  cases hpp : primePowerDecomp f.natDegree with
  | none => rw [hpp] at hres; cases hres
  | some pm =>
    rcases pm with ⟨p, a_dim⟩
    obtain ⟨hp_prime, _, _⟩ := primePowerDecomp_spec hpp
    haveI : Fact p.Prime := ⟨hp_prime⟩
    rw [hpp] at hres; dsimp only at hres
    split_ifs at hres with hp hc hdim hn hΓN hacv
    · simp only [Prog.run_pure'] at hres; cases hres
    · simp only [Prog.run_bind] at hres
      cases hrec : reconPGe5B1 Γ p c hp hc hΓN with
      | none => rw [hrec] at hres; simp only [Prog.run_pure'] at hres; cases hres
      | some tri =>
        rcases tri with ⟨OB, φ_Γ, φ_inv_Γ⟩
        rw [hrec] at hres; dsimp only at hres
        let φ : Fin f.natDegree → Fin (p ^ (altDim p c * 1)) := fun u => φ_Γ (finCongr (hn.trans hΓN.symm) u)
        let φ_inv : Fin (p ^ (altDim p c * 1)) → Fin f.natDegree := fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x)
        have hpos : 0 < f.natDegree := by rw [hn]; exact Nat.pow_pos (by omega)
        have hφ0_cast : φ_Γ (finCongr (hn.trans hΓN.symm) ⟨0, hpos⟩) = φ ⟨0, hpos⟩ := rfl
        have hφ_cast : (fun u => φ_Γ (Fin.cast (hn.trans hΓN.symm) u)) = φ := rfl
        have hφinv_cast : (fun x => Fin.cast (hΓN.trans hn.symm) (φ_inv_Γ x)) = φ_inv := rfl
        by_cases hφ0 : φ ⟨0, hpos⟩ = zvecEquivFin p (altDim p c * 1) hp 0
        swap
        · have hne : (φ_Γ (finCongr (hn.trans hΓN.symm) ⟨0, hpos⟩) == zvecEquivFin p (altDim p c * 1) hp 0) = false :=
            beq_false_of_ne hφ0
          simp only [hne, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hres; cases hres
        have heq0 : (φ_Γ (finCongr (hn.trans hΓN.symm) ⟨0, hpos⟩) == zvecEquivFin p (altDim p c * 1) hp 0) = true :=
          beq_iff_eq.2 hφ0
        simp only [heq0, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hres
        change (if !(certAcVP f a ((mkK0P f a).run O) p c 1 hp hc le_rfl hn φ_inv).run O then pure none
          else buildPOutGeneralP f a ((mkK0P f a).run O) p c 1 hp hc le_rfl hn φ φ_inv).run O = some gens at hres
        by_cases hcert : (certAcVP f a ((mkK0P f a).run O) p c 1 hp hc le_rfl hn φ_inv).run O = true
        swap
        · have hcf : (certAcVP f a ((mkK0P f a).run O) p c 1 hp hc le_rfl hn φ_inv).run O = false :=
            Bool.eq_false_iff.2 hcert
          simp only [hcf, Bool.not_false, ↓reduceIte, Prog.run_pure'] at hres; cases hres
        simp only [hcert, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres
        obtain ⟨hOBne, hOB0, hbij1_Γ, hbij2_Γ, hadj_Γ⟩ := reconPGe5B1_sound hp hc hΓN hrec
        have hbij1 : ∀ u, φ_inv (φ u) = u := fun u => by simp [φ, φ_inv, hbij1_Γ]
        have hbij2 : ∀ x, φ (φ_inv x) = x := fun x => by simp [φ, φ_inv, hbij2_Γ]
        have hacv' : acvParamsOk p c 1 = true := by simpa using hacv
        obtain ⟨hpc, _, _, _, _, _⟩ := acvParamsOk_bounds hp hc le_rfl hn hacv'
        obtain ⟨hN_eq, hinv_G⟩ := hΓ_inv
        have hG_lin : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * 1) → ZMod p) (σ : Perm (Fin c))
            (T Tinv : Fin 1 → Fin 1 → ZMod p),
            isIdMatZMod p 1 (matMulZMod p 1 T Tinv) = true ∧
            isIdMatZMod p 1 (matMulZMod p 1 Tinv T) = true ∧
            g = conjPermVia φ φ_inv
              (modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl v₀ *
               modelLinPerm p c 1 (p ^ (altDim p c * 1)) hp rfl σ T Tinv) := by
          intro g hg
          let φE : Fin f.natDegree ≃ Fin (p ^ (altDim p c * 1)) := ⟨φ, φ_inv, hbij1, hbij2⟩
          let ψg : Perm (Fin (p ^ (altDim p c * 1))) := φE.permCongr g
          have hψg_aut : ∀ x y, gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (ψg x) (ψg y) =
              gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) x y := fun x y => by
            have h1 := hadj_Γ (finCongr (hn.trans hΓN.symm) (g (φ_inv x))) (finCongr (hn.trans hΓN.symm) (g (φ_inv y)))
            have h2 := hadj_Γ (finCongr (hn.trans hΓN.symm) (φ_inv x)) (finCongr (hn.trans hΓN.symm) (φ_inv y))
            have hx : φ_Γ (finCongr (hn.trans hΓN.symm) (φ_inv x)) = x := hbij2 x
            have hy : φ_Γ (finCongr (hn.trans hΓN.symm) (φ_inv y)) = y := hbij2 y
            rw [hx, hy] at h2
            rw [← h2]; change gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (φ (g (φ_inv x))) (φ (g (φ_inv y))) = _
            rw [← h1]
            apply Bool.eq_iff_iff.2
            rw [gAdj_eq_true_iff_toGraph, gAdj_eq_true_iff_toGraph]
            have hf1 : finCongr (hn.trans hΓN.symm) (g (φ_inv x)) = finCongr hN_eq.symm (g (φ_inv x)) := rfl
            have hf2 : finCongr (hn.trans hΓN.symm) (g (φ_inv y)) = finCongr hN_eq.symm (g (φ_inv y)) := rfl
            have hf3 : finCongr (hn.trans hΓN.symm) (φ_inv x) = finCongr hN_eq.symm (φ_inv x) := rfl
            have hf4 : finCongr (hn.trans hΓN.symm) (φ_inv y) = finCongr hN_eq.symm (φ_inv y) := rfl
            rw [hf1, hf2, hf3, hf4]; exact hinv_G g hg (φ_inv x) (φ_inv y)
          obtain ⟨v, σ, r, hr, hψeq⟩ := aut_model_b1_rigidity hp hc hpc hOBne hOB0 ψg hψg_aut
          obtain ⟨hT1, hT2, hlin_eq⟩ := b1_rigidity_to_lin hp hc v σ r hr
          refine ⟨(fun k => v ⟨k.1, by simpa using k.isLt⟩), σ, (fun _ _ => r), (fun _ _ => r⁻¹), hT1, hT2, ?_⟩
          ext u
          rw [← hlin_eq, ← hψeq]
          unfold conjPermVia
          rw [permOfTables_apply (fun w => by simp [hbij1, hbij2]) (fun w => by simp [hbij1, hbij2])]
          simp [ψg, φE, Equiv.permCongr_apply, hbij1]
        obtain ⟨_, hAc, hV⟩ := certAcVP_sound hO hLit hPrimLit hg hPrim hp hc le_rfl hn hbij1 hbij2 hpos hφ0 hG_lin hcert
        obtain ⟨hK₀_valid, hK₀_μ, hpos', hK₀_gen, hK₀_field⟩ := mkK0P_valid hO hg
        have hK₀_gen' : ((mkK0P f a).run O).gen = (ℓ ⟨0, hpos⟩ : ℂ) := hK₀_gen
        have hK₀_field' : ((mkK0P f a).run O).field =
            IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)} := hK₀_field
        exact buildPOutGeneralP_sound hO hg hK₀_valid hK₀_μ hp hc le_rfl hn hpos hK₀_gen' hK₀_field'
          hbij1 hbij2 hG_lin hV hAc hres
    all_goals (simp only [Prog.run_pure'] at hres; cases hres)

/-- Polynomial cost of `f3AltB1ModelP`. -/
lemma f3AltB1ModelP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ C : ℕ, ∀ f a K₀ Γ c,
      (f3AltB1ModelP f a K₀ Γ c).cost O ≤ C * (f.natDegree + inSize f a + K₀.size + 2) ^ C := by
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
  refine ⟨C, fun f a K₀ Γ c => le_trans ?_ (hC (f.natDegree + inSize f a + K₀.size))⟩
  set X := f.natDegree + inSize f a + K₀.size
  unfold f3AltB1ModelP
  cases hpp : primePowerDecomp f.natDegree with
  | none => simp
  | some pm =>
    rcases pm with ⟨p, a_dim⟩
    obtain ⟨hp_prime, _, _⟩ := primePowerDecomp_spec hpp
    haveI : Fact p.Prime := ⟨hp_prime⟩
    dsimp only
    split_ifs with hp hc hdim hn hΓN hacv
    · simp
    · rw [Prog.cost_bind]
      have hst : (stepsP (f.natDegree * f.natDegree + 1)).cost O ≤ (X * X + 1) * (K₀c * 3 ^ K₀c) :=
        (cost_stepsP hK₀c _).trans (Nat.mul_le_mul_right _ (by
          have : f.natDegree * f.natDegree ≤ X * X := Nat.mul_le_mul (by omega) (by omega); omega))
      cases hrec : reconPGe5B1 Γ p c hp hc hΓN with
      | none => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
      | some tri =>
        rcases tri with ⟨OB, φ_Γ, φ_inv_Γ⟩; dsimp only
        split_ifs
        · simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
        · rw [Prog.cost_bind]
          have h1 : (certAcVP f a K₀ p c 1 hp hc le_rfl hn
              (fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x))).cost O ≤ KC * (X + 2) ^ KC :=
            hKC f a K₀ p c 1 hp hc le_rfl hn _
          cases hok : (certAcVP f a K₀ p c 1 hp hc le_rfl hn
              (fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x))).run O with
          | false => simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]; dsimp only [B]; omega
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have h2 : (buildPOutGeneralP f a K₀ p c 1 hp hc le_rfl hn
                (fun u => φ_Γ (finCongr (hn.trans hΓN.symm) u))
                (fun x => finCongr (hΓN.trans hn.symm) (φ_inv_Γ x))).cost O ≤ KO * (X + 2) ^ KO :=
              hKO f a K₀ p c 1 hp hc le_rfl hn _ _
            dsimp only [B]; omega
    all_goals simp

/-- **Main `b = 1` branch theorem**: `f3AltB1P frontEnd` is a QRH-free polynomial-time `HA` branch
for `IsF3AltGalB1`. -/
theorem f3AltB1P_isHABranchQRHFreeAlg {frontEnd : BranchProg}
    (hFront : IsPolyOrderCutoffAlg frontEnd) :
    IsHABranchQRHFreeAlg IsF3AltGalB1 (f3AltB1P frontEnd) := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hPrim => ⟨?_, ?_⟩, ?_⟩
  · -- Soundness
    intro gens hres
    unfold f3AltB1P at hres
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
        obtain ⟨⟨Γ, c⟩, hmem, hmod⟩ := firstSomeM_eq_some hres
        obtain ⟨Γ', hΓ', hc_mem⟩ := List.mem_flatMap.1 hmem
        obtain ⟨c', _, heq⟩ := List.mem_map.1 hc_mem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        obtain ⟨hN_eq, _, _, hinv_G, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ' hΓ'
        exact f3AltB1ModelP_sound hO hLit hPrimLit hg hPrim ⟨hN_eq, hinv_G⟩ hmod
  · -- Completeness on `IsF3AltGalB1`
    intro _ hAltB1
    unfold f3AltB1P; rw [Prog.run_bind]
    cases hf : (frontEnd f a).run O with
    | some gens => exact ⟨gens, by rw [Prog.run_pure']⟩
    | none =>
      dsimp only
      obtain ⟨hcard_gt, p, a_dim, c, hp_fact, hn_pa, hpos, ψ, hψ0, hV_in, hAlt⟩ := hAltB1
      have hp_prime : p.Prime := Fact.out
      have hp : 2 ≤ p := hp_prime.two_le
      have ⟨ha3, _, _, hc5, hdim_or, _⟩ := hAlt
      have hn_a1 : f.natDegree = p ^ (a_dim * 1) := by simpa using hn_pa
      have hcard_le : Nat.card (GalLab f ℓ) ≤ p ^ a_dim * (Nat.factorial c ^ 2 * p ^ (1 ^ 2)) := by
        have hmap_card : Nat.card ((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) = Nat.card (GalLab f ℓ) :=
          Subgroup.card_map_of_injective (permCongrHom ψ).injective
        rw [← hmap_card]
        simpa using card_gal_le_of_f3AltParams (p := p) (m := a_dim) (a := a_dim) (b := 1) (c := c) hAlt
      obtain ⟨hc10, hpc⟩ := alt_b1_bounds_of_order ha3 hc5 hdim_or hn_pa (hcard_gt.trans_le hcard_le)
      have hpp : primePowerDecomp f.natDegree = some (p, a_dim) := by
        rw [hn_pa]; exact primePowerDecomp_complete hp_prime (by omega)
      rw [hpp]; simp only [Prog.run_bind]
      let ψ1 : Fin f.natDegree ≃ (Fin (a_dim * 1) → ZMod p) :=
        ψ.trans (Equiv.piCongrLeft' (fun _ => ZMod p) (finCongr (mul_one a_dim).symm))
      have hψ1_0 : ψ1 ⟨0, hpos⟩ = 0 := by ext i; simp [ψ1, hψ0]
      have hV1_in : ∀ v : Fin (a_dim * 1) → ZMod p, (Equiv.permCongr ψ1).symm (Equiv.addLeft v) ∈ GalLab f ℓ := by
        intro v
        let v0 : Fin a_dim → ZMod p := fun k => v ⟨k.1, by omega⟩
        have heq : (Equiv.permCongr ψ1).symm (Equiv.addLeft v) = (Equiv.permCongr ψ).symm (Equiv.addLeft v0) := by
          apply Equiv.ext; intro u; apply ψ.injective
          funext k; simp [ψ1, v0]; rfl
        rw [heq]; exact hV_in v0
      have hAlt1 : IsInF3AltParams p (a_dim * 1) a_dim 1 c
          (((GalLab f ℓ).map (permCongrHom ψ1).toMonoidHom) ⊓
            MulAction.stabilizer (Perm (Fin (a_dim * 1) → ZMod p)) (0 : Fin (a_dim * 1) → ZMod p)) := by
        have heq_sub : ∀ e0 : (Fin a_dim → ZMod p) ≃ₗ[ZMod p] (Fin (a_dim * 1) → ZMod p),
            ((GalLab f ℓ).map (permCongrHom (ψ.trans e0.toEquiv)).toMonoidHom) ⊓
              MulAction.stabilizer (Perm (Fin (a_dim * 1) → ZMod p)) (0 : Fin (a_dim * 1) → ZMod p) =
            (((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
              MulAction.stabilizer (Perm (Fin a_dim → ZMod p)) (0 : Fin a_dim → ZMod p)).map (permCongrHom e0.toEquiv).toMonoidHom := by
          intro e0; ext π; simp only [Subgroup.mem_inf, Subgroup.mem_map, MulAction.mem_stabilizer_iff, Equiv.Perm.smul_def]
          constructor
          · rintro ⟨⟨g, hg, rfl⟩, hfix⟩
            refine ⟨permCongrHom ψ g, ⟨⟨g, hg, rfl⟩, ?_⟩, by ext x; simp [permCongrHom, Equiv.permCongr_apply]⟩
            apply e0.injective; rw [e0.map_zero]
            simpa [permCongrHom, Equiv.permCongr_apply, e0.symm.map_zero] using hfix
          · rintro ⟨_, ⟨⟨g, hg, rfl⟩, hfix⟩, rfl⟩
            refine ⟨⟨g, hg, by ext x; simp [permCongrHom, Equiv.permCongr_apply]⟩, ?_⟩
            have h1 := congrArg e0 hfix
            rw [e0.map_zero] at h1
            simpa [permCongrHom, Equiv.permCongr_apply, e0.symm.map_zero] using h1
        let e0 : (Fin a_dim → ZMod p) ≃ₗ[ZMod p] (Fin (a_dim * 1) → ZMod p) :=
          LinearEquiv.piCongrLeft' (ZMod p) (fun _ => ZMod p) (finCongr (mul_one a_dim).symm)
        have hψ1_eq : ψ1 = ψ.trans e0.toEquiv := rfl
        rw [hψ1_eq, heq_sub e0]
        obtain ⟨ha3', hb1', hm', hc5', hdim', A, B, _, _, _, _, ι, hfinA, hfinB, hGL, X, Xtilde,
          hXt_le, hXt_norm, hψX, hφX⟩ := hAlt
        refine ⟨ha3', hb1', rfl, hc5', hdim', A, B, inferInstance, inferInstance, inferInstance, inferInstance,
          e0.symm.toAddEquiv.trans ι, hfinA, hfinB, ?_, X, Xtilde, ?_, ?_, hψX, hφX⟩
        all_goals
          have hmap_eq : ((((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
                MulAction.stabilizer (Perm (Fin a_dim → ZMod p)) (0 : Fin a_dim → ZMod p)).map (permCongrHom e0.toEquiv).toMonoidHom).map
              (permCongrHom (e0.symm.toAddEquiv.trans ι).toEquiv).toMonoidHom =
              (((GalLab f ℓ).map (permCongrHom ψ).toMonoidHom) ⊓
                MulAction.stabilizer (Perm (Fin a_dim → ZMod p)) (0 : Fin a_dim → ZMod p)).map (permCongrHom ι.toEquiv).toMonoidHom := by
            rw [Subgroup.map_map]
            exact congrArg (fun φ => Subgroup.map φ _) (MonoidHom.ext fun π => Equiv.ext fun x => by
              simp [permCongrHom, Equiv.permCongr_apply])
          rw [hmap_eq]; assumption
      obtain ⟨hdim, e_model, he_zero, hV_m, hAc_m, hG_lin_m⟩ :=
        f3AltParams_to_model hp (by omega) le_rfl hn_a1 hpos ψ1 hψ1_0 hV1_in hAlt1
      let e1 := zvecEquivFin p (altDim p c * 1) hp
      let w₀ : Fin 1 → ZMod p := fun _ => 1
      have hw₀ : w₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
      let x₀ : Fin 2 ↪ Fin f.natDegree :=
        ⟨fun t => if t = 0 then e_model.symm (e1 0)
          else e_model.symm (e1 (tensorVec p (altDim p c) 1 (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w₀)),
         fun t₁ t₂ h => by
          fin_cases t₁ <;> fin_cases t₂ <;> simp_all
          · exact absurd h.symm (tensorVec_rootVecA_ne_zero (by omega) le_rfl (by simp [Fin.ext_iff]) hw₀)
          · exact absurd h (tensorVec_rootVecA_ne_zero (by omega) le_rfl (by simp [Fin.ext_iff]) hw₀)⟩
      obtain ⟨Γ, hΓ_mem, hN_eq, _, _, hΓ_orb⟩ := (symOrbitalGraphsP_spec hO hg).2 x₀
      obtain ⟨OB₀, hw₀_in, hOB0, _, hΓ_iso⟩ :=
        orbitalGraph_is_modelGraph hp hc10 le_rfl e_model hV_m hAc_m hG_lin_m w₀ hw₀ Γ hN_eq
          (fun i j => by simpa [x₀, e1, Function.Embedding.coeFn_mk] using hΓ_orb i j)
      have hc_in_pair : c ∈ [a_dim + 1, a_dim + 2] := by
        rcases hdim_or with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp <;> omega
      have hcand_mem : (Γ, c) ∈ ((symOrbitalGraphsP f a).run O).flatMap
          (fun Γ => [a_dim + 1, a_dim + 2].map fun c => (Γ, c)) :=
        List.mem_flatMap.2 ⟨Γ, hΓ_mem, List.mem_map.2 ⟨c, hc_in_pair, rfl⟩⟩
      have hn_dim : f.natDegree = p ^ (altDim p c * 1) := by rw [hdim]; exact hn_a1
      have hΓN : Γ.N = p ^ (altDim p c * 1) := hN_eq.trans hn_dim
      have hacv : acvParamsOk p c 1 = true := by simp [acvParamsOk, hpc]
      have hrec_some := reconPGe5B1_complete hp hc10 hpc hΓN (List.ne_nil_of_mem hw₀_in) hOB0
        ((finCongr hN_eq).trans e_model) hΓ_iso
      cases hrec : reconPGe5B1 Γ p c hp hc10 hΓN with
      | none => rw [hrec] at hrec_some; cases hrec_some
      | some tri =>
        rcases tri with ⟨OB, φ_Γ, φ_inv_Γ⟩
        obtain ⟨hOBne, hOB0', hbij1_Γ, hbij2_Γ, hadj_Γ⟩ := reconPGe5B1_sound hp hc10 hΓN hrec
        have hbase_Γ := reconPGe5B1_base_zero hp hc10 hΓN hrec
        let φ : Fin f.natDegree → Fin (p ^ (altDim p c * 1)) := fun u => φ_Γ (finCongr (hn_dim.trans hΓN.symm) u)
        let φ_inv : Fin (p ^ (altDim p c * 1)) → Fin f.natDegree := fun x => finCongr (hΓN.trans hn_dim.symm) (φ_inv_Γ x)
        have hbij1 : ∀ u, φ_inv (φ u) = u := fun u => by simp [φ, φ_inv, hbij1_Γ]
        have hbij2 : ∀ x, φ (φ_inv x) = x := fun x => by simp [φ, φ_inv, hbij2_Γ]
        have hφ0 : φ ⟨0, hpos⟩ = e1 0 := hbase_Γ
        let φE : Fin f.natDegree ≃ Fin (p ^ (altDim p c * 1)) := ⟨φ, φ_inv, hbij1, hbij2⟩
        have hconj_eq : ∀ π : Perm (Fin (p ^ (altDim p c * 1))), conjPermVia φ φ_inv π = φE.symm.permCongr π := fun π =>
          Equiv.ext fun u => permOfTables_apply (fun x => by simp [hbij1, hbij2]) (fun x => by simp [hbij1, hbij2]) u
        have hG_lin_φ : ∀ g ∈ GalLab f ℓ, ∃ (v₀ : Fin (altDim p c * 1) → ZMod p) (σ : Perm (Fin c))
            (T Tinv : Fin 1 → Fin 1 → ZMod p),
            isIdMatZMod p 1 (matMulZMod p 1 T Tinv) = true ∧
            isIdMatZMod p 1 (matMulZMod p 1 Tinv T) = true ∧
            g = conjPermVia φ φ_inv
              (modelTransPerm p (altDim p c * 1) (p ^ (altDim p c * 1)) hp rfl v₀ *
               modelLinPerm p c 1 (p ^ (altDim p c * 1)) hp rfl σ T Tinv) := by
          intro g hg_mem
          obtain ⟨_, _, _, hinv_G, _⟩ := (symOrbitalGraphsP_spec hO hg).1 Γ hΓ_mem
          let ψg : Perm (Fin (p ^ (altDim p c * 1))) := φE.permCongr g
          have hψg_aut : ∀ x y, gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (ψg x) (ψg y) =
              gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) x y := fun x y => by
            have h1 := hadj_Γ (finCongr (hn_dim.trans hΓN.symm) (g (φ_inv x))) (finCongr (hn_dim.trans hΓN.symm) (g (φ_inv y)))
            have h2 := hadj_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv x)) (finCongr (hn_dim.trans hΓN.symm) (φ_inv y))
            have hx : φ_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv x)) = x := hbij2 x
            have hy : φ_Γ (finCongr (hn_dim.trans hΓN.symm) (φ_inv y)) = y := hbij2 y
            rw [hx, hy] at h2; rw [← h2]
            change gAdj (modelGraphOfGenList p c 1 hp (genW2Tensor p c 1 OB)) (φ (g (φ_inv x))) (φ (g (φ_inv y))) = _
            rw [← h1]; apply Bool.eq_iff_iff.2; rw [gAdj_eq_true_iff_toGraph, gAdj_eq_true_iff_toGraph]
            exact hinv_G g hg_mem (φ_inv x) (φ_inv y)
          obtain ⟨v, σ, r, hr, hψeq⟩ := aut_model_b1_rigidity hp hc10 hpc hOBne hOB0' ψg hψg_aut
          obtain ⟨hT1, hT2, hlin_eq⟩ := b1_rigidity_to_lin hp hc10 v σ r hr
          refine ⟨(fun k => v ⟨k.1, by simpa using k.isLt⟩), σ, (fun _ _ => r), (fun _ _ => r⁻¹), hT1, hT2, ?_⟩
          rw [hconj_eq, ← hlin_eq, ← hψeq]; ext u; simp [ψg, Equiv.permCongr_apply]
        obtain ⟨_, _, hpb2_fac, _, _, _⟩ := acvParamsOk_bounds hp hc10 le_rfl hn_dim hacv
        have hAc_φ := ac_in_phi_of_ac_in_model hp hc10 le_rfl hpb2_fac hpos e_model he_zero hAc_m
          hbij1 hbij2 hφ0 hG_lin_φ
        have hcert_true : (certAcVP f a ((mkK0P f a).run O) p c 1 hp hc10 le_rfl hn_dim φ_inv).run O = true :=
          certAcVP_complete hO hLit hg hp hc10 le_rfl hn_dim hacv hbij1 hbij2 hpos hφ0 hG_lin_φ hAc_φ
        obtain ⟨_, _, hV_φ⟩ := certAcVP_sound hO hLit hPrimLit hg hPrim hp hc10 le_rfl hn_dim
          hbij1 hbij2 hpos hφ0 hG_lin_φ hcert_true
        obtain ⟨hK₀_valid, hK₀_μ, hpos', hK₀_gen, hK₀_field⟩ := mkK0P_valid hO hg
        have hK₀_gen' : ((mkK0P f a).run O).gen = (ℓ ⟨0, hpos⟩ : ℂ) := hK₀_gen
        have hK₀_field' : ((mkK0P f a).run O).field =
            IntermediateField.adjoin ℚ {((ℓ ⟨0, hpos⟩ : (fQ f).rootSet ℂ) : ℂ)} := hK₀_field
        obtain ⟨gens, hgens⟩ := buildPOutGeneralP_complete hO hg hK₀_valid hK₀_μ hp hc10 le_rfl hn_dim
          hacv hpos hK₀_gen' hK₀_field' hbij1 hbij2 hφ0 hG_lin_φ hV_φ
        have hmod_run : (f3AltB1ModelP f a ((mkK0P f a).run O) Γ c).run O = some gens := by
          unfold f3AltB1ModelP
          rw [hpp]; dsimp only
          rw [dif_pos hp, dif_pos hc10, dif_pos hdim, dif_pos hn_dim, dif_pos hΓN]
          simp only [hacv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
          rw [hrec]; dsimp only
          have hφ0_eq : φ_Γ (finCongr (hn_dim.trans hΓN.symm) ⟨0, hpos⟩) = zvecEquivFin p (altDim p c * 1) hp 0 := hφ0
          simp only [hφ0_eq, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
          change (if !(certAcVP f a ((mkK0P f a).run O) p c 1 hp hc10 le_rfl hn_dim φ_inv).run O then pure none
            else buildPOutGeneralP f a ((mkK0P f a).run O) p c 1 hp hc10 le_rfl hn_dim φ φ_inv).run O = some gens
          simp only [hcert_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hgens
        exact firstSomeM_isSome hcand_mem hmod_run
  · -- Polynomial cost
    intro hA
    obtain ⟨KF, hKF⟩ := (hFront O hO).2 hA
    obtain ⟨KK0, hKK0⟩ := mkK0P_size_cost hO hA
    obtain ⟨KGr, hKGr⟩ := symOrbitalGraphsP_cost hO hA
    obtain ⟨KOrb, hKOrb⟩ := tupleOrbFastP_size hO hA 2
    obtain ⟨KM, hKM⟩ := f3AltB1ModelP_cost hO hA
    let K0sz : ℕ → ℕ := fun X => KK0 * (X + 2) ^ KK0
    let Gcnt : ℕ → ℕ := fun X => KOrb * (X ^ 2 + X + 2) ^ KOrb
    let B : ℕ → ℕ := fun X =>
      KF * (X + 2) ^ KF + K0sz X + KGr * (X ^ 2 + X + 2) ^ KGr +
      (2 * Gcnt X) * (KM * (X + X + K0sz X + 2) ^ KM)
    have hK0 : PolyB K0sz := polyB_mul (polyB_const KK0) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KK0)
    have hGc : PolyB Gcnt := polyB_mul (polyB_const KOrb) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) KOrb)
    have hB : PolyB B :=
      polyB_add (polyB_add (polyB_add
        (polyB_mul (polyB_const KF) (polyB_pow (polyB_add polyB_id (polyB_const 2)) KF)) hK0)
        (polyB_mul (polyB_const KGr) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) KGr)))
        (polyB_mul (polyB_mul (polyB_const 2) hGc)
          (polyB_mul (polyB_const KM) (polyB_pow (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hK0) (polyB_const 2)) KM)))
    obtain ⟨K, hK⟩ := hB
    refine ⟨K, fun f a => le_trans ?_ (hK (inSize f a))⟩
    set X := inSize f a
    have hdegX : f.natDegree ≤ X := (Core.natDegree_le_polySize f).trans (by unfold X inSize; omega)
    unfold f3AltB1P; rw [Prog.cost_bind]
    have hcF : (frontEnd f a).cost O ≤ KF * (X + 2) ^ KF := hKF f a
    cases hf : (frontEnd f a).run O with
    | some gens => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
    | none =>
      dsimp only
      cases hpp : primePowerDecomp f.natDegree with
      | none => simp only [Prog.cost_pure', add_zero]; dsimp only [B]; omega
      | some pm =>
        dsimp only; rw [Prog.cost_bind]
        obtain ⟨hK0s, hK0c⟩ := hKK0 f a
        have hK0s' : ((mkK0P f a).run O).size ≤ K0sz X := hK0s
        have hK0c' : (mkK0P f a).cost O ≤ K0sz X := hK0c
        rw [Prog.cost_bind]
        have hcGr : (symOrbitalGraphsP f a).cost O ≤ KGr * (X ^ 2 + X + 2) ^ KGr :=
          (hKGr f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
            have := Nat.pow_le_pow_left hdegX 2; omega) _))
        have hglen : ((symOrbitalGraphsP f a).run O).length ≤ Gcnt X := by
          unfold symOrbitalGraphsP; simp only [Prog.run_bind, Prog.run_pure', List.length_map]
          exact (length_filterMap_head_le_sum _).trans ((hKOrb f a).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hdegX 2; omega) _)))
        have hcands_len : (((symOrbitalGraphsP f a).run O).flatMap
            fun Γ => [pm.2 + 1, pm.2 + 2].map fun c => (Γ, c)).length ≤ 2 * Gcnt X := by
          rw [List.length_flatMap]
          have h1 := List.sum_le_length_nsmul
            (((symOrbitalGraphsP f a).run O).map fun Γ => ([pm.2 + 1, pm.2 + 2].map fun c => (Γ, c)).length)
            2 fun v hv => by obtain ⟨Γ, _, rfl⟩ := List.mem_map.1 hv; simp
          simp only [List.length_map, List.length_cons, List.length_nil, smul_eq_mul] at h1 ⊢
          nlinarith
        have hloop : (firstSomeM (fun pr => f3AltB1ModelP f a ((mkK0P f a).run O) pr.1 pr.2)
            (((symOrbitalGraphsP f a).run O).flatMap fun Γ => [pm.2 + 1, pm.2 + 2].map fun c => (Γ, c))).cost O ≤
            (2 * Gcnt X) * (KM * (X + X + K0sz X + 2) ^ KM) := by
          refine (cost_firstSomeM_le O _ _ (c := KM * (X + X + K0sz X + 2) ^ KM) fun pr _ => ?_).trans
            (Nat.mul_le_mul_right _ hcands_len)
          exact (hKM f a ((mkK0P f a).run O) pr.1 pr.2).trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
        dsimp only [B]; omega

end B1BranchProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA

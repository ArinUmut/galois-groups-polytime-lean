import Mathlib
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.BGe2Tree
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.Rigidity
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3Alt.OuterSLP

set_option autoImplicit false

/-!
# `F3.alt` `b ≥ 2` Model Recognition & Alignment Rigidity (`F3Alt.BGe2Recog`)

Computable multi-slice recognition (`buildIndepSlices`, `reconRawTensor`), diagonal-graph column
alignment (`alignFromDiag`, `alignTensorModel`), soundness, completeness, and the zero-circularity
two-graph alignment rigidity theorem `aut_model_bGe2_of_diag_iso`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

/-! ### Section 1: Computable `buildIndepSlices`, `reconRawTensor`, `alignTensorModel` -/

/-- Iteratively extract `r` linearly independent slices around `base` in `Γ` and their
`p ^ (altDim p c * r)`-vertex span via `expandMultiTree`. -/
def buildIndepSlices (Γ : GraphData) (p c : ℕ) (hc : 10 ≤ c) (base : Fin Γ.N)
    (N0 : List (Fin Γ.N)) :
    (r : ℕ) → Option ((Fin r → Fin c → Fin c → Fin Γ.N) × List (Fin Γ.N))
  | 0 => some (Fin.elim0, [base])
  | r + 1 =>
    match buildIndepSlices Γ p c hc base N0 r with
    | none => none
    | some (S_prev, covered) =>
      match N0.find? fun u => !decide (u ∈ covered) with
      | none => none
      | some u =>
        match reconSliceCore Γ base p c (heavyCompOf Γ base c N0 u) with
        | none => none
        | some S_new =>
          let S_next : Fin (r + 1) → Fin c → Fin c → Fin Γ.N := Fin.cons S_new S_prev
          match expandMultiTree Γ p c hc (r + 1) base S_next with
          | none => none
          | some covered' => some (S_next, covered')

/-- Map a vector `v : Fin (a * b) → ZMod p` to its `blockToIdx` index using column slices. -/
def vecToBlockIdx (p a b : ℕ) (hp : 2 ≤ p) (v : Fin (a * b) → ZMod p) : Fin (p ^ (a * b)) :=
  blockToIdx p a hp b fun k => zvecEquivFin p a hp fun i => vecToMat p a b v i k

/-- Raw unaligned `b ≥ 2` tensor coordinate recognition from a single orbital graph `Γ`.
Returns `(φ_raw, φ_raw_inv)` where each column `k : Fin b` is aligned up to an unknown `σ_k ∈ S_c`. -/
def reconRawTensor (Γ : GraphData) (p c b : ℕ) (hp : 2 ≤ p) (hc : 10 ≤ c)
    (hN : Γ.N = p ^ (altDim p c * b)) :
    Option ((Fin Γ.N → Fin (p ^ (altDim p c * b))) × (Fin (p ^ (altDim p c * b)) → Fin Γ.N)) :=
  let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
  let N0 := nbrList Γ base
  match buildIndepSlices Γ p c hc base N0 b with
  | none => none
  | some (_, covered) =>
    if hlen : covered.length = p ^ (altDim p c * b) then
      let e := zvecEquivFin p (altDim p c * b) hp
      let φ_inv : Fin (p ^ (altDim p c * b)) → Fin Γ.N := fun x =>
        covered.get (finCongr hlen.symm (vecToBlockIdx p (altDim p c) b hp (e.symm x)))
      let φ : Fin Γ.N → Fin (p ^ (altDim p c * b)) := fun u =>
        invTableFin (Nat.pow_pos (by omega)) φ_inv u
      some (φ, φ_inv)
    else none

/-- Extract the unique unordered root pair `(i, j)` (`i < j`) whose `ZMod p`-span contains `v`, if any. -/
def matchRootSpan (p c : ℕ) (v : Fin (altDim p c) → ZMod p) : Option (Fin c × Fin c) :=
  ((List.finRange c).flatMap fun i =>
    ((List.finRange c).filter fun j => decide (i < j)).map fun j => (i, j)).find? fun pr =>
    (List.finRange p).any fun r =>
      r.1 != 0 && decide (v = (r.1 : ZMod p) • rootVecA p c pr.1 pr.2)

/-- Apply a per-column permutation family `π : Fin b → Perm (Fin c)` to `v : Fin (altDim p c * b) → ZMod p`. -/
def colAlignVec (p c b : ℕ) (π : Fin b → Perm (Fin c))
    (v : Fin (altDim p c * b) → ZMod p) : Fin (altDim p c * b) → ZMod p :=
  matToVec p (altDim p c) b fun i k =>
    permActA p c (π k) (fun r => vecToMat p (altDim p c) b v r k) i

/-- Pair-image recovery helper for `alignImgOpt`. -/
def alignPairImg (p c b : ℕ) (hb : 2 ≤ b)
    (diagVecs : List (Fin (altDim p c * b) → ZMod p)) (k : Fin b) (a b' : Fin c) : Option (Fin c × Fin c) :=
  let colOf (v : Fin (altDim p c * b) → ZMod p) (r : Fin b) : Fin (altDim p c) → ZMod p :=
    fun t => vecToMat p (altDim p c) b v t r
  let k0 : Fin b := ⟨0, by omega⟩
  let lo := if a < b' then a else b'
  let hi := if a < b' then b' else a
  match diagVecs.find? fun v =>
      (matchRootSpan p c (colOf v k0) == some (lo, hi)) && decide (colOf v k ≠ 0) with
  | none => none
  | some v => matchRootSpan p c (colOf v k)

/-- Single-element image recovery helper for `alignRecColPerm`. -/
def alignImgOpt (p c b : ℕ) (hc : 10 ≤ c) (hb : 2 ≤ b)
    (diagVecs : List (Fin (altDim p c * b) → ZMod p)) (k : Fin b) (i : Fin c) : Option (Fin c) :=
  let j₁ : Fin c := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let j₂ : Fin c := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  match alignPairImg p c b hb diagVecs k i j₁, alignPairImg p c b hb diagVecs k i j₂ with
  | some (a₁, b₁), some (a₂, b₂) => some (if a₁ = a₂ ∨ a₁ = b₂ then a₁ else b₁)
  | _, _ => none

/-- Column-alignment recovery helper for `alignTensorModel`. -/
def alignRecColPerm (p c b : ℕ) (hc : 10 ≤ c) (hb : 2 ≤ b)
    (diagVecs : List (Fin (altDim p c * b) → ZMod p)) (k : Fin b) : Option (Perm (Fin c)) :=
  match finTraverse (alignImgOpt p c b hc hb diagVecs k) with
  | none => none
  | some f =>
    let finv := invTableFin (by omega : 0 < c) f
    let ok1 := (List.finRange c).all fun x => decide (finv (f x) = x)
    let ok2 := (List.finRange c).all fun x => decide (f (finv x) = x)
    if ok1 && ok2 then some (permOfTables c f finv) else none

/-- Post-alignment verification and output builder for `alignTensorModel`. -/
def alignVerifyAndBuild (Γ Γ_diag : GraphData) (p c b : ℕ) (hp : 2 ≤ p) (hc : 10 ≤ c)
    (hN : Γ.N = p ^ (altDim p c * b)) (hNd : Γ_diag.N = p ^ (altDim p c * b))
    (φ_raw : Fin Γ.N → Fin (p ^ (altDim p c * b))) (φ_raw_inv : Fin (p ^ (altDim p c * b)) → Fin Γ.N)
    (π : Fin b → Perm (Fin c)) :
    Option (List (Fin b → ZMod p) × List (Fin b → ZMod p) ×
      (Fin Γ.N → Fin (p ^ (altDim p c * b))) × (Fin (p ^ (altDim p c * b)) → Fin Γ.N)) :=
  let e := zvecEquivFin p (altDim p c * b) hp
  let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
  let φ : Fin Γ.N → Fin (p ^ (altDim p c * b)) := fun u =>
    e (colAlignVec p c b (fun k => (π k)⁻¹) (e.symm (φ_raw u)))
  let φ_inv : Fin (p ^ (altDim p c * b)) → Fin Γ.N := fun x =>
    φ_raw_inv (e (colAlignVec p c b π (e.symm x)))
  let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩
  let OB : List (Fin b → ZMod p) :=
    (nzBVecs p b hp).filter fun w =>
      gAdj Γ (φ_inv (e 0)) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w)))
  let OB_diag : List (Fin b → ZMod p) :=
    (nzBVecs p b hp).filter fun w =>
      gAdj Γ_diag (finCongr (hN.trans hNd.symm) (φ_inv (e 0)))
        (finCongr (hN.trans hNd.symm) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w))))
  let Γm := modelGraphOfGenList p c b hp (genW2Tensor p c b OB)
  let Γdm := modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)
  let okBase := φ base == e 0
  let okBasis := (List.finRange b).all fun k => decide (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) ∈ OB)
  let okDiag := decide ((fun _ : Fin b => (1 : ZMod p)) ∈ OB_diag)
  let okIso1 := checkGraphIso Γ Γm φ φ_inv
  let okIso2 := checkGraphIso Γ_diag Γdm
    (fun u => φ (finCongr (hNd.trans hN.symm) u))
    (fun x => finCongr (hN.trans hNd.symm) (φ_inv x))
  if okBase && okBasis && okDiag && okIso1 && okIso2 then
    some (OB, OB_diag, φ, φ_inv)
  else none

/-- Full `b ≥ 2` two-graph recognizer and certifier: recovers raw tensor coordinates from `Γ`,
aligns all `b` columns to column `0` using `Γ_diag`, extracts `(OB, OB_diag)`, and checks all five
soundness certificates (`φ base = e 0`, standard basis in `OB`, all-ones vector in `OB_diag`,
and graph isomorphisms on both `Γ` and `Γ_diag`). -/
def alignTensorModel (Γ Γ_diag : GraphData) (p c b : ℕ) (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 2 ≤ b)
    (hN : Γ.N = p ^ (altDim p c * b)) (hNd : Γ_diag.N = p ^ (altDim p c * b)) :
    Option (List (Fin b → ZMod p) × List (Fin b → ZMod p) ×
      (Fin Γ.N → Fin (p ^ (altDim p c * b))) × (Fin (p ^ (altDim p c * b)) → Fin Γ.N)) :=
  match reconRawTensor Γ p c b hp hc hN with
  | none => none
  | some (φ_raw, φ_raw_inv) =>
    let e := zvecEquivFin p (altDim p c * b) hp
    let base_d : Fin Γ_diag.N := ⟨0, by rw [hNd]; exact Nat.pow_pos (by omega)⟩
    let diagVecs : List (Fin (altDim p c * b) → ZMod p) :=
      (nbrList Γ_diag base_d).map fun z => e.symm (φ_raw (finCongr (hNd.trans hN.symm) z))
    match finTraverse (alignRecColPerm p c b hc hb diagVecs) with
    | none => none
    | some π => alignVerifyAndBuild Γ Γ_diag p c b hp hc hN hNd φ_raw φ_raw_inv π

section BGe2RecogComputable
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.buildIndepSlices
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.vecToBlockIdx
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.reconRawTensor
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.matchRootSpan
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.colAlignVec
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.alignPairImg
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.alignImgOpt
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.alignRecColPerm
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.alignVerifyAndBuild
#assert_computable GaloisGroups.E2E.Primitive.PhaseC_HA.alignTensorModel
end BGe2RecogComputable

/-! ### Section 2: Soundness & zero-circularity alignment rigidity (`aut_model_bGe2_of_diag_iso`) -/

noncomputable section BGe2RecogProofs

/-- Soundness of `alignTensorModel`: direct from the five boolean certificates. -/
theorem alignTensorModel_sound {Γ Γ_diag : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 2 ≤ b)
    (hN : Γ.N = p ^ (altDim p c * b)) (hNd : Γ_diag.N = p ^ (altDim p c * b))
    {OB OB_diag : List (Fin b → ZMod p)}
    {φ : Fin Γ.N → Fin (p ^ (altDim p c * b))} {φ_inv : Fin (p ^ (altDim p c * b)) → Fin Γ.N}
    (hres : alignTensorModel Γ Γ_diag p c b hp hc hb hN hNd = some (OB, OB_diag, φ, φ_inv)) :
    φ ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩ = zvecEquivFin p (altDim p c * b) hp 0 ∧
    (∀ w ∈ OB, w ≠ 0) ∧
    (∀ k : Fin b, Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) ∈ OB) ∧
    (∀ w ∈ OB_diag, w ≠ 0) ∧
    ((fun _ : Fin b => (1 : ZMod p)) ∈ OB_diag) ∧
    (∀ u, φ_inv (φ u) = u) ∧ (∀ x, φ (φ_inv x) = x) ∧
    (∀ u v, gAdj Γ u v = gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (φ u) (φ v)) ∧
    (∀ u v, gAdj Γ_diag u v =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag))
        (φ (finCongr (hNd.trans hN.symm) u)) (φ (finCongr (hNd.trans hN.symm) v))) := by
  unfold alignTensorModel at hres
  cases hraw : reconRawTensor Γ p c b hp hc hN with
  | none => rw [hraw] at hres; cases hres
  | some pr =>
    rw [hraw] at hres; dsimp only at hres
    cases htr : finTraverse _ with
    | none => rw [htr] at hres; cases hres
    | some π =>
      rw [htr] at hres; unfold alignVerifyAndBuild at hres; dsimp only at hres
      split_ifs at hres with hok
      obtain ⟨rfl, h234⟩ := Prod.mk.inj (Option.some.inj hres)
      obtain ⟨rfl, h34⟩ := Prod.mk.inj h234
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h34
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_imp_iff,
        decide_eq_true_eq] at hok
      obtain ⟨⟨⟨⟨hBase, hBasis⟩, hDiag⟩, hIso1⟩, hIso2⟩ := hok
      obtain ⟨hb1, hb2, hadj1⟩ := checkGraphIso_spec hIso1
      obtain ⟨_, _, hadj2⟩ := checkGraphIso_spec hIso2
      have hnz := (nzBVecs_spec (p := p) (b := b) hp).2
      refine ⟨hBase, fun w hw => (hnz w).1 (List.mem_filter.1 hw).1, hBasis,
        fun w hw => (hnz w).1 (List.mem_filter.1 hw).1, hDiag, hb1, hb2, hadj1, hadj2⟩

/-- **Zero-circularity `b ≥ 2` two-graph alignment rigidity**: any permutation `φ` of
`Fin (p ^ (altDim p c * b))` preserving BOTH `Γ_model(OB)` (containing the standard basis of `B`)
and `Γ_model(OB_diag)` (containing the all-ones vector) has the exact affine tensor form
`modelTransPerm v₀ * modelLinPerm σ T Tinv`! -/
theorem aut_model_bGe2_of_diag_iso {p c b : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b)
    (hpb : p ^ b + 3 < c)
    {OB OB_diag : List (Fin b → ZMod p)}
    (hOB0 : ∀ w ∈ OB, w ≠ 0)
    (hOB_basis : ∀ k : Fin b, Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) ∈ OB)
    (hOBd0 : ∀ w ∈ OB_diag, w ≠ 0)
    (hOBd_one : (fun _ : Fin b => (1 : ZMod p)) ∈ OB_diag)
    (φ : Perm (Fin (p ^ (altDim p c * b))))
    (hφ1 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (φ x) (φ y) =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) x y)
    (hφ2 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) (φ x) (φ y) =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) x y) :
    ∃ (v₀ : Fin (altDim p c * b) → ZMod p) (σ : Perm (Fin c)) (T Tinv : Fin b → Fin b → ZMod p),
      isIdMatZMod p b (matMulZMod p b T Tinv) = true ∧
      isIdMatZMod p b (matMulZMod p b Tinv T) = true ∧
      φ = modelTransPerm p (altDim p c * b) (p ^ (altDim p c * b)) hp rfl v₀ *
          modelLinPerm p c b (p ^ (altDim p c * b)) hp rfl σ T Tinv := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let v₀ : Fin m → ZMod p := e.symm (φ (e 0))
  let ψ : Perm (Fin (p ^ m)) := modelTransPerm p m (p ^ m) hp rfl (-v₀) * φ
  have htr_aut : ∀ (gen : List (Fin m → ZMod p)) (t : Fin m → ZMod p) (x y : Fin (p ^ m)),
      gAdj (modelGraphOfGenList p c b hp gen) (modelTransPerm p m (p ^ m) hp rfl t x)
        (modelTransPerm p m (p ^ m) hp rfl t y) = gAdj (modelGraphOfGenList p c b hp gen) x y := by
    intro gen t x y
    obtain ⟨u, rfl⟩ := e.surjective x; obtain ⟨v, rfl⟩ := e.surjective y
    have h1 := modelTransPerm_apply p m (p ^ m) hp rfl t u
    have h2 := modelTransPerm_apply p m (p ^ m) hp rfl t v
    simp only [finCongr_refl, Equiv.refl_apply] at h1 h2
    rw [h1, h2]; apply Bool.eq_iff_iff.2
    rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
    simp [e, m]
  have hψ0 : ψ (e 0) = e 0 := by
    dsimp only [ψ]; rw [Equiv.Perm.mul_apply]
    have hφe : φ (e 0) = e v₀ := (e.apply_symm_apply _).symm
    rw [hφe]
    have ht := modelTransPerm_apply p m (p ^ m) hp rfl (-v₀) v₀
    simp only [finCongr_refl, Equiv.refl_apply, neg_add_cancel] at ht; exact ht
  have hψ1 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) (ψ x) (ψ y) =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB)) x y := fun x y => by
    dsimp only [ψ]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, htr_aut, hφ1]
  have hψ2 : ∀ x y, gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) (ψ x) (ψ y) =
      gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) x y := fun x y => by
    dsimp only [ψ]; rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, htr_aut, hφ2]
  have hOBspan : Submodule.span (ZMod p) (OB.toFinset : Set (Fin b → ZMod p)) = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hw : w = ∑ k : Fin b, w k • Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    rw [hw]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_toFinset.2 (hOB_basis k)))
  obtain ⟨hF_add, hslice⟩ := aut_model_linear hp hc hb hpb hOB0 hOBspan ψ hψ0 hψ1
  let F : (Fin m → ZMod p) → (Fin m → ZMod p) := fun v => e.symm (ψ (e v))
  have hF0 : F 0 = 0 := by dsimp only [F, e, m]; rw [hψ0, Equiv.symm_apply_apply]
  have hF_smul : ∀ (r : ZMod p) (v : Fin m → ZMod p), F (r • v) = r • F v := by
    intro r v
    have hFa : ∀ u₁ u₂ : Fin m → ZMod p, F (u₁ + u₂) = F u₁ + F u₂ := hF_add
    have hnat : ∀ n : ℕ, F ((n : ZMod p) • v) = (n : ZMod p) • F v := fun n => by
      induction n with
      | zero => simp [hF0]
      | succ n ih => push_cast; rw [add_smul, one_smul, hFa, ih, add_smul, one_smul]
    rw [← ZMod.natCast_zmod_val r, hnat]
  let Flin : (Fin m → ZMod p) ≃ₗ[ZMod p] (Fin m → ZMod p) :=
    LinearEquiv.ofBijective { toFun := F, map_add' := hF_add, map_smul' := hF_smul }
      (e.symm.bijective.comp (ψ.bijective.comp e.bijective))
  -- Extract per-basis-slice `(σ_k, w'_k)`!
  let σk (k : Fin b) : Perm (Fin c) := (hslice _ (hOB_basis k)).choose
  let w' (k : Fin b) : Fin b → ZMod p := (hslice _ (hOB_basis k)).choose_spec.choose
  have hw'_act : ∀ (k : Fin b) (i j : Fin c), i ≠ j →
      F (tensorVec p (altDim p c) b (rootVecA p c i j) (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p))) =
        tensorVec p (altDim p c) b (rootVecA p c (σk k i) (σk k j)) (w' k) := fun k =>
    (hslice _ (hOB_basis k)).choose_spec.choose_spec.2
  -- Show `span (Set.range w') = ⊤`, hence `LinearIndependent (ZMod p) w'`!
  have hw'_span : Submodule.span (ZMod p) (Set.range w') = ⊤ := by
    rw [eq_top_iff]; intro w _
    have hr_ne : rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0 := fun h0 =>
      tensorVec_rootVecA_ne_zero (p := p) (c := c) (b := b) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by omega) hb (by simp [Fin.ext_iff])
        (by intro h; exact one_ne_zero (congrFun h ⟨0, hb⟩) : (fun _ : Fin b => (1 : ZMod p)) ≠ 0)
        (by funext t; simp [tensorVec, matToVec, h0])
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hr_ne
    obtain ⟨u, hu⟩ := Flin.surjective (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w)
    have hrow_in : ∀ z : Fin m → ZMod p, (fun s => vecToMat p (altDim p c) b (Flin z) a₀ s) ∈
        Submodule.span (ZMod p) (Set.range w') := by
      intro z
      have hz_sum : z = ∑ k : Fin b, tensorVec p (altDim p c) b
          (fun i => vecToMat p (altDim p c) b z i k) (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)) := by
        conv_lhs => rw [← matToVec_vecToMat hb z]
        funext t; simp only [Finset.sum_apply, tensorVec, matToVec, Pi.single_apply, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_ite_eq Finset.univ (⟨t.1 % b, Nat.mod_lt _ (by omega)⟩ : Fin b)]; simp [vecToMat]
      rw [hz_sum, map_sum]
      have hvec_sum : (fun s => vecToMat p (altDim p c) b
          (∑ k : Fin b, Flin (tensorVec p (altDim p c) b (fun i => vecToMat p (altDim p c) b z i k)
            (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) =
          ∑ k : Fin b, fun s => vecToMat p (altDim p c) b
            (Flin (tensorVec p (altDim p c) b (fun i => vecToMat p (altDim p c) b z i k)
              (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s := by
        funext s; simp [vecToMat, Finset.sum_apply]
      rw [hvec_sum]; refine Submodule.sum_mem _ fun k _ => ?_
      have hcol : (fun i => vecToMat p (altDim p c) b z i k) ∈
          Submodule.span (ZMod p) {rootVecA p c i j | (i : Fin c) (j : Fin c)} := by
        rw [rootVecA_span (by omega)]; trivial
      have hrow_col : ∀ r ∈ Submodule.span (ZMod p) {rootVecA p c i j | (i : Fin c) (j : Fin c)},
          (fun s => vecToMat p (altDim p c) b
            (Flin (tensorVec p (altDim p c) b r (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) ∈
            Submodule.span (ZMod p) (Set.range w') := by
        intro r hr
        induction hr using Submodule.span_induction with
        | mem r hr =>
          obtain ⟨i, j, rfl⟩ := hr
          by_cases hij : i = j
          · subst hij
            have h0 : rootVecA p c i i = 0 := by funext t; simp [rootVecA, projAltVec]
            have htz : tensorVec p (altDim p c) b 0 (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)) = 0 := by
              funext t; simp [tensorVec, matToVec]
            rw [h0, htz, map_zero]; convert Submodule.zero_mem _; simp [vecToMat]
          · change (fun s => vecToMat p (altDim p c) b
              (F (tensorVec p (altDim p c) b (rootVecA p c i j) (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) ∈ _
            rw [hw'_act k i j hij]
            have hrow : (fun s => vecToMat p (altDim p c) b
                (tensorVec p (altDim p c) b (rootVecA p c (σk k i) (σk k j)) (w' k)) a₀ s) =
                rootVecA p c (σk k i) (σk k j) a₀ • w' k := by
              funext s; simp [tensorVec, vecToMat_matToVec hb]
            rw [hrow]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
        | zero =>
          have htz : tensorVec p (altDim p c) b 0 (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)) = 0 := by
            funext t; simp [tensorVec, matToVec]
          rw [htz, map_zero]; convert Submodule.zero_mem _; simp [vecToMat]
        | add r₁ r₂ _ _ ih1 ih2 =>
          rw [tensorVec_add_left, map_add]
          have h1 : (fun s => vecToMat p (altDim p c) b
              (Flin (tensorVec p (altDim p c) b r₁ (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p))) +
               Flin (tensorVec p (altDim p c) b r₂ (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) =
              (fun s => vecToMat p (altDim p c) b (Flin (tensorVec p (altDim p c) b r₁ (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) +
              (fun s => vecToMat p (altDim p c) b (Flin (tensorVec p (altDim p c) b r₂ (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) := by
            funext s; simp [vecToMat]
          rw [h1]; exact Submodule.add_mem _ ih1 ih2
        | smul c' r _ ih =>
          rw [tensorVec_smul_left, map_smul]
          have h1 : (fun s => vecToMat p (altDim p c) b
              (c' • Flin (tensorVec p (altDim p c) b r (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) =
              c' • (fun s => vecToMat p (altDim p c) b (Flin (tensorVec p (altDim p c) b r (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) a₀ s) := by
            funext s; simp [vecToMat]
          rw [h1]; exact Submodule.smul_mem _ _ ih
      exact hrow_col _ hcol
    have hu_row := hrow_in u
    rw [hu] at hu_row
    have hrow_eq : (fun s => vecToMat p (altDim p c) b
        (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w) a₀ s) =
        rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩ a₀ • w := by
      funext s; simp [tensorVec, vecToMat_matToVec hb]
    rw [hrow_eq] at hu_row
    have hsc := Submodule.smul_mem _ (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩ a₀)⁻¹ hu_row
    rwa [smul_smul, inv_mul_cancel₀ ha₀, one_smul] at hsc
  have hw'_ind : LinearIndependent (ZMod p) w' :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hw'_span.ge (by simp [Module.finrank_fin_fun])
  -- Use `Γ_model(OB_diag)` to force `σk k = σk ⟨0, hb⟩` for ALL `k : Fin b`!
  let σ₀ : Perm (Fin c) := σk ⟨0, hb⟩
  have hmem_Wd : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c b OB_diag ↔
      ∃ u ∈ OB_diag, ∃ s t : Fin c, s ≠ t ∧ z = tensorVec p (altDim p c) b (rootVecA p c s t) u := fun z => by
    simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨u, hu, s, t, h⟩ => by split_ifs at h with hst; exact ⟨u, hu, s, t, hst, (Option.some.inj h).symm⟩,
           fun ⟨u, hu, s, t, hst, h⟩ => ⟨u, hu, s, t, by simp [hst, h]⟩⟩
  have hpair_eq : ∀ (k : Fin b) (i j : Fin c), i ≠ j →
      ({σk k i, σk k j} : Finset (Fin c)) = {σ₀ i, σ₀ j} := by
    intro k i j hij
    have hedge_d : gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag)) (e 0)
        (e (tensorVec p (altDim p c) b (rootVecA p c i j) (fun _ => 1))) = true := by
      rw [modelGraphOfGenList_adj_iff]
      simp only [e, m, Equiv.symm_apply_apply, sub_zero, ne_eq, Equiv.apply_eq_iff_eq]
      refine ⟨fun h => tensorVec_rootVecA_ne_zero (by omega) hb hij (hOBd0 _ hOBd_one) h.symm,
        Or.inl ((hmem_Wd _).2 ⟨_, hOBd_one, i, j, hij, rfl⟩)⟩
    have hψ_edge := (hψ2 (e 0) (e (tensorVec p (altDim p c) b (rootVecA p c i j) (fun _ => 1)))).trans hedge_d
    rw [hψ0, modelGraphOfGenList_adj_iff] at hψ_edge
    have hFd_mem : F (tensorVec p (altDim p c) b (rootVecA p c i j) (fun _ => 1)) ∈ genW2Tensor p c b OB_diag := by
      rcases hψ_edge.2 with h1 | h2
      · simpa [F, e, m] using h1
      · have hneg : -F (tensorVec p (altDim p c) b (rootVecA p c i j) (fun _ => 1)) ∈ genW2Tensor p c b OB_diag := by
          simpa [F, e, m] using h2
        obtain ⟨u, hu, s, t, hst, heq⟩ := (hmem_Wd _).1 hneg
        refine (hmem_Wd _).2 ⟨u, hu, t, s, hst.symm, ?_⟩
        rw [tensorVec_rootVecA_neg s t u, ← heq, neg_neg]
    obtain ⟨u_d, _, i', j', hi'j', hFd_eq⟩ := (hmem_Wd _).1 hFd_mem
    -- Expand `u_d` in the basis `w'`!
    have hu_d_in : u_d ∈ Submodule.span (ZMod p) (Set.range w') := by rw [hw'_span]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hu_d_in
    obtain ⟨lam, hlam⟩ := hu_d_in
    -- Compare `F (r_{i j} ⊗ (fun _ => 1)) = ∑ r, r_{σk r i, σk r j} ⊗ w' r` with `r_{i' j'} ⊗ (∑ r, lam r • w' r)`!
    have hone_sum : (fun _ : Fin b => (1 : ZMod p)) = ∑ r : Fin b, Pi.single (M := fun _ => ZMod p) r (1 : ZMod p) := by
      funext s; simp [Finset.sum_apply, Pi.single_apply]
    have hF_sum : F (tensorVec p (altDim p c) b (rootVecA p c i j) (fun _ => 1)) =
        ∑ r : Fin b, tensorVec p (altDim p c) b (rootVecA p c (σk r i) (σk r j)) (w' r) := by
      rw [hone_sum]
      have ht_sum : tensorVec p (altDim p c) b (rootVecA p c i j)
          (∑ r : Fin b, Pi.single (M := fun _ => ZMod p) r (1 : ZMod p)) =
          ∑ r : Fin b, tensorVec p (altDim p c) b (rootVecA p c i j)
            (Pi.single (M := fun _ => ZMod p) r (1 : ZMod p)) := by
        funext t
        simp only [tensorVec, matToVec, Finset.sum_apply, ← Finset.mul_sum, Pi.single_apply]
      rw [ht_sum]; change Flin (∑ r : Fin b, _) = _; rw [map_sum]
      exact Finset.sum_congr rfl fun r _ => hw'_act r i j hij
    have hcoeff_eq : ∀ (r : Fin b), rootVecA p c (σk r i) (σk r j) = lam r • rootVecA p c i' j' := by
      intro r; funext a
      have hrow_eq : ∑ q : Fin b, rootVecA p c (σk q i) (σk q j) a • w' q =
          ∑ q : Fin b, (lam q * rootVecA p c i' j' a) • w' q := by
        funext s
        have h1 := congrFun (congrFun (congrArg (vecToMat p (altDim p c) b) (hF_sum.symm.trans hFd_eq)) a) s
        have hL : vecToMat p (altDim p c) b
            (∑ q : Fin b, tensorVec p (altDim p c) b (rootVecA p c (σk q i) (σk q j)) (w' q)) a s =
            (∑ q : Fin b, rootVecA p c (σk q i) (σk q j) a • w' q) s := by
          simp only [vecToMat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun q _ => ?_
          have := congrFun (congrFun (vecToMat_matToVec hb (fun x y => rootVecA p c (σk q i) (σk q j) x * w' q y)) a) s
          simpa [tensorVec, vecToMat] using this
        have hR : vecToMat p (altDim p c) b (tensorVec p (altDim p c) b (rootVecA p c i' j') u_d) a s =
            (∑ q : Fin b, (lam q * rootVecA p c i' j' a) • w' q) s := by
          rw [tensorVec, vecToMat_matToVec hb, ← hlam]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
        rw [← hL, ← hR]; exact h1
      have hsub0 : ∑ q : Fin b, (rootVecA p c (σk q i) (σk q j) a - lam q * rootVecA p c i' j' a) • w' q = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, hrow_eq, sub_self]
      have h0 := (Fintype.linearIndependent_iff.1 hw'_ind _ hsub0) r
      exact sub_eq_zero.1 h0
    have hset_i'j' : ∀ r : Fin b, ({σk r i, σk r j} : Finset (Fin c)) = {i', j'} := by
      intro r
      have hlam_nz : lam r ≠ 0 := fun h0 => by
        have hrz := hcoeff_eq r; rw [h0, zero_smul] at hrz
        exact tensorVec_rootVecA_ne_zero (by omega) hb ((σk r).injective.ne hij)
          (by intro h; exact one_ne_zero (congrFun h ⟨0, hb⟩) : (fun _ : Fin b => (1 : ZMod p)) ≠ 0)
          (by funext t; simp [tensorVec, matToVec, hrz])
      have hten1 : tensorVec p (altDim p c) 1 (rootVecA p c (σk r i) (σk r j)) (fun _ => 1) =
          tensorVec p (altDim p c) 1 (rootVecA p c i' j') (fun _ => lam r) := by
        funext t; simp [tensorVec, matToVec, hcoeff_eq r, mul_comm]
      rcases (tensorVec_rootVecA_eq_iff (by omega) le_rfl ((σk r).injective.ne hij) hi'j'
          (fun h => one_ne_zero (congrFun h 0)) (fun h => hlam_nz (congrFun h 0))).1 hten1 with
        ⟨hA, hB, _⟩ | ⟨hA, hB, _⟩
      · rw [hA, hB]
      · rw [hA, hB, Finset.pair_comm]
    rw [hset_i'j' k, ← hset_i'j' ⟨0, hb⟩]
  have hσ_eq : ∀ k : Fin b, σk k = σ₀ := by
    intro k; refine Equiv.ext fun i => ?_
    let j₁ : Fin c := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    let j₂ : Fin c := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
    have hij₁ : i ≠ j₁ := by intro h; dsimp only [j₁] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
    have hij₂ : i ≠ j₂ := by intro h; dsimp only [j₂] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
    have hj₁₂ : j₁ ≠ j₂ := by by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [j₁, j₂, h0, h1, Fin.ext_iff]
    have hm1 : σk k i ∈ ({σ₀ i, σ₀ j₁} : Finset (Fin c)) := by rw [← hpair_eq k i j₁ hij₁]; simp
    have hm2 : σk k i ∈ ({σ₀ i, σ₀ j₂} : Finset (Fin c)) := by rw [← hpair_eq k i j₂ hij₂]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    rcases hm1 with h1 | h1
    · exact h1
    · rcases hm2 with h2 | h2
      · exact h2
      · exact absurd (σ₀.injective (h1.symm.trans h2)) hj₁₂
  -- Verify `haligned` for every `w ∈ OB` and invoke `aut_model_bGe2_of_aligned`!
  have haligned : ∀ w ∈ OB, ∃ w'' : Fin b → ZMod p, (w'' ∈ OB ∨ -w'' ∈ OB) ∧
      ∀ i j : Fin c, i ≠ j →
        e.symm (ψ (e (tensorVec p (altDim p c) b (rootVecA p c i j) w))) =
          tensorVec p (altDim p c) b (rootVecA p c (σ₀ i) (σ₀ j)) w'' := by
    intro w hw
    let w'' : Fin b → ZMod p := ∑ k : Fin b, w k • w' k
    have hact_w : ∀ i j : Fin c, i ≠ j →
        F (tensorVec p (altDim p c) b (rootVecA p c i j) w) =
          tensorVec p (altDim p c) b (rootVecA p c (σ₀ i) (σ₀ j)) w'' := fun i j hij => by
      have hw_sum : w = ∑ k : Fin b, w k • Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) := by
        funext s; simp [Finset.sum_apply, Pi.single_apply]
      have ht_sum : tensorVec p (altDim p c) b (rootVecA p c i j) w =
          ∑ k : Fin b, w k • tensorVec p (altDim p c) b (rootVecA p c i j)
            (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)) := by
        conv_lhs => rw [hw_sum]
        funext t; simp only [tensorVec, matToVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [ht_sum]; change Flin (∑ k : Fin b, _) = _; rw [map_sum]
      have hterm : (∑ k : Fin b, Flin (w k • tensorVec p (altDim p c) b (rootVecA p c i j)
          (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)))) =
          ∑ k : Fin b, w k • tensorVec p (altDim p c) b (rootVecA p c (σ₀ i) (σ₀ j)) (w' k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]; change w k • F _ = _; rw [hw'_act k i j hij, hσ_eq k]
      rw [hterm]; funext t
      simp only [tensorVec, matToVec, w'', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    obtain ⟨σ_w, w_s, hws_mem, hws_act⟩ := hslice w hw
    have h01 : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hw''_nz : w'' ≠ 0 := fun h0 => by
      have heq := (hact_w ⟨0, by omega⟩ ⟨1, by omega⟩ h01).symm.trans (hws_act ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
      rw [h0, tensorVec_zero_right] at heq
      have hws_nz : w_s ≠ 0 := by rcases hws_mem with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
      exact tensorVec_rootVecA_ne_zero (by omega) hb (σ_w.injective.ne h01) hws_nz heq.symm
    have hws_nz : w_s ≠ 0 := by rcases hws_mem with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
    have hw''_mem : w'' ∈ OB ∨ -w'' ∈ OB := by
      have heq := (hact_w ⟨0, by omega⟩ ⟨1, by omega⟩ h01).symm.trans (hws_act ⟨0, by omega⟩ ⟨1, by omega⟩ h01)
      rcases (tensorVec_rootVecA_eq_iff (by omega) hb (σ₀.injective.ne h01) (σ_w.injective.ne h01)
          hw''_nz hws_nz).1 heq with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · rwa [h]
      · rw [h]; rcases hws_mem with h1 | h1; exact Or.inr (by simpa using h1); exact Or.inl (by simpa using h1)
    exact ⟨w'', hw''_mem, hact_w⟩
  obtain ⟨T, Tinv, hT1, hT2, hψ_eq⟩ := aut_model_bGe2_of_aligned hp hc hb hpb hOB0 hOBspan ψ hψ0 hψ1 σ₀ haligned
  refine ⟨v₀, σ₀, T, Tinv, hT1, hT2, ?_⟩
  calc φ = modelTransPerm p m (p ^ m) hp rfl v₀ * ψ := by
        dsimp only [ψ]; rw [← mul_assoc, ← modelTransPerm_add, add_neg_cancel, modelTransPerm_zero, one_mul]
    _ = _ := by rw [hψ_eq]

/-! ### Section 3: Completeness of `reconRawTensor` and `alignTensorModel` -/

/-- Completeness of `buildIndepSlices` for any `r ≤ b` when `OB₀` spans `Fin b → ZMod p`. -/
lemma buildIndepSlices_complete {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    {OB₀ : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB₀, w ≠ 0)
    (hOBspan : Submodule.span (ZMod p) (OB₀.toFinset : Set (Fin b → ZMod p)) = ⊤)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v = gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB₀)) (ψ u) (ψ v))
    (base : Fin Γ.N) :
    let e := zvecEquivFin p (altDim p c * b) hp
    let x₀ := e.symm (ψ base)
    ∀ (r : ℕ), r ≤ b →
      ∃ (S : Fin r → Fin c → Fin c → Fin Γ.N) (covered : List (Fin Γ.N))
        (σ : Fin r → Perm (Fin c)) (w : Fin r → Fin b → ZMod p),
        buildIndepSlices Γ p c hc base (nbrList Γ base) r = some (S, covered) ∧
        (∀ j, w j ∈ OB₀ ∨ -w j ∈ OB₀) ∧
        LinearIndependent (ZMod p) w ∧
        (∀ j (i₁ i₂ : Fin c), i₁ ≠ i₂ →
          S j i₁ i₂ = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ j i₁) (σ j i₂)) (w j)))) ∧
        ∃ hlen : covered.length = p ^ (altDim p c * r),
          ∀ cols : Fin r → Fin (altDim p c) → ZMod p,
            covered.get (finCongr hlen.symm (blockToIdx p (altDim p c) hp r fun j => zvecEquivFin p (altDim p c) hp (cols j))) =
              ψ.symm (e (x₀ + ∑ j : Fin r, tensorVec p (altDim p c) b (permActA p c (σ j) (cols j)) (w j))) := by
  classical
  intro e x₀ r
  have hbase_eq : base = ψ.symm (e x₀) := by simp [x₀]
  have hmem_W : ∀ z : Fin (altDim p c * b) → ZMod p, z ∈ genW2Tensor p c b OB₀ ↔
      ∃ w ∈ OB₀, ∃ s t : Fin c, s ≠ t ∧ z = tensorVec p (altDim p c) b (rootVecA p c s t) w := fun z => by
    simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨w, hw, s, t, h⟩ => by split_ifs at h with hst; exact ⟨w, hw, s, t, hst, (Option.some.inj h).symm⟩,
           fun ⟨w, hw, s, t, hst, h⟩ => ⟨w, hw, s, t, by simp [hst, h]⟩⟩
  have hW_neg : ∀ z, z ∈ genW2Tensor p c b OB₀ → -z ∈ genW2Tensor p c b OB₀ := fun z hz => by
    obtain ⟨w, hw, s, t, hst, rfl⟩ := (hmem_W z).1 hz
    exact (hmem_W _).2 ⟨w, hw, t, s, hst.symm, (tensorVec_rootVecA_neg s t w).symm⟩
  have hadj_vec : ∀ u v : Fin (altDim p c * b) → ZMod p,
      gAdj Γ (ψ.symm (e u)) (ψ.symm (e v)) = true ↔ v - u ∈ genW2Tensor p c b OB₀ := fun u v => by
    rw [hψ, ψ.apply_symm_apply, ψ.apply_symm_apply, modelGraphOfGenList_adj_iff]
    simp only [e, Equiv.symm_apply_apply, ne_eq, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩; exact h1; simpa [neg_sub] using hW_neg _ h2
    · intro h1; refine ⟨fun h => ?_, Or.inl h1⟩
      subst h; rw [sub_self] at h1
      obtain ⟨w, hw, s, t, hst, heq⟩ := (hmem_W 0).1 h1
      exact tensorVec_rootVecA_ne_zero (by omega) hb hst (hOB0 w hw) heq.symm
  induction r with
  | zero =>
    intro _
    refine ⟨Fin.elim0, [base], Fin.elim0, Fin.elim0, rfl, fun j => j.elim0,
      linearIndependent_empty_type, fun j => j.elim0, rfl, fun _ => by simp [blockToIdx, hbase_eq]⟩
  | succ r ih =>
    intro hrb
    obtain ⟨S_prev, covered, σ_prev, w_prev, hbuild, hw_prev, hind_prev, hS_prev, hlen_p, hcov_p⟩ := ih (by omega)
    let Wr : Submodule (ZMod p) (Fin b → ZMod p) := Submodule.span (ZMod p) (Set.range w_prev)
    -- Show `∃ w* ∈ OB₀, w* ∉ Wr`, hence `∃ u ∈ nbrList Γ base, u ∉ covered`!
    have hWr_ne_top : Wr ≠ ⊤ := by
      intro htop
      have hfr1 : Module.finrank (ZMod p) Wr = r := by
        rw [finrank_span_eq_card hind_prev, Fintype.card_fin]
      have hfr2 : Module.finrank (ZMod p) Wr = b := by
        rw [htop, finrank_top, Module.finrank_fin_fun]
      omega
    have hex_w : ∃ w₀ ∈ OB₀, w₀ ∉ Wr := by
      by_contra hno; push Not at hno
      apply hWr_ne_top
      rw [eq_top_iff, ← hOBspan, Submodule.span_le]
      intro w hw; exact hno w (List.mem_toFinset.1 hw)
    obtain ⟨w_star, hw_star_OB, hw_star_not⟩ := hex_w
    have hex_uncov : ∃ u ∈ nbrList Γ base, (!decide (u ∈ covered)) = true := by
      let i0 : Fin c := ⟨0, by omega⟩; let i1 : Fin c := ⟨1, by omega⟩
      have h01 : i0 ≠ i1 := by simp [Fin.ext_iff, i0, i1]
      let u_star : Fin Γ.N := ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c i0 i1) w_star))
      refine ⟨u_star, ?_, ?_⟩
      · simp only [nbrList, List.mem_filter, List.mem_finRange, true_and]
        rw [hbase_eq, hadj_vec, add_sub_cancel_left]; exact (hmem_W _).2 ⟨w_star, hw_star_OB, i0, i1, h01, rfl⟩
      · rw [Bool.not_eq_true', decide_eq_false_iff_not]; intro hmem
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.1 hmem
        let bcoords := idxToBlock p (altDim p c) hp r (finCongr hlen_p idx)
        let cols : Fin r → Fin (altDim p c) → ZMod p := fun j => (zvecEquivFin p (altDim p c) hp).symm (bcoords j)
        have hidx_eq : finCongr hlen_p.symm (blockToIdx p (altDim p c) hp r fun j => zvecEquivFin p (altDim p c) hp (cols j)) = idx := by
          have h1 : (fun j => zvecEquivFin p (altDim p c) hp (cols j)) = bcoords := by
            funext j; exact (zvecEquivFin p (altDim p c) hp).apply_symm_apply _
          rw [h1, blockToIdx_idxToBlock hp r]; simp
        have hget := hcov_p cols; rw [hidx_eq, hidx] at hget
        have hten := add_left_cancel (e.injective (ψ.symm.injective hget))
        have hr_ne : rootVecA p c i0 i1 ≠ 0 := fun h0 =>
          tensorVec_rootVecA_ne_zero (by omega) hb h01 (hOB0 _ hw_star_OB) (by funext t; simp [tensorVec, matToVec, h0])
        obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hr_ne
        have hrow : rootVecA p c i0 i1 a₀ • w_star =
            ∑ j : Fin r, permActA p c (σ_prev j) (cols j) a₀ • w_prev j := by
          funext s
          have h1 := congrFun (congrFun (congrArg (vecToMat p (altDim p c) b) hten) a₀) s
          have hL : vecToMat p (altDim p c) b (tensorVec p (altDim p c) b (rootVecA p c i0 i1) w_star) a₀ s =
              (rootVecA p c i0 i1 a₀ • w_star) s := by simp [tensorVec, vecToMat_matToVec hb]
          have hR : vecToMat p (altDim p c) b
              (∑ j : Fin r, tensorVec p (altDim p c) b (permActA p c (σ_prev j) (cols j)) (w_prev j)) a₀ s =
              (∑ j : Fin r, permActA p c (σ_prev j) (cols j) a₀ • w_prev j) s := by
            simp only [vecToMat, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            have := congrFun (congrFun (vecToMat_matToVec hb (fun x y => permActA p c (σ_prev j) (cols j) x * w_prev j y)) a₀) s
            simpa [tensorVec, vecToMat] using this
          rw [← hL, ← hR]; exact h1
        have hin : rootVecA p c i0 i1 a₀ • w_star ∈ Wr := by
          rw [hrow]; exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
        have hsc := Wr.smul_mem (rootVecA p c i0 i1 a₀)⁻¹ hin
        rw [smul_smul, inv_mul_cancel₀ ha₀, one_smul] at hsc
        exact hw_star_not hsc
    cases hfind : (nbrList Γ base).find? fun u => !decide (u ∈ covered) with
    | none =>
      obtain ⟨u, hu, hp'⟩ := hex_uncov
      exact absurd (List.find?_eq_none.1 hfind u hu) (by simp [hp'])
    | some u =>
      have hu_nbr : u ∈ nbrList Γ base := List.mem_of_find?_eq_some hfind
      have hu_notcov : u ∉ covered := by
        have := List.find?_some hfind; simpa using this
      obtain ⟨w_u, hwu_OB, s₀, t₀, hst₀, hu_eq⟩ :
          ∃ w_u ∈ OB₀, ∃ s₀ t₀ : Fin c, s₀ ≠ t₀ ∧
            u = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c s₀ t₀) w_u)) := by
        simp only [nbrList, List.mem_filter, List.mem_finRange, true_and] at hu_nbr
        obtain ⟨zv, rfl⟩ : ∃ zv, u = ψ.symm (e (x₀ + zv)) := ⟨e.symm (ψ u) - x₀, by simp [e]⟩
        rw [hbase_eq, hadj_vec, add_sub_cancel_left] at hu_nbr
        obtain ⟨w_u, hwu_OB, s₀, t₀, hst₀, rfl⟩ := (hmem_W zv).1 hu_nbr
        exact ⟨w_u, hwu_OB, s₀, t₀, hst₀, rfl⟩
      -- Show `w_u ∉ Wr` (otherwise `u ∈ covered`!)
      have hwu_notWr : w_u ∉ Wr := by
        intro hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem
        obtain ⟨c_vec, hc_eq⟩ := hmem
        let cols : Fin r → Fin (altDim p c) → ZMod p := fun j =>
          permActA p c (σ_prev j)⁻¹ (c_vec j • rootVecA p c s₀ t₀)
        have hsum_eq : ∑ j : Fin r, tensorVec p (altDim p c) b (permActA p c (σ_prev j) (cols j)) (w_prev j) =
            tensorVec p (altDim p c) b (rootVecA p c s₀ t₀) w_u := by
          have hpa_inv : ∀ j : Fin r, permActA p c (σ_prev j) (cols j) = c_vec j • rootVecA p c s₀ t₀ := fun j => by
            dsimp only [cols]; rw [← permActA_mul (by omega), mul_inv_cancel, permActA_one (by omega)]
          rw [← hc_eq]
          funext t
          simp only [Finset.sum_apply, tensorVec, matToVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [hpa_inv j]; simp only [Pi.smul_apply, smul_eq_mul]; ring
        have hget := hcov_p cols
        rw [hsum_eq, ← hu_eq] at hget
        exact hu_notcov (hget ▸ List.get_mem _ _)
      obtain ⟨hS_nd, hS_mem⟩ := heavyCompOf_model_eq hp hc hb hpb hOB0 ψ hψ x₀ hwu_OB hst₀
      rw [← hbase_eq, ← hu_eq] at hS_nd hS_mem
      obtain ⟨S_new, σ_new, w_new, hw_new_sign, hrecon, hS_new⟩ :=
        reconSliceCore_complete hp hc hb hpb hOB0 ψ hψ x₀ hwu_OB hS_nd hS_mem
      rw [← hbase_eq] at hrecon
      let S_next : Fin (r + 1) → Fin c → Fin c → Fin Γ.N := Fin.cons S_new S_prev
      let σ_next : Fin (r + 1) → Perm (Fin c) := Fin.cons σ_new σ_prev
      let w_next : Fin (r + 1) → Fin b → ZMod p := Fin.cons w_new w_prev
      have hw_next_OB : ∀ j, w_next j ∈ OB₀ ∨ -w_next j ∈ OB₀ := fun j =>
        Fin.cases (by
          dsimp only [w_next, Fin.cons_zero]
          rcases hw_new_sign with rfl | rfl
          · exact Or.inl hwu_OB
          · exact Or.inr (by simpa using hwu_OB))
          hw_prev j
      have hw_new_notWr : w_new ∉ Wr := by
        rcases hw_new_sign with rfl | rfl
        · exact hwu_notWr
        · intro hm; exact hwu_notWr (by simpa using Wr.neg_mem hm)
      have hind_next : LinearIndependent (ZMod p) w_next := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        rw [Fin.sum_univ_succ] at hg
        have hg0 : g 0 = 0 := by
          by_contra hne
          have h1 : w_new = -(g 0)⁻¹ • ∑ i : Fin r, g i.succ • w_prev i := by
            have h2 : g 0 • w_new = -∑ i : Fin r, g i.succ • w_prev i := eq_neg_of_add_eq_zero_left hg
            have := congrArg ((g 0)⁻¹ • ·) h2
            simpa [smul_smul, inv_mul_cancel₀ hne, smul_neg] using this
          have hin : w_new ∈ Wr := by
            rw [h1]; exact Wr.smul_mem _ (Submodule.sum_mem _ fun i _ => Wr.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩))
          exact hw_new_notWr hin
        rw [hg0, zero_smul, zero_add] at hg
        have hrest := Fintype.linearIndependent_iff.1 hind_prev (fun i => g i.succ) hg
        intro i; exact Fin.cases hg0 hrest i
      have hpair_ind : ∀ i j : Fin (r + 1), i ≠ j → ∀ α β : ZMod p,
          α • w_next i + β • w_next j = 0 → α = 0 ∧ β = 0 := by
        intro i j hij α β hab
        let g : Fin (r + 1) → ZMod p := fun k => if k = i then α else if k = j then β else 0
        have hg0 : ∑ k : Fin (r + 1), g k • w_next k = 0 := by
          rw [Finset.sum_eq_add i j hij (fun k _ hk => by simp [g, hk.1, hk.2])
            (fun hi => absurd (Finset.mem_univ i) hi) (fun hj => absurd (Finset.mem_univ j) hj)]
          simpa [g, hij.symm] using hab
        have h0 := Fintype.linearIndependent_iff.1 hind_next g hg0
        exact ⟨by simpa [g] using h0 i, by simpa [g, hij.symm] using h0 j⟩
      have hS_next_eq : ∀ j (i₁ i₂ : Fin c), i₁ ≠ i₂ →
          S_next j i₁ i₂ = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c (σ_next j i₁) (σ_next j i₂)) (w_next j))) :=
        fun j => Fin.cases hS_new hS_prev j
      obtain ⟨covered', hexp, hlen', hcov'⟩ :=
        expandMultiTree_spec hp hc hb hpb hOB0 ψ hψ (r + 1) x₀ σ_next w_next S_next hw_next_OB hpair_ind hS_next_eq
      rw [← hbase_eq] at hexp
      refine ⟨S_next, covered', σ_next, w_next, ?_, hw_next_OB, hind_next, hS_next_eq, hlen', hcov'⟩
      unfold buildIndepSlices; rw [hbuild]; dsimp only; rw [hfind]; dsimp only; rw [hrecon]; dsimp only; rw [hexp]

/-- Completeness of `reconRawTensor`: produces `(φ_raw, φ_raw_inv)` together with a basis
`w : Fin b → Fin b → ZMod p` (`w k ∈ OB₀ ∨ -w k ∈ OB₀`) and per-column permutations `σ : Fin b → Perm (Fin c)`. -/
theorem reconRawTensor_complete {Γ : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 1 ≤ b) (hpb : p ^ b + 3 < c)
    (hN : Γ.N = p ^ (altDim p c * b))
    {OB₀ : List (Fin b → ZMod p)} (hOB0 : ∀ w ∈ OB₀, w ≠ 0)
    (hOBspan : Submodule.span (ZMod p) (OB₀.toFinset : Set (Fin b → ZMod p)) = ⊤)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v = gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB₀)) (ψ u) (ψ v)) :
    let e := zvecEquivFin p (altDim p c * b) hp
    let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
    let x₀ := e.symm (ψ base)
    ∃ (φ_raw : Fin Γ.N → Fin (p ^ (altDim p c * b))) (φ_raw_inv : Fin (p ^ (altDim p c * b)) → Fin Γ.N)
      (σ : Fin b → Perm (Fin c)) (w : Fin b → Fin b → ZMod p),
      reconRawTensor Γ p c b hp hc hN = some (φ_raw, φ_raw_inv) ∧
      (∀ k, w k ∈ OB₀ ∨ -w k ∈ OB₀) ∧
      LinearIndependent (ZMod p) w ∧
      (∀ u, φ_raw_inv (φ_raw u) = u) ∧ (∀ x, φ_raw (φ_raw_inv x) = x) ∧
      (∀ v : Fin (altDim p c * b) → ZMod p,
        φ_raw_inv (e v) = ψ.symm (e (x₀ + ∑ k : Fin b,
          tensorVec p (altDim p c) b (permActA p c (σ k) (fun i => vecToMat p (altDim p c) b v i k)) (w k)))) := by
  classical
  intro e base x₀
  obtain ⟨S, covered, σ, w, hbuild, hw_OB, hind, _, hlen, hcov⟩ :=
    buildIndepSlices_complete hp hc hb hpb hOB0 hOBspan ψ hψ base b le_rfl
  let φ_inv : Fin (p ^ (altDim p c * b)) → Fin Γ.N := fun x =>
    covered.get (finCongr hlen.symm (vecToBlockIdx p (altDim p c) b hp (e.symm x)))
  let φ : Fin Γ.N → Fin (p ^ (altDim p c * b)) := fun u =>
    invTableFin (Nat.pow_pos (by omega)) φ_inv u
  have hφinv_vec : ∀ v : Fin (altDim p c * b) → ZMod p,
      φ_inv (e v) = ψ.symm (e (x₀ + ∑ k : Fin b,
        tensorVec p (altDim p c) b (permActA p c (σ k) (fun i => vecToMat p (altDim p c) b v i k)) (w k))) := by
    intro v
    dsimp only [φ_inv, vecToBlockIdx]; rw [e.symm_apply_apply]; exact hcov _
  have hφinv_inj : Function.Injective φ_inv := by
    intro x₁ x₂ h12
    obtain ⟨v₁, rfl⟩ := e.surjective x₁; obtain ⟨v₂, rfl⟩ := e.surjective x₂
    rw [hφinv_vec v₁, hφinv_vec v₂] at h12
    have hsum := add_left_cancel (e.injective (ψ.symm.injective h12))
    have hcols : ∀ (k : Fin b) (i : Fin (altDim p c)),
        permActA p c (σ k) (fun r => vecToMat p (altDim p c) b v₁ r k) i =
        permActA p c (σ k) (fun r => vecToMat p (altDim p c) b v₂ r k) i := by
      intro k i
      have hrow : ∑ q : Fin b, (permActA p c (σ q) (fun r => vecToMat p (altDim p c) b v₁ r q) i -
          permActA p c (σ q) (fun r => vecToMat p (altDim p c) b v₂ r q) i) • w q = 0 := by
        funext s
        have h1 := congrFun (congrFun (congrArg (vecToMat p (altDim p c) b) hsum) i) s
        have hvm : ∀ v : Fin (altDim p c * b) → ZMod p,
            vecToMat p (altDim p c) b
              (∑ q : Fin b, tensorVec p (altDim p c) b (permActA p c (σ q) (fun r => vecToMat p (altDim p c) b v r q)) (w q)) i s =
            ∑ q : Fin b, permActA p c (σ q) (fun r => vecToMat p (altDim p c) b v r q) i * w q s := fun v => by
          simp only [vecToMat, Finset.sum_apply]
          refine Finset.sum_congr rfl fun q _ => ?_
          have := congrFun (congrFun (vecToMat_matToVec hb (fun x y => permActA p c (σ q) (fun r => vecToMat p (altDim p c) b v r q) x * w q y)) i) s
          simpa [tensorVec, vecToMat] using this
        rw [hvm v₁, hvm v₂] at h1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, h1, sub_self, Pi.zero_apply]
      exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ hrow k)
    congr 1; rw [← matToVec_vecToMat hb v₁, ← matToVec_vecToMat hb v₂]; congr 1
    funext i k
    have hpa : permActA p c (σ k) (fun r => vecToMat p (altDim p c) b v₁ r k) =
        permActA p c (σ k) (fun r => vecToMat p (altDim p c) b v₂ r k) := funext fun r => hcols k r
    have heq : (fun r => vecToMat p (altDim p c) b v₁ r k) = (fun r => vecToMat p (altDim p c) b v₂ r k) := by
      apply (altVecEquivDeletedPerm p c (by omega)).injective
      apply (deletedPermLinear (ZMod p) c (σ k)).injective
      rw [← permActA_eq_equiv (by omega), ← permActA_eq_equiv (by omega), hpa]
    exact congrFun heq i
  have hbij : Function.Bijective φ_inv := (Fintype.bijective_iff_injective_and_card φ_inv).2 ⟨hφinv_inj, by simp [hN]⟩
  have hbij2 : ∀ x, φ (φ_inv x) = x := fun x => by
    dsimp only [φ, invTableFin]
    cases hf : (List.finRange (p ^ (altDim p c * b))).find? fun j => decide (φ_inv j = φ_inv x) with
    | none => exact absurd (List.find?_eq_none.1 hf x (List.mem_finRange x)) (by simp)
    | some j => simp only [Option.getD_some]; exact hφinv_inj (by simpa using List.find?_some hf)
  have hbij1 : ∀ u, φ_inv (φ u) = u := fun u => by obtain ⟨x, rfl⟩ := hbij.2 u; rw [hbij2]
  refine ⟨φ, φ_inv, σ, w, ?_, hw_OB, hind, hbij1, hbij2, hφinv_vec⟩
  unfold reconRawTensor; dsimp only; rw [hbuild]; dsimp only; rw [dif_pos hlen]

/-- Completeness of `alignTensorModel`: given `Γ` and `Γ_diag` in the SAME `ψ`-coordinates where
`Γ_diag` contains `w_sum := ∑ k, w k` for the basis `w` returned by `reconRawTensor Γ`,
`alignTensorModel` returns `some (OB, OB_diag, φ, φ_inv)`! -/
theorem alignTensorModel_complete {Γ Γ_diag : GraphData} {p c b : ℕ} [Fact p.Prime]
    (hp : 2 ≤ p) (hc : 10 ≤ c) (hb : 2 ≤ b) (hpb : p ^ b + 3 < c)
    (hN : Γ.N = p ^ (altDim p c * b)) (hNd : Γ_diag.N = p ^ (altDim p c * b))
    {OB₀ OB_diag₀ : List (Fin b → ZMod p)}
    (hOB0 : ∀ w ∈ OB₀, w ≠ 0)
    (hOBspan : Submodule.span (ZMod p) (OB₀.toFinset : Set (Fin b → ZMod p)) = ⊤)
    (hOBd0 : ∀ w ∈ OB_diag₀, w ≠ 0)
    (ψ : Fin Γ.N ≃ Fin (p ^ (altDim p c * b)))
    (hψ : ∀ u v, gAdj Γ u v = gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB₀)) (ψ u) (ψ v))
    (hψd : ∀ u v, gAdj Γ_diag u v = gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_diag₀))
      (ψ (finCongr (hNd.trans hN.symm) u)) (ψ (finCongr (hNd.trans hN.symm) v)))
    {φ_raw : Fin Γ.N → Fin (p ^ (altDim p c * b))} {φ_raw_inv : Fin (p ^ (altDim p c * b)) → Fin Γ.N}
    {σ : Fin b → Perm (Fin c)} {w : Fin b → Fin b → ZMod p}
    (hraw : reconRawTensor Γ p c b hp hc hN = some (φ_raw, φ_raw_inv))
    (hw_OB : ∀ k, w k ∈ OB₀ ∨ -w k ∈ OB₀)
    (hind : LinearIndependent (ZMod p) w)
    (hbij1_r : ∀ u, φ_raw_inv (φ_raw u) = u) (hbij2_r : ∀ x, φ_raw (φ_raw_inv x) = x)
    (hφraw_vec : ∀ v : Fin (altDim p c * b) → ZMod p,
      φ_raw_inv (zvecEquivFin p (altDim p c * b) hp v) = ψ.symm (zvecEquivFin p (altDim p c * b) hp
        ((zvecEquivFin p (altDim p c * b) hp).symm (ψ ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩) +
         ∑ k : Fin b, tensorVec p (altDim p c) b (permActA p c (σ k) (fun i => vecToMat p (altDim p c) b v i k)) (w k))))
    (hw_sum_in : (∑ k : Fin b, w k) ∈ OB_diag₀) :
    (alignTensorModel Γ Γ_diag p c b hp hc hb hN hNd).isSome = true := by
  classical
  let m := altDim p c * b
  let e := zvecEquivFin p m hp
  let base : Fin Γ.N := ⟨0, by rw [hN]; exact Nat.pow_pos (by omega)⟩
  let base_d : Fin Γ_diag.N := ⟨0, by rw [hNd]; exact Nat.pow_pos (by omega)⟩
  let x₀ : Fin m → ZMod p := e.symm (ψ base)
  have hbase_eq : base = ψ.symm (e x₀) := by simp [x₀]
  have hbase_cast : finCongr (hNd.trans hN.symm) base_d = base := Fin.ext rfl
  have hw_span : Submodule.span (ZMod p) (Set.range w) = ⊤ := by
    have hfr : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range w)) = Module.finrank (ZMod p) (Fin b → ZMod p) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin, Module.finrank_fin_fun]
    exact Submodule.eq_top_of_finrank_eq hfr
  -- Linear basis equivalence `W : (Fin b → ZMod p) ≃ₗ (Fin b → ZMod p)` sending `Pi.single k 1 ↦ w k`!
  let Wmap : (Fin b → ZMod p) →ₗ[ZMod p] (Fin b → ZMod p) :=
    { toFun := fun u => ∑ k : Fin b, u k • w k
      map_add' := fun u₁ u₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r u => by simp [Finset.smul_sum, smul_smul] }
  have hW_inj : Function.Injective Wmap := by
    intro u₁ u₂ h12
    have h0 : ∑ k : Fin b, (u₁ k - u₂ k) • w k = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]; exact sub_eq_zero.2 h12
    funext k; exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hind _ h0 k)
  let Weq : (Fin b → ZMod p) ≃ₗ[ZMod p] (Fin b → ZMod p) :=
    LinearEquiv.ofBijective Wmap (Finite.injective_iff_bijective.1 hW_inj)
  have hW_basis : ∀ k : Fin b, Weq (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p)) = w k := fun k => by
    change ∑ j : Fin b, Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) j • w j = w k
    rw [Finset.sum_eq_single k] <;> simp (config := { contextual := true }) [Pi.single_apply]
  have hW_one : Weq (fun _ => 1) = ∑ k : Fin b, w k := by
    change ∑ k : Fin b, (1 : ZMod p) • w k = _; simp
  -- Formula for `φ_raw (ψ.symm (e (x₀ + r_{s t} ⊗ u)))`: column `k` is `(Weq.symm u k) • rootVecA ((σ k)⁻¹ s) ((σ k)⁻¹ t)`!
  have hφraw_root : ∀ (s t : Fin c) (hs : s ≠ t) (u : Fin b → ZMod p),
      let v : Fin m → ZMod p := matToVec p (altDim p c) b fun i k =>
        Weq.symm u k * rootVecA p c ((σ k)⁻¹ s) ((σ k)⁻¹ t) i
      e.symm (φ_raw (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c s t) u)))) = v := by
    intro s t _ u v
    apply e.injective; rw [e.apply_symm_apply]
    have hinv : φ_raw_inv (e v) = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c s t) u)) := by
      rw [hφraw_vec v]; congr 3
      have hcol : ∀ k : Fin b, permActA p c (σ k) (fun i => vecToMat p (altDim p c) b v i k) =
          Weq.symm u k • rootVecA p c s t := fun k => by
        have h1 : (fun i => vecToMat p (altDim p c) b v i k) = Weq.symm u k • rootVecA p c ((σ k)⁻¹ s) ((σ k)⁻¹ t) := by
          funext i; simp [v, vecToMat_matToVec (by omega : 1 ≤ b)]
        rw [h1, permActA_smul (by omega), permActA_rootVecA (by omega),
          Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hu_eq : u = ∑ k : Fin b, Weq.symm u k • w k := (Weq.apply_symm_apply u).symm
      conv_rhs => rw [hu_eq]
      funext idx
      simp only [Finset.sum_apply, tensorVec, matToVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [hcol k]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [← hinv, hbij2_r]
  -- `matchRootSpan` uniquely extracts `(min a b', max a b')` from `r • rootVecA a b'` (`r ≠ 0`, `a ≠ b'`)!
  have hmatch_spec : ∀ (a b' : Fin c) (hab : a ≠ b') (r : ZMod p) (hr : r ≠ 0),
      matchRootSpan p c (r • rootVecA p c a b') =
        some (if a < b' then a else b', if a < b' then b' else a) := by
    intro a b' hab r hr
    let lo := if a < b' then a else b'
    let hi := if a < b' then b' else a
    have hlohi : lo < hi := by
      dsimp only [lo, hi]; split_ifs with h
      · exact h
      · exact lt_of_le_of_ne (not_lt.1 h) hab.symm
    have hmem_pair : (lo, hi) ∈ ((List.finRange c).flatMap fun i =>
        ((List.finRange c).filter fun j => decide (i < j)).map fun j => (i, j)) := by
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨lo, hi, hlohi, rfl⟩
    have hpred_true : ((List.finRange p).any fun s =>
        s.1 != 0 && decide (r • rootVecA p c a b' = (s.1 : ZMod p) • rootVecA p c lo hi)) = true := by
      rw [List.any_eq_true]
      haveI : NeZero p := ⟨by omega⟩
      by_cases hlt : a < b'
      · refine ⟨⟨r.val, ZMod.val_lt r⟩, List.mem_finRange _, ?_⟩
        have hrv : r.val ≠ 0 := fun h0 => hr (by rw [← ZMod.natCast_zmod_val r, h0]; simp)
        simp [lo, hi, hlt, hrv]
      · refine ⟨⟨(-r).val, ZMod.val_lt (-r)⟩, List.mem_finRange _, ?_⟩
        have hrv : (-r).val ≠ 0 := fun h0 => hr (neg_eq_zero.1 (by rw [← ZMod.natCast_zmod_val (-r), h0]; simp))
        simp only [lo, hi, hlt, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ZMod.natCast_zmod_val]
        exact ⟨hrv, by rw [neg_smul, ← smul_neg, rootVecA_neg]⟩
    have hpred_uniq : ∀ pr : Fin c × Fin c, pr.1 < pr.2 →
        ((List.finRange p).any fun s =>
          s.1 != 0 && decide (r • rootVecA p c a b' = (s.1 : ZMod p) • rootVecA p c pr.1 pr.2)) = true →
        pr = (lo, hi) := by
      intro ⟨u, v⟩ huv hpr
      rw [List.any_eq_true] at hpr
      obtain ⟨s, _, hs⟩ := hpr
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hs
      have hsnz : (s.1 : ZMod p) ≠ 0 := fun h0 => hs.1 (by
        have hd := (ZMod.natCast_eq_zero_iff s.1 p).1 h0
        have := s.isLt; exact Nat.eq_zero_of_dvd_of_lt hd this)
      have hten1 : tensorVec p (altDim p c) 1 (rootVecA p c a b') (fun _ => r) =
          tensorVec p (altDim p c) 1 (rootVecA p c u v) (fun _ => (s.1 : ZMod p)) := by
        funext t
        have h2 := congrFun hs.2 ⟨t.1, by simpa using t.isLt⟩
        simp only [Pi.smul_apply, smul_eq_mul] at h2
        simp only [tensorVec, matToVec, Nat.div_one]
        rw [mul_comm, h2, mul_comm]
      rcases (tensorVec_rootVecA_eq_iff (by omega) le_rfl hab (ne_of_lt huv)
          (fun h => hr (congrFun h 0)) (fun h => hsnz (congrFun h 0))).1 hten1 with
        ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
      · subst h1; subst h2; simp [lo, hi, huv]
      · have hnot : ¬ v < u := not_lt.2 (le_of_lt huv)
        simp [lo, hi, h1, h2, hnot]
    unfold matchRootSpan
    cases hf : ((List.finRange c).flatMap fun i =>
        ((List.finRange c).filter fun j => decide (i < j)).map fun j => (i, j)).find? _ with
    | none => exact absurd (List.find?_eq_none.1 hf (lo, hi) hmem_pair) (by simp [hpred_true])
    | some pr =>
      have hm := List.mem_of_find?_eq_some hf
      simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hm
      obtain ⟨i, j, hij, rfl⟩ := hm
      have hfs := List.find?_some hf
      rw [hpred_uniq (i, j) hij hfs]
  -- Show `recColPerm k = some ((σ k)⁻¹ * σ ⟨0, by omega⟩)` for every `k : Fin b`!
  let k0 : Fin b := ⟨0, by omega⟩
  let π_true (k : Fin b) : Perm (Fin c) := (σ k)⁻¹ * σ k0
  have hmem_Wd : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c b OB_diag₀ ↔
      ∃ u ∈ OB_diag₀, ∃ s t : Fin c, s ≠ t ∧ z = tensorVec p (altDim p c) b (rootVecA p c s t) u := fun z => by
    simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
    exact ⟨fun ⟨u, hu, s, t, h⟩ => by split_ifs at h with hst; exact ⟨u, hu, s, t, hst, (Option.some.inj h).symm⟩,
           fun ⟨u, hu, s, t, hst, h⟩ => ⟨u, hu, s, t, by simp [hst, h]⟩⟩
  have hWd_neg : ∀ z, z ∈ genW2Tensor p c b OB_diag₀ → -z ∈ genW2Tensor p c b OB_diag₀ := fun z hz => by
    obtain ⟨u, hu, s, t, hst, rfl⟩ := (hmem_Wd z).1 hz
    exact (hmem_Wd _).2 ⟨u, hu, t, s, hst.symm, (tensorVec_rootVecA_neg s t u).symm⟩
  have hadj_d : ∀ u v : Fin m → ZMod p,
      gAdj Γ_diag (finCongr (hN.trans hNd.symm) (ψ.symm (e u))) (finCongr (hN.trans hNd.symm) (ψ.symm (e v))) = true ↔
      v - u ∈ genW2Tensor p c b OB_diag₀ := fun u v => by
    rw [hψd]; simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self, ψ.apply_symm_apply]
    rw [modelGraphOfGenList_adj_iff]
    simp only [e, m, Equiv.symm_apply_apply, ne_eq, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff]
    constructor
    · rintro ⟨_, h1 | h2⟩; exact h1; simpa [neg_sub] using hWd_neg _ h2
    · intro h1; refine ⟨fun h => ?_, Or.inl h1⟩
      subst h; rw [sub_self] at h1
      obtain ⟨w', hw', s, t, hst, heq⟩ := (hmem_Wd 0).1 h1
      exact tensorVec_rootVecA_ne_zero (by omega) (by omega) hst (hOBd0 w' hw') heq.symm
  let colOf (v : Fin m → ZMod p) (k : Fin b) : Fin (altDim p c) → ZMod p :=
    fun i => vecToMat p (altDim p c) b v i k
  let diagVecs : List (Fin m → ZMod p) :=
    (nbrList Γ_diag base_d).map fun z => e.symm (φ_raw (finCongr (hNd.trans hN.symm) z))
  have hdiag_mem : ∀ v ∈ diagVecs, ∃ u ∈ OB_diag₀, ∃ s t : Fin c, s ≠ t ∧
      ∀ k : Fin b, colOf v k = Weq.symm u k • rootVecA p c ((σ k)⁻¹ s) ((σ k)⁻¹ t) := by
    intro v hv
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hv
    simp only [nbrList, List.mem_filter, List.mem_finRange, true_and] at hz
    let zΓ := finCongr (hNd.trans hN.symm) z
    obtain ⟨zv, hzv⟩ : ∃ zv, zΓ = ψ.symm (e (x₀ + zv)) := ⟨e.symm (ψ zΓ) - x₀, by simp [e]⟩
    have hz_eq : z = finCongr (hN.trans hNd.symm) (ψ.symm (e (x₀ + zv))) := by
      rw [← hzv]; ext; rfl
    have hbd_eq : base_d = finCongr (hN.trans hNd.symm) (ψ.symm (e x₀)) := by
      rw [← hbase_eq]; ext; rfl
    rw [hbd_eq, hz_eq, hadj_d, add_sub_cancel_left] at hz
    obtain ⟨u, hu, s, t, hst, rfl⟩ := (hmem_Wd zv).1 hz
    refine ⟨u, hu, s, t, hst, fun k => ?_⟩
    have hcol_eq := hφraw_root s t hst u
    have : finCongr (hNd.trans hN.symm) z = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c s t) u)) := hzv
    rw [this, hcol_eq]; funext i; simp [colOf, vecToMat_matToVec (by omega : 1 ≤ b)]
  have hpairImg_eq : ∀ (k : Fin b) (i j : Fin c), i ≠ j →
      alignPairImg p c b hb diagVecs k i j =
      some (if π_true k i < π_true k j then π_true k i else π_true k j,
            if π_true k i < π_true k j then π_true k j else π_true k i) := by
    intro k i j hij
    unfold alignPairImg
    let lo := if i < j then i else j; let hi := if i < j then j else i
    let s := σ k0 i; let t := σ k0 j
    have hst : s ≠ t := (σ k0).injective.ne hij
    -- Witness in `diagVecs` from `w_sum = Weq (fun _ => 1) ∈ OB_diag₀`!
    let z_sum : Fin Γ_diag.N := finCongr (hN.trans hNd.symm) (ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c s t) (∑ r, w r))))
    have hz_sum_nbr : z_sum ∈ nbrList Γ_diag base_d := by
      simp only [nbrList, List.mem_filter, List.mem_finRange, true_and]
      have hbd : base_d = finCongr (hN.trans hNd.symm) (ψ.symm (e x₀)) := by rw [← hbase_eq]; ext; rfl
      rw [hbd, hadj_d, add_sub_cancel_left]
      exact (hmem_Wd _).2 ⟨_, hw_sum_in, s, t, hst, rfl⟩
    let v_sum : Fin m → ZMod p := e.symm (φ_raw (finCongr (hNd.trans hN.symm) z_sum))
    have hv_sum_mem : v_sum ∈ diagVecs := List.mem_map.2 ⟨z_sum, hz_sum_nbr, rfl⟩
    have hv_sum_col : ∀ r : Fin b, colOf v_sum r = rootVecA p c (π_true r i) (π_true r j) := fun r => by
      have hcast : finCongr (hNd.trans hN.symm) z_sum = ψ.symm (e (x₀ + tensorVec p (altDim p c) b (rootVecA p c s t) (Weq (fun _ => 1)))) := by
        rw [hW_one]; ext; rfl
      dsimp only [v_sum]; rw [hcast, hφraw_root s t hst (Weq (fun _ => 1)), Weq.symm_apply_apply]
      funext a; simp [colOf, vecToMat_matToVec (by omega : 1 ≤ b), π_true, s, t]
    have hv_sum_pred : ((matchRootSpan p c (colOf v_sum k0) == some (lo, hi)) && decide (colOf v_sum k ≠ 0)) = true := by
      rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨?_, ?_⟩
      · have h0 : colOf v_sum k0 = (1 : ZMod p) • rootVecA p c i j := by
          rw [hv_sum_col k0, one_smul]; simp [π_true]
        rw [h0, hmatch_spec i j hij 1 one_ne_zero]
      · rw [hv_sum_col k]; intro h0
        exact tensorVec_rootVecA_ne_zero (by omega) (by omega) ((π_true k).injective.ne hij)
          (by intro h; exact one_ne_zero (congrFun h k0) : (fun _ : Fin b => (1 : ZMod p)) ≠ 0)
          (by funext idx; simp [tensorVec, matToVec, h0])
    cases hf : diagVecs.find? fun v =>
        (matchRootSpan p c (colOf v k0) == some (lo, hi)) && decide (colOf v k ≠ 0) with
    | none =>
      have hnone := List.find?_eq_none.1 hf v_sum hv_sum_mem
      rw [hv_sum_pred] at hnone; exact absurd rfl hnone
    | some v =>
      have hf' := hf; dsimp only [colOf, k0, lo, hi] at hf'
      dsimp only; rw [hf']; dsimp only
      obtain ⟨u, _, s', t', hst', hvc⟩ := hdiag_mem v (List.mem_of_find?_eq_some hf)
      have hfp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfp
      have hc0_nz : Weq.symm u k0 ≠ 0 := fun h0 => by
        have hcol0 := hvc k0; rw [h0, zero_smul] at hcol0
        rw [hcol0] at hfp
        have hnone : matchRootSpan p c 0 = none := by
          unfold matchRootSpan; rw [List.find?_eq_none]; intro pr hpr
          simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hpr
          obtain ⟨a', b'', hab', rfl⟩ := hpr
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, not_exists, not_and]
          intro r hr0 heq
          have hrnz : (r.1 : ZMod p) ≠ 0 := fun h => hr0 (Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff r.1 p).1 h) r.isLt)
          exact tensorVec_rootVecA_ne_zero (p := p) (c := c) (b := 1) (i := a') (j := b'')
            (by omega) le_rfl (ne_of_lt hab')
            (fun h => hrnz (congrFun h 0) : (fun _ : Fin 1 => (r.1 : ZMod p)) ≠ 0)
            (by
              funext idx
              have h2 := congrFun heq ⟨idx.1, by simpa using idx.isLt⟩
              simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h2
              simp only [tensorVec, matToVec, Nat.div_one, Pi.zero_apply]
              rw [mul_comm, ← h2])
        rw [hnone] at hfp; cases hfp.1
      have hck_nz : Weq.symm u k ≠ 0 := fun h0 => hfp.2 (by rw [hvc k, h0, zero_smul])
      have hm0 := hmatch_spec ((σ k0)⁻¹ s') ((σ k0)⁻¹ t') ((σ k0)⁻¹.injective.ne hst') (Weq.symm u k0) hc0_nz
      rw [← hvc k0, hfp.1] at hm0
      have hpair_eq0 := Option.some.inj hm0
      have hst_set : ({(σ k0)⁻¹ s', (σ k0)⁻¹ t'} : Finset (Fin c)) = {i, j} := by
        have h1 : ({if (σ k0)⁻¹ s' < (σ k0)⁻¹ t' then (σ k0)⁻¹ s' else (σ k0)⁻¹ t',
                    if (σ k0)⁻¹ s' < (σ k0)⁻¹ t' then (σ k0)⁻¹ t' else (σ k0)⁻¹ s'} : Finset (Fin c)) =
                  {(σ k0)⁻¹ s', (σ k0)⁻¹ t'} := by split_ifs <;> simp [Finset.pair_comm]
        have h2 : ({lo, hi} : Finset (Fin c)) = {i, j} := by dsimp only [lo, hi]; split_ifs <;> simp [Finset.pair_comm]
        rw [← h1, ← h2, (Prod.mk.inj hpair_eq0).1, (Prod.mk.inj hpair_eq0).2]
      have hst_cases : ((σ k0)⁻¹ s' = i ∧ (σ k0)⁻¹ t' = j) ∨ ((σ k0)⁻¹ s' = j ∧ (σ k0)⁻¹ t' = i) := by
        have h1 : (σ k0)⁻¹ s' ∈ ({i, j} : Finset (Fin c)) := by rw [← hst_set]; simp
        have h2 : (σ k0)⁻¹ t' ∈ ({i, j} : Finset (Fin c)) := by rw [← hst_set]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd ((σ k0)⁻¹.injective (h1.trans h2.symm)) hst'
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact absurd ((σ k0)⁻¹.injective (h1.trans h2.symm)) hst'
      change matchRootSpan p c (colOf v k) = _
      rw [hvc k, hmatch_spec _ _ ((σ k)⁻¹.injective.ne hst') (Weq.symm u k) hck_nz]
      rcases hst_cases with ⟨hs', ht'⟩ | ⟨hs', ht'⟩
      · have hs'' : (σ k)⁻¹ s' = π_true k i := by dsimp only [π_true]; rw [← hs', Equiv.Perm.mul_apply]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        have ht'' : (σ k)⁻¹ t' = π_true k j := by dsimp only [π_true]; rw [← ht', Equiv.Perm.mul_apply]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        rw [hs'', ht'']
      · have hs'' : (σ k)⁻¹ s' = π_true k j := by dsimp only [π_true]; rw [← hs', Equiv.Perm.mul_apply]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        have ht'' : (σ k)⁻¹ t' = π_true k i := by dsimp only [π_true]; rw [← ht', Equiv.Perm.mul_apply]; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
        rw [hs'', ht'']
        by_cases hlt : π_true k i < π_true k j
        · simp [hlt, not_lt.2 (le_of_lt hlt)]
        · have hgt : π_true k j < π_true k i := lt_of_le_of_ne (not_lt.1 hlt) ((π_true k).injective.ne hij).symm
          simp [hlt, hgt]
  -- Hence `finTraverse recColPerm = some π_true`!
  have hrecCol_eq : ∀ k : Fin b, alignRecColPerm p c b hc hb diagVecs k = some (π_true k) := by
    intro k; unfold alignRecColPerm
    have himg : ∀ i : Fin c, alignImgOpt p c b hc hb diagVecs k i = some (π_true k i) := by
      intro i; unfold alignImgOpt
      let j₁ : Fin c := if i.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
      let j₂ : Fin c := if i.1 = 0 then ⟨2, by omega⟩ else if i.1 = 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
      have hij₁ : i ≠ j₁ := by intro h; dsimp only [j₁] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
      have hij₂ : i ≠ j₂ := by intro h; dsimp only [j₂] at h; split_ifs at h <;> (have := congrArg Fin.val h; simp at this; omega)
      have hj₁₂ : j₁ ≠ j₂ := by by_cases h0 : i.1 = 0 <;> by_cases h1 : i.1 = 1 <;> simp [j₁, j₂, h0, h1, Fin.ext_iff]
      dsimp only; rw [hpairImg_eq k i j₁ hij₁, hpairImg_eq k i j₂ hij₂]
      congr 1
      have hne1 : π_true k i ≠ π_true k j₁ := (π_true k).injective.ne hij₁
      have hne2 : π_true k i ≠ π_true k j₂ := (π_true k).injective.ne hij₂
      have hne12 : π_true k j₁ ≠ π_true k j₂ := (π_true k).injective.ne hj₁₂
      by_cases h1 : π_true k i < π_true k j₁ <;> by_cases h2 : π_true k i < π_true k j₂ <;>
        simp [h1, h2, hne1, hne2, hne12, hne1.symm, hne2.symm, hne12.symm]
    rw [finTraverse_eq_some himg]; dsimp only
    have hfinv : ∀ x : Fin c, invTableFin (by omega : 0 < c) (π_true k) x = (π_true k).symm x := fun x => by
      unfold invTableFin
      cases hf : (List.finRange c).find? fun idx => decide (π_true k idx = x) with
      | none => exact absurd (List.find?_eq_none.1 hf ((π_true k).symm x) (List.mem_finRange _)) (by simp)
      | some j => simp only [Option.getD_some]; exact (π_true k).injective (by simpa using List.find?_some hf)
    have hok1 : ((List.finRange c).all fun x => decide (invTableFin (by omega : 0 < c) (π_true k) (π_true k x) = x)) = true := by
      simp [hfinv]
    have hok2 : ((List.finRange c).all fun x => decide (π_true k (invTableFin (by omega : 0 < c) (π_true k) x) = x)) = true := by
      simp [hfinv]
    rw [hok1, hok2]; simp only [Bool.and_self, ↓reduceIte]; congr 1
    exact Equiv.ext fun x => permOfTables_apply (fun y => by simp [hfinv]) (fun y => by simp [hfinv]) x
  -- Now verify all 5 boolean certificates for `(φ, φ_inv)` built from `π_true`!
  let φ : Fin Γ.N → Fin (p ^ m) := fun u => e (colAlignVec p c b (fun k => (π_true k)⁻¹) (e.symm (φ_raw u)))
  let φ_inv : Fin (p ^ m) → Fin Γ.N := fun x => φ_raw_inv (e (colAlignVec p c b π_true (e.symm x)))
  have hcol_inv : ∀ (π₁ π₂ : Fin b → Perm (Fin c)) (v : Fin m → ZMod p),
      colAlignVec p c b π₁ (colAlignVec p c b π₂ v) = colAlignVec p c b (fun k => π₁ k * π₂ k) v := fun π₁ π₂ v => by
    unfold colAlignVec; congr 1; funext i k
    have h1 : (fun r => vecToMat p (altDim p c) b (matToVec p (altDim p c) b fun a s =>
        permActA p c (π₂ s) (fun q => vecToMat p (altDim p c) b v q s) a) r k) =
        permActA p c (π₂ k) (fun q => vecToMat p (altDim p c) b v q k) := by
      funext r; rw [vecToMat_matToVec (by omega : 1 ≤ b)]
    rw [h1, permActA_mul (by omega)]
  have hcol_one : ∀ v : Fin m → ZMod p, colAlignVec p c b (fun _ => 1) v = v := fun v => by
    unfold colAlignVec
    have h1 : (fun i k => permActA p c 1 (fun r => vecToMat p (altDim p c) b v r k) i) = vecToMat p (altDim p c) b v := by
      funext i k; rw [permActA_one (by omega)]
    rw [h1, matToVec_vecToMat (by omega : 1 ≤ b)]
  have hbij1 : ∀ u, φ_inv (φ u) = u := fun u => by
    dsimp only [φ, φ_inv]; rw [e.symm_apply_apply, hcol_inv]
    simp only [mul_inv_cancel, hcol_one, e.apply_symm_apply, hbij1_r]
  have hbij2 : ∀ x, φ (φ_inv x) = x := fun x => by
    dsimp only [φ, φ_inv]; rw [hbij2_r, e.symm_apply_apply, hcol_inv]
    simp only [inv_mul_cancel, hcol_one, e.apply_symm_apply]
  -- Closed-form formula: `φ_inv (e v) = ψ.symm (e (x₀ + tensorActVec (σ k0) Wmat v))`!
  let Wmat : Fin b → Fin b → ZMod p := fun j k => w k j
  have hWmat_apply : ∀ u : Fin b → ZMod p, Weq u = fun j => ∑ k : Fin b, Wmat j k * u k := fun u => by
    funext j; change (∑ k : Fin b, u k • w k) j = _; simp [Finset.sum_apply, Wmat, mul_comm]
  have hφinv_exact : ∀ v : Fin m → ZMod p,
      φ_inv (e v) = ψ.symm (e (x₀ + tensorActVec p c b (σ k0) Wmat v)) := fun v => by
    dsimp only [φ_inv]; rw [e.symm_apply_apply, hφraw_vec]; congr 3
    have hcol : ∀ k : Fin b, permActA p c (σ k) (fun i => vecToMat p (altDim p c) b (colAlignVec p c b π_true v) i k) =
        permActA p c (σ k0) (fun i => vecToMat p (altDim p c) b v i k) := fun k => by
      have h1 : (fun i => vecToMat p (altDim p c) b (colAlignVec p c b π_true v) i k) =
          permActA p c (π_true k) (fun i => vecToMat p (altDim p c) b v i k) := by
        funext i; unfold colAlignVec; rw [vecToMat_matToVec (by omega : 1 ≤ b)]
      rw [h1, ← permActA_mul (by omega)]; simp [π_true]
    funext t
    simp only [Finset.sum_apply, tensorVec, tensorActVec, matToVec]
    refine Finset.sum_congr rfl fun k _ => by rw [hcol k]
  have hφ_base : φ base = e 0 := by
    have h0 : φ_inv (e 0) = base := by
      rw [hφinv_exact 0]
      have ht0 : tensorActVec p c b (σ k0) Wmat 0 = 0 := by
        have h := tensorActVec_add (p := p) (c := c) (b := b) (by omega) (σ k0) Wmat 0 0
        rw [add_zero] at h
        exact add_left_cancel (show tensorActVec p c b (σ k0) Wmat 0 + tensorActVec p c b (σ k0) Wmat 0 =
          tensorActVec p c b (σ k0) Wmat 0 + 0 by rw [add_zero]; exact h.symm)
      rw [ht0, add_zero, hbase_eq]
    rw [← h0, hbij2]
  have hOB_iff : ∀ u : Fin b → ZMod p,
      (u ∈ (nzBVecs p b hp).filter fun u' =>
        gAdj Γ (φ_inv (e 0)) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) u')))) ↔
      (Weq u ∈ OB₀ ∨ -Weq u ∈ OB₀) := by
    intro u
    rw [List.mem_filter, (nzBVecs_spec (p := p) (b := b) hp).2]
    rw [hφinv_exact 0, hφinv_exact _]
    have ht0 : tensorActVec p c b (σ k0) Wmat 0 = 0 := by
      have h := tensorActVec_add (p := p) (c := c) (b := b) (by omega) (σ k0) Wmat 0 0
      rw [add_zero] at h
      exact add_left_cancel (show tensorActVec p c b (σ k0) Wmat 0 + tensorActVec p c b (σ k0) Wmat 0 =
        tensorActVec p c b (σ k0) Wmat 0 + 0 by rw [add_zero]; exact h.symm)
    rw [ht0, add_zero, tensorActVec_tensorVec (by omega) (by omega), permActA_rootVecA (by omega), ← hWmat_apply]
    have h01 : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    rw [hψ, ψ.apply_symm_apply, ψ.apply_symm_apply, modelGraphOfGenList_adj_iff]
    simp only [e, m, Equiv.symm_apply_apply, add_sub_cancel_left, sub_add_cancel_left, ne_eq,
      (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff, left_eq_add]
    have hmem_W : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c b OB₀ ↔
        ∃ w' ∈ OB₀, ∃ s t : Fin c, s ≠ t ∧ z = tensorVec p (altDim p c) b (rootVecA p c s t) w' := fun z => by
      simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨fun ⟨w', hw', s, t, h⟩ => by split_ifs at h with hst; exact ⟨w', hw', s, t, hst, (Option.some.inj h).symm⟩,
             fun ⟨w', hw', s, t, hst, h⟩ => ⟨w', hw', s, t, by simp [hst, h]⟩⟩
    constructor
    · rintro ⟨hu0, _, h1 | h2⟩
      · obtain ⟨w', hw', s, t, hst, heq⟩ := (hmem_W _).1 h1
        have hWnz : Weq u ≠ 0 := fun h => hu0 (Weq.injective (by simpa using h))
        rcases (tensorVec_rootVecA_eq_iff (by omega) (by omega) ((σ k0).injective.ne h01) hst hWnz (hOB0 w' hw')).1 heq with
          ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Or.inl (h ▸ hw')
        · exact Or.inr (by rw [h]; simpa using hw')
      · obtain ⟨w', hw', s, t, hst, heq⟩ := (hmem_W _).1 h2
        have hWnz : Weq u ≠ 0 := fun h => hu0 (Weq.injective (by simpa using h))
        have heq' : tensorVec p (altDim p c) b (rootVecA p c (σ k0 ⟨0, by omega⟩) (σ k0 ⟨1, by omega⟩)) (-Weq u) =
            tensorVec p (altDim p c) b (rootVecA p c s t) w' := by
          rw [tensorVec_neg_right]; exact heq
        rcases (tensorVec_rootVecA_eq_iff (by omega) (by omega) ((σ k0).injective.ne h01) hst (neg_ne_zero.2 hWnz) (hOB0 w' hw')).1 heq' with
          ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact Or.inr (h ▸ hw')
        · exact Or.inl ((neg_inj.1 h) ▸ hw')
    · intro hW
      have hWnz : Weq u ≠ 0 := by rcases hW with h | h; exact hOB0 _ h; exact neg_ne_zero.1 (hOB0 _ h)
      have hu0 : u ≠ 0 := fun h => hWnz (by rw [h, map_zero])
      refine ⟨hu0, fun h => tensorVec_rootVecA_ne_zero (by omega) (by omega) ((σ k0).injective.ne h01) hWnz h, ?_⟩
      rcases hW with h | h
      · exact Or.inl ((hmem_W _).2 ⟨Weq u, h, σ k0 ⟨0, by omega⟩, σ k0 ⟨1, by omega⟩, (σ k0).injective.ne h01, rfl⟩)
      · exact Or.inr ((hmem_W _).2 ⟨-Weq u, h, σ k0 ⟨0, by omega⟩, σ k0 ⟨1, by omega⟩, (σ k0).injective.ne h01,
          by rw [tensorVec_neg_right]⟩)
  have hOBd_iff : ∀ u : Fin b → ZMod p,
      (u ∈ (nzBVecs p b hp).filter fun u' =>
        gAdj Γ_diag (finCongr (hN.trans hNd.symm) (φ_inv (e 0)))
          (finCongr (hN.trans hNd.symm) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) u'))))) ↔
      (Weq u ∈ OB_diag₀ ∨ -Weq u ∈ OB_diag₀) := by
    intro u
    rw [List.mem_filter, (nzBVecs_spec (p := p) (b := b) hp).2, hφinv_exact 0, hφinv_exact _]
    have ht0 : tensorActVec p c b (σ k0) Wmat 0 = 0 := by
      have h := tensorActVec_add (p := p) (c := c) (b := b) (by omega) (σ k0) Wmat 0 0
      rw [add_zero] at h
      exact add_left_cancel (show tensorActVec p c b (σ k0) Wmat 0 + tensorActVec p c b (σ k0) Wmat 0 =
        tensorActVec p c b (σ k0) Wmat 0 + 0 by rw [add_zero]; exact h.symm)
    rw [ht0, add_zero, tensorActVec_tensorVec (by omega) (by omega), permActA_rootVecA (by omega), ← hWmat_apply,
      hadj_d, add_sub_cancel_left]
    have h01 : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    constructor
    · rintro ⟨hu0, hm⟩
      obtain ⟨w', hw', s, t, hst, heq⟩ := (hmem_Wd _).1 hm
      have hWnz : Weq u ≠ 0 := fun h => hu0 (Weq.injective (by simpa using h))
      rcases (tensorVec_rootVecA_eq_iff (by omega) (by omega) ((σ k0).injective.ne h01) hst hWnz (hOBd0 w' hw')).1 heq with
        ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Or.inl (h ▸ hw')
      · exact Or.inr (by rw [h]; simpa using hw')
    · intro hW
      have hWnz : Weq u ≠ 0 := by rcases hW with h | h; exact hOBd0 _ h; exact neg_ne_zero.1 (hOBd0 _ h)
      refine ⟨fun h => hWnz (by rw [h, map_zero]), ?_⟩
      rcases hW with h | h
      · exact (hmem_Wd _).2 ⟨Weq u, h, σ k0 ⟨0, by omega⟩, σ k0 ⟨1, by omega⟩, (σ k0).injective.ne h01, rfl⟩
      · exact (hmem_Wd _).2 ⟨-Weq u, h, σ k0 ⟨1, by omega⟩, σ k0 ⟨0, by omega⟩, ((σ k0).injective.ne h01).symm,
          by rw [tensorVec_rootVecA_neg_neg]⟩
  -- Helper: isomorphism verification between `Γ_model(OB_src)` (via `ψ ∘ φ_inv`) and `Γ_model(OB_dst)`!
  have hiso_gen : ∀ (OB_src OB_dst : List (Fin b → ZMod p)),
      (∀ w' ∈ OB_src, w' ≠ 0) → (∀ u, u ∈ OB_dst ↔ Weq u ∈ OB_src ∨ -Weq u ∈ OB_src) →
      ∀ (x y : Fin (p ^ m)),
        gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_src)) (ψ (φ_inv x)) (ψ (φ_inv y)) =
        gAdj (modelGraphOfGenList p c b hp (genW2Tensor p c b OB_dst)) x y := by
    intro OB_src OB_dst hsrc0 hiff x y
    obtain ⟨vx, rfl⟩ := e.surjective x; obtain ⟨vy, rfl⟩ := e.surjective y
    rw [hφinv_exact vx, hφinv_exact vy, ψ.apply_symm_apply, ψ.apply_symm_apply]
    apply Bool.eq_iff_iff.2
    rw [modelGraphOfGenList_adj_iff, modelGraphOfGenList_adj_iff]
    simp only [e, m, Equiv.symm_apply_apply, ne_eq, (zvecEquivFin p (altDim p c * b) hp).injective.eq_iff,
      add_right_inj, add_sub_add_left_eq_sub]
    have hta_sub : ∀ a d, tensorActVec p c b (σ k0) Wmat a - tensorActVec p c b (σ k0) Wmat d =
        tensorActVec p c b (σ k0) Wmat (a - d) := fun a d => by
      have := tensorActVec_add (p := p) (c := c) (b := b) (by omega) (σ k0) Wmat (a - d) d
      rw [sub_add_cancel] at this; exact (eq_sub_of_add_eq this.symm).symm
    have hta_inj : Function.Injective (tensorActVec p c b (σ k0) Wmat) := fun a d had => by
      have hsub := hφinv_exact a; have hsub2 := hφinv_exact d; rw [had] at hsub
      have h1 := hsub.trans hsub2.symm
      exact e.injective (by rw [← hbij2 (e a), ← hbij2 (e d), h1])
    have hmem_src : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c b OB_src ↔
        ∃ w' ∈ OB_src, ∃ s t : Fin c, s ≠ t ∧ z = tensorVec p (altDim p c) b (rootVecA p c s t) w' := fun z => by
      simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨fun ⟨w', hw', s, t, h⟩ => by split_ifs at h with hst; exact ⟨w', hw', s, t, hst, (Option.some.inj h).symm⟩,
             fun ⟨w', hw', s, t, hst, h⟩ => ⟨w', hw', s, t, by simp [hst, h]⟩⟩
    have hmem_dst : ∀ z : Fin m → ZMod p, z ∈ genW2Tensor p c b OB_dst ↔
        ∃ u ∈ OB_dst, ∃ s t : Fin c, s ≠ t ∧ z = tensorVec p (altDim p c) b (rootVecA p c s t) u := fun z => by
      simp only [genW2Tensor, List.mem_flatMap, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨fun ⟨u, hu, s, t, h⟩ => by split_ifs at h with hst; exact ⟨u, hu, s, t, hst, (Option.some.inj h).symm⟩,
             fun ⟨u, hu, s, t, hst, h⟩ => ⟨u, hu, s, t, by simp [hst, h]⟩⟩
    have hmem_iff : ∀ z : Fin m → ZMod p,
        tensorActVec p c b (σ k0) Wmat z ∈ genW2Tensor p c b OB_src ↔ z ∈ genW2Tensor p c b OB_dst := fun z => by
      constructor
      · intro hm; obtain ⟨w', hw', s, t, hst, heq⟩ := (hmem_src _).1 hm
        have hpre : tensorActVec p c b (σ k0) Wmat (tensorVec p (altDim p c) b (rootVecA p c ((σ k0)⁻¹ s) ((σ k0)⁻¹ t)) (Weq.symm w')) =
            tensorVec p (altDim p c) b (rootVecA p c s t) w' := by
          rw [tensorActVec_tensorVec (by omega) (by omega), permActA_rootVecA (by omega),
            Equiv.Perm.inv_def, Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← hWmat_apply, Weq.apply_symm_apply]
        have hz_eq := hta_inj (heq.trans hpre.symm)
        refine (hmem_dst _).2 ⟨Weq.symm w', (hiff _).2 (Or.inl (by simpa using hw')), _, _, (σ k0)⁻¹.injective.ne hst, hz_eq⟩
      · intro hm; obtain ⟨u, hu, s, t, hst, rfl⟩ := (hmem_dst _).1 hm
        rw [tensorActVec_tensorVec (by omega) (by omega), permActA_rootVecA (by omega), ← hWmat_apply]
        rcases (hiff u).1 hu with h1 | h1
        · exact (hmem_src _).2 ⟨Weq u, h1, σ k0 s, σ k0 t, (σ k0).injective.ne hst, rfl⟩
        · exact (hmem_src _).2 ⟨-Weq u, h1, σ k0 t, σ k0 s, ((σ k0).injective.ne hst).symm, by rw [tensorVec_rootVecA_neg_neg]⟩
    rw [hta_sub vy vx, hta_sub vx vy, hta_inj.eq_iff, hmem_iff, hmem_iff]
  -- Finish unfolding `alignTensorModel`!
  unfold alignTensorModel
  rw [hraw]; dsimp only
  have htr : finTraverse (alignRecColPerm p c b hc hb diagVecs) = some π_true := finTraverse_eq_some hrecCol_eq
  change (match finTraverse (alignRecColPerm p c b hc hb diagVecs) with
    | none => none
    | some π => alignVerifyAndBuild Γ Γ_diag p c b hp hc hN hNd φ_raw φ_raw_inv π).isSome = true
  rw [htr]; unfold alignVerifyAndBuild; dsimp only
  have hokBase : (φ base == e 0) = true := beq_iff_eq.2 hφ_base
  have hokBasis : ((List.finRange b).all fun k =>
      decide (Pi.single (M := fun _ => ZMod p) k (1 : ZMod p) ∈
        (nzBVecs p b hp).filter fun w =>
          gAdj Γ (φ_inv (e 0)) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w))))) = true := by
    rw [List.all_eq_true]; intro k _; rw [decide_eq_true_eq, hOB_iff, hW_basis k]; exact hw_OB k
  have hokDiag : decide ((fun _ : Fin b => (1 : ZMod p)) ∈
      (nzBVecs p b hp).filter fun w =>
        gAdj Γ_diag (finCongr (hN.trans hNd.symm) (φ_inv (e 0)))
          (finCongr (hN.trans hNd.symm) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w))))) = true := by
    rw [decide_eq_true_eq, hOBd_iff, hW_one]; exact Or.inl hw_sum_in
  have hokIso1 : checkGraphIso Γ (modelGraphOfGenList p c b hp (genW2Tensor p c b
      ((nzBVecs p b hp).filter fun w =>
        gAdj Γ (φ_inv (e 0)) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w)))))) φ φ_inv = true := by
    unfold checkGraphIso; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨hbij1, hbij2⟩, fun u v => ?_⟩
    have := hiso_gen OB₀ _ hOB0 hOB_iff (φ u) (φ v)
    rw [hbij1 u, hbij1 v, ← hψ u v] at this; exact this
  have hokIso2 : checkGraphIso Γ_diag (modelGraphOfGenList p c b hp (genW2Tensor p c b
      ((nzBVecs p b hp).filter fun w =>
        gAdj Γ_diag (finCongr (hN.trans hNd.symm) (φ_inv (e 0)))
          (finCongr (hN.trans hNd.symm) (φ_inv (e (tensorVec p (altDim p c) b (rootVecA p c ⟨0, by omega⟩ ⟨1, by omega⟩) w)))))))
      (fun u => φ (finCongr (hNd.trans hN.symm) u)) (fun x => finCongr (hN.trans hNd.symm) (φ_inv x)) = true := by
    unfold checkGraphIso; simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_imp_iff, decide_eq_true_eq, beq_iff_eq]
    refine ⟨⟨fun u => by rw [hbij1]; ext; simp, fun x => by simp only [finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]; exact hbij2 x⟩, fun u v => ?_⟩
    have := hiso_gen OB_diag₀ _ hOBd0 hOBd_iff (φ (finCongr (hNd.trans hN.symm) u)) (φ (finCongr (hNd.trans hN.symm) v))
    rw [hbij1, hbij1, ← hψd u v] at this; exact this
  rw [hokBase, hokBasis, hokDiag, hokIso1, hokIso2]; rfl

end BGe2RecogProofs

end GaloisGroups.E2E.Primitive.PhaseC_HA

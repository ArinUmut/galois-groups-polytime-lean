import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer.SocleGensOrthProofs
import GaloisGroups.E2E.Geometry.PGen1

/-!
# `G4` Outer Coset Definitions and `.sp` / `.su` Coverage (`PhaseD_AS.G4Outer.CosetDefs`)

Computable coset generator builder `g4CosetsM?` (`#assert_computable`) for all three `G4Kind`
variants, shared matrix / Frobenius-semilinear / basis-inversion helpers, and full ambient
coset coverage for `.sp` (`PSp` in `PΓSp`) and `.su` (`PSU` in `PΓU`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer

open Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.PhaseC_HA
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable Matrix & Coset Builders -/

def ffMatMul {q d : ℕ} (ops : FFOps q) (A B : Fin d → Fin d → Fin q) :
    Fin d → Fin d → Fin q :=
  fun i j => (List.finRange d).foldl (fun acc k => ops.add acc (ops.mul (A i k) (B k j))) ops.zero

def ffIdMat {q : ℕ} (ops : FFOps q) (d : ℕ) : Fin d → Fin d → Fin q :=
  fun i j => if i == j then ops.one else ops.zero

def ffDiagMat {q d : ℕ} (ops : FFOps q) (diag : Fin d → Fin q) : Fin d → Fin d → Fin q :=
  fun i j => if i == j then diag i else ops.zero

def ffFrobSemilinActionM? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg)
    (M_mat B_inv : Fin D.d → Fin D.d → Fin D.q) (k : ℕ) : Option (Perm (Fin M)) :=
  ffActionM? D hM fun v =>
    ffMatMulVec D.ops M_mat fun i =>
      ffPowIter (fun x => D.ops.pow x D.p) k (ffMatMulVec D.ops B_inv v i)

def ffFindBinaryQuadRep? {q : ℕ} (ops : FFOps q) (q0 q1 rhs : Fin q) :
    Option (Fin q × Fin q) :=
  ((List.finRange q).flatMap fun x => (List.finRange q).map fun y => (x, y)).find? fun xy =>
    ops.add (ops.mul q0 (ops.mul xy.1 xy.1)) (ops.mul q1 (ops.mul xy.2 xy.2)) == rhs

def g4OrthFkMat? {M : ℕ} (D : ProjPolarData M)
    (hyp aniso : List (Fin D.d → Fin D.q)) (k : ℕ) : Option (Fin D.d → Fin D.d → Fin D.q) :=
  match aniso with
  | [] => some (ffIdMat D.ops D.d)
  | [v₀] =>
    if D.p == 2 then none
    else
      let q₀ := evalQuadMat D.ops D.d D.formMat v₀
      let u₀ := D.ops.pow q₀ ((D.p ^ k - 1) / 2)
      some (ffDiagMat D.ops fun i => if i.1 == hyp.length then u₀ else D.ops.one)
  | [v₀, v₁] =>
    if D.p == 2 then
      let α := evalQuadMat D.ops D.d D.formMat v₁
      let αpk := ffPowIter (fun x => D.ops.pow x D.p) k α
      match ffArtinSchreier? D.q D.ops (D.ops.add αpk α) with
      | none => none
      | some γ =>
        some fun i j =>
          if i == j then D.ops.one
          else if (i.1 == hyp.length) && (j.1 == hyp.length + 1) then γ
          else D.ops.zero
    else
      let q₀ := evalQuadMat D.ops D.d D.formMat v₀
      let q₁ := evalQuadMat D.ops D.d D.formMat v₁
      let u₀ := D.ops.pow q₀ ((D.p ^ k - 1) / 2)
      let u₁ := D.ops.pow q₁ ((D.p ^ k - 1) / 2)
      some (ffDiagMat D.ops fun i =>
        if i.1 == hyp.length then u₀
        else if i.1 == hyp.length + 1 then u₁
        else D.ops.one)
  | _ => none

def g4CosetsSp? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg) :
    Option (List (Perm (Fin M))) :=
  match buildSympBasis? D.ops D.d D.formMat with
  | none => none
  | some E =>
    let B := ffColsMat D.ops E
    match ffInvertMat? D.ops D.d B with
    | none => none
    | some Binv =>
      let deltas := if D.p == 2 then [D.ops.one] else [D.ops.one, ffFindPrim D.q D.ops]
      let items := deltas.flatMap fun δ =>
        let Mδ := ffDiagMat D.ops fun i : Fin D.d => if i.1 % 2 == 0 then δ else D.ops.one
        (List.range D.e).map fun k => (ffMatMul D.ops B Mδ, k)
      items.mapM fun (A, k) => ffFrobSemilinActionM? D hM A Binv k

def g4CosetsSU? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg) :
    Option (List (Perm (Fin M))) :=
  match buildUnitaryBasis? D.ops D.frob D.d D.formMat with
  | none => none
  | some E =>
    let B := ffColsMat D.ops E
    match ffInvertMat? D.ops D.d B with
    | none => none
    | some Binv =>
      let lam0 := ffNormOneGen D.q D.q0 D.ops
      let items := (List.range (D.q0 + 1)).flatMap fun r =>
        let Mr := ffDiagMat D.ops fun i => if i.1 == 0 then D.ops.pow lam0 r else D.ops.one
        (List.range D.e).map fun k => (ffMatMul D.ops B Mr, k)
      items.mapM fun (A, k) => ffFrobSemilinActionM? D hM A Binv k

def g4CosetsOrth? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg) :
    Option (List (Perm (Fin M))) :=
  match buildOrthWitt? D.ops D.p D.d D.formMat with
  | none => none
  | some (hyp, aniso) =>
    let B := ffColsMat D.ops (hyp ++ aniso)
    match ffInvertMat? D.ops D.d B with
    | none => none
    | some Binv =>
      match (List.range D.e).mapM (fun k => g4OrthFkMat? D hyp aniso k) with
      | none => none
      | some fMats =>
        let idM := ffIdMat D.ops D.d
        if D.p == 2 then
          let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
            if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.one else D.ops.zero)
            else (if i == j then D.ops.one else D.ops.zero)
          let items := [idM, mR1].flatMap fun Mlin =>
            (List.finRange D.e).map fun k =>
              let Ak := fMats.getD k.1 idM
              (ffMatMul D.ops B (ffMatMul D.ops Mlin Ak), k.1)
          items.mapM fun (A, k) => ffFrobSemilinActionM? D hM A Binv k
        else
          let prim := ffFindNonSquare D.q D.ops
          let mR12 : Fin D.d → Fin D.d → Fin D.q := ffDiagMat D.ops fun i =>
            if i.1 == 0 then prim else if i.1 == 1 then D.ops.inv prim else D.ops.one
          if D.d % 2 == 1 then
            let items := [idM, mR12].flatMap fun Mlin =>
              (List.finRange D.e).map fun k =>
                let Ak := fMats.getD k.1 idM
                (ffMatMul D.ops B (ffMatMul D.ops Mlin Ak), k.1)
            items.mapM fun (A, k) => ffFrobSemilinActionM? D hM A Binv k
          else
            let mR1 : Fin D.d → Fin D.d → Fin D.q := fun i j =>
              if i.1 < 2 && j.1 < 2 then (if i != j then D.ops.neg D.ops.one else D.ops.zero)
              else (if i == j then D.ops.one else D.ops.zero)
            let mS? : Option (Fin D.d → Fin D.d → Fin D.q) :=
              match aniso with
              | [] => some (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then prim else D.ops.one)
              | [v₀, v₁] =>
                let q0 := evalQuadMat D.ops D.d D.formMat v₀
                let q1 := evalQuadMat D.ops D.d D.formMat v₁
                match ffFindBinaryQuadRep? D.ops q0 q1 (D.ops.mul prim q0) with
                | none => none
                | some (x, y) =>
                  let c10 := D.ops.neg (D.ops.mul (D.ops.mul q1 y) (D.ops.inv q0))
                  some fun i j =>
                    if j.1 < hyp.length then
                      if i == j then (if j.1 % 2 == 0 then prim else D.ops.one) else D.ops.zero
                    else if j.1 == hyp.length then
                      if i.1 == hyp.length then x else if i.1 == hyp.length + 1 then y else D.ops.zero
                    else if j.1 == hyp.length + 1 then
                      if i.1 == hyp.length then c10 else if i.1 == hyp.length + 1 then x else D.ops.zero
                    else if i == j then D.ops.one else D.ops.zero
              | _ => none
            match mS? with
            | none => none
            | some mS =>
              let linMats := [idM, mS].flatMap fun ms =>
                [idM, mR1].flatMap fun mr1 =>
                  [idM, mR12].map fun mr12 => ffMatMul D.ops mr12 (ffMatMul D.ops mr1 ms)
              let items := linMats.flatMap fun Mlin =>
                (List.finRange D.e).map fun k =>
                  let Ak := fMats.getD k.1 idM
                  (ffMatMul D.ops B (ffMatMul D.ops Mlin Ak), k.1)
              items.mapM fun (A, k) => ffFrobSemilinActionM? D hM A Binv k

def g4CosetsM? {M : ℕ} (D : ProjPolarData M) (hM : M ≤ D.N_pg) : Option (List (Perm (Fin M))) :=
  match D.kind with
  | .sp => g4CosetsSp? D hM
  | .su => g4CosetsSU? D hM
  | .orth => g4CosetsOrth? D hM

#assert_computable ffMatMul ffIdMat ffDiagMat ffFrobSemilinActionM? ffFindBinaryQuadRep?
  g4OrthFkMat? g4CosetsSp? g4CosetsSU? g4CosetsOrth? g4CosetsM?

/-! ## 2. Matrix, Frobenius & Basis-Inversion Helpers -/

noncomputable section

lemma ffMatMul_eq {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (A B : Fin d → Fin d → Fin q) (i j : Fin d) :
    eF ⟨ffMatMul ops A B i j⟩ = ∑ k : Fin d, eF ⟨A i k⟩ * eF ⟨B k j⟩ := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  have hfold : ∀ (l : List (Fin d)) (init : Fin q),
      eF ⟨l.foldl (fun acc k => ops.add acc (ops.mul (A i k) (B k j))) init⟩ =
      eF ⟨init⟩ + (l.map fun k => eF ⟨A i k⟩ * eF ⟨B k j⟩).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons k t ih =>
      intro init; rw [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      change eF (⟨init⟩ + ⟨A i k⟩ * ⟨B k j⟩) + _ = _
      rw [map_add, map_mul, add_assoc]
  rw [ffMatMul, hfold (List.finRange d) ops.zero]
  change eF (0 : FFCarrier q ops) + _ = _
  rw [map_zero, zero_add, Fin.sum_univ_def]

def linEquivOfFFMat {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (A B : Fin d → Fin d → Fin q)
    (hAB : ∀ i j : Fin d, ∑ k : Fin d, eF ⟨A i k⟩ * eF ⟨B k j⟩ = if i = j then 1 else 0)
    (hBA : ∀ i j : Fin d, ∑ k : Fin d, eF ⟨B i k⟩ * eF ⟨A k j⟩ = if i = j then 1 else 0) :
    (Fin d → GaloisField p fDeg) ≃ₗ[GaloisField p fDeg] (Fin d → GaloisField p fDeg) where
  toFun v i := ∑ j : Fin d, eF ⟨A i j⟩ * v j
  invFun w i := ∑ j : Fin d, eF ⟨B i j⟩ * w j
  left_inv v := by
    ext i
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    calc ∑ j : Fin d, ∑ k : Fin d, (eF ⟨B i k⟩ * eF ⟨A k j⟩) * v j
        = ∑ j : Fin d, (∑ k : Fin d, eF ⟨B i k⟩ * eF ⟨A k j⟩) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
      _ = ∑ j : Fin d, (if i = j then (1 : GaloisField p fDeg) else 0) * v j := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [hBA i j]
      _ = v i := by simp
  right_inv w := by
    ext i
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    calc ∑ j : Fin d, ∑ k : Fin d, (eF ⟨A i k⟩ * eF ⟨B k j⟩) * w j
        = ∑ j : Fin d, (∑ k : Fin d, eF ⟨A i k⟩ * eF ⟨B k j⟩) * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_mul]
      _ = ∑ j : Fin d, (if i = j then (1 : GaloisField p fDeg) else 0) * w j := by
          refine Finset.sum_congr rfl fun j _ => ?_; rw [hAB i j]
      _ = w i := by simp
  map_add' u v := by ext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c v := by ext i; simp [Finset.mul_sum, mul_left_comm]

lemma ffColsMat_invert_complete {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (E : List (Fin d → Fin q)) (_hLen : E.length = d)
    (hLI : LinearIndependent (GaloisField p fDeg)
      (fun i : Fin d => fun k : Fin d => eF ⟨(E.getD i.1 (fun _ => ops.zero)) k⟩)) :
    ∃ Binv : Fin d → Fin d → Fin q, ffInvertMat? ops d (ffColsMat ops E) = some Binv := by
  refine ffInvertMat?_complete hOps eF (ffColsMat ops E) fun x hx => ?_
  have hsum : ∑ k : Fin d, x k • (fun r : Fin d => eF ⟨(E.getD k.1 (fun _ => ops.zero)) r⟩) = 0 := by
    ext r; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    simpa [ffColsMat, mul_comm] using hx r
  ext k
  exact Fintype.linearIndependent_iff.1 hLI x hsum k

lemma ffFrobPow_eq {p fDeg q : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (k : ℕ) (x : Fin q) :
    eF ⟨ffPowIter (fun z => ops.pow z p) k x⟩ = (eF ⟨x⟩) ^ (p ^ k) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  induction k with
  | zero => simp [ffPowIter]
  | succ k ih =>
    rw [ffPowIter, pow_succ, pow_mul, ← ih]
    have hp : (⟨ops.pow (ffPowIter (fun z => ops.pow z p) k x) p⟩ : FFCarrier q ops) =
        (⟨ffPowIter (fun z => ops.pow z p) k x⟩ : FFCarrier q ops) ^ p :=
      FFOps.pow_eq ops hOps p _
    rw [hp, map_pow]

noncomputable def frobPowRingAut (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) :
    K ≃+* K :=
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ k).toRingEquiv

lemma frobPowRingAut_apply (K : Type*) [Field K] [Finite K] (p : ℕ) [Fact p.Prime] [CharP K p] (k : ℕ) (x : K) :
    frobPowRingAut K p k x = x ^ (p ^ k) := by
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  change ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) K ^ k) : K ≃ₐ[ZMod p] K) x = _
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate]
  simp [ZMod.card]

lemma ringAut_eq_frobPow_lt (p e : ℕ) [Fact p.Prime] (he : 1 ≤ e)
    (σ : GaloisField p e ≃+* GaloisField p e) :
    ∃ k < e, ∀ x : GaloisField p e, σ x = x ^ (p ^ k) := by
  obtain ⟨j, hj⟩ := Geometry.ringAut_pow_frob (GaloisField p e) p σ
  refine ⟨j % e, Nat.mod_lt j (by omega), fun x => ?_⟩
  rw [hj x]
  haveI : NeZero e := ⟨by omega⟩
  have hpe : ∀ (m : ℕ) (z : GaloisField p e), z ^ (p ^ (m + e)) = z ^ (p ^ m) := fun m z => by
    let _ : Fintype (GaloisField p e) := Fintype.ofFinite _
    rw [pow_add, pow_mul]
    have hcard : Fintype.card (GaloisField p e) = p ^ e := by
      rw [Fintype.card_eq_nat_card, GaloisField.card p e (by omega)]
    rw [← hcard, FiniteField.pow_card]
  have hdiv : ∀ (q_div : ℕ) (z : GaloisField p e), z ^ (p ^ (j % e + e * q_div)) = z ^ (p ^ (j % e)) := by
    intro q_div; induction q_div with
    | zero => intro z; simp
    | succ q_div ih =>
      intro z; rw [Nat.mul_succ, ← add_assoc, hpe, ih]
  have hjd : j % e + e * (j / e) = j := by
    have := Nat.div_add_mod j e; omega
  rw [← hdiv (j / e) x, hjd]

lemma ffFrobSemilinActionM?_spec {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (A Binv : Fin D.d → Fin D.d → Fin D.q) (k : ℕ)
    (LA LBinv : (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e]
      (Fin D.d → GaloisField D.p D.e))
    (hLA : ∀ v : Fin D.d → Fin D.q,
      (fun i => G.eF ⟨ffMatMulVec D.ops A v i⟩) = LA (fun i => G.eF ⟨v i⟩))
    (hLB : ∀ v : Fin D.d → Fin D.q,
      (fun i => G.eF ⟨ffMatMulVec D.ops Binv v i⟩) = LBinv (fun i => G.eF ⟨v i⟩))
    (σ_k : GaloisField D.p D.e ≃+* GaloisField D.p D.e)
    (hσk : ∀ x : GaloisField D.p D.e, σ_k x = x ^ (D.p ^ k))
    (gFun : Perm (Fin D.d → GaloisField D.p D.e))
    (hgGL : gFun ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hg_eq : ∀ v, gFun v = LA (fun i => σ_k (LBinv v i)))
    (hS : ∀ s : Fin M, ∃ t : Fin M,
        projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) ⟨gFun, hgGL⟩
          (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) =
        G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩) :
    ∃ σm : Perm (Fin M),
      ffFrobSemilinActionM? D G.hMleN A Binv k = some σm ∧
      MatchesOnS G (projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) ⟨gFun, hgGL⟩) σm := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  haveI : Nonempty (Fin D.d) := ⟨⟨0, by have := G.hd9; omega⟩⟩
  refine ffActionM?_spec G
    (fun v => ffMatMulVec D.ops A fun i => ffPowIter (fun x => D.ops.pow x D.p) k (ffMatMulVec D.ops Binv v i))
    (projHom K V ⟨gFun, hgGL⟩) (fun s => ?_) hS
  obtain ⟨hv_c, hι⟩ := coordPG_mk G ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩
  have hveq : (fun i => G.eF ⟨ffMatMulVec D.ops A (fun j =>
        ffPowIter (fun x => D.ops.pow x D.p) k (ffMatMulVec D.ops Binv (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) j)) i⟩) =
      gFun (fun i => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ i⟩) := by
    rw [hLA, hg_eq]
    congr 1; ext j
    rw [ffFrobPow_eq G.hOps G.eF, ← hσk]
    have hb := congrFun (hLB (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩)) j
    rw [hb]
  have hne_g : gFun (fun i => G.eF ⟨D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩ i⟩) ≠ 0 :=
    fun h0 => hv_c (gFun.injective (h0.trans (GammaL_map_zero K V hgGL).symm))
  have hne : (fun i => G.eF ⟨ffMatMulVec D.ops A (fun j =>
        ffPowIter (fun x => D.ops.pow x D.p) k (ffMatMulVec D.ops Binv (D.coordPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) j)) i⟩) ≠ 0 := by
    rw [hveq]; exact hne_g
  refine ⟨hne, ?_⟩
  change projPerm ⟨gFun, hgGL⟩ _ = _
  rw [← hι, projPerm_mk ⟨gFun, hgGL⟩ _ hv_c hne_g]
  exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by simp [hveq]⟩

lemma ffFindBinaryQuadRep?_spec {p fDeg q : ℕ} [Fact p.Prime] (hf : 1 ≤ fDeg) (hq : p ^ fDeg = q) (hp2 : p ≠ 2)
    {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (q0 q1 rhs : Fin q) (hq0 : eF ⟨q0⟩ ≠ 0) (hq1 : eF ⟨q1⟩ ≠ 0) :
    let _ : Field (FFCarrier q ops) := ops.toField hOps
    ∃ x y : Fin q, ffFindBinaryQuadRep? ops q0 q1 rhs = some (x, y) ∧
      eF ⟨q0⟩ * (eF ⟨x⟩ * eF ⟨x⟩) + eF ⟨q1⟩ * (eF ⟨y⟩ * eF ⟨y⟩) = eF ⟨rhs⟩ := by
  classical
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p fDeg
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p fDeg (by omega), hq]
  let f1 : K → K := fun x => eF ⟨q0⟩ * (x * x)
  let f2 : K → K := fun y => eF ⟨rhs⟩ - eF ⟨q1⟩ * (y * y)
  let S1 : Finset K := Finset.univ.image f1
  let S2 : Finset K := Finset.univ.image f2
  have h_half_le : ∀ (a b : K) (ha : a ≠ 0) (f : K → K), (∀ x, f x = b + a * (x * x)) →
      Fintype.card K + 1 ≤ 2 * (Finset.univ.image f).card := by
    intro a b ha f hf
    have hfib : ∀ z ∈ Finset.univ.image f, (Finset.univ.filter fun x => f x = z).card ≤ 2 := by
      intro z hz
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.1 hz
      have hsub : (Finset.univ.filter fun x => f x = f x₀) ⊆ ({x₀, -x₀} : Finset K) := by
        intro x hx
        have hfx := (Finset.mem_filter.1 hx).2
        rw [hf x, hf x₀] at hfx
        have hx2 : x * x = x₀ * x₀ := mul_left_cancel₀ ha (add_left_cancel hfx)
        have hfac : (x - x₀) * (x + x₀) = 0 := by linear_combination hx2
        rcases mul_eq_zero.1 hfac with h | h
        · exact Finset.mem_insert.2 (Or.inl (sub_eq_zero.1 h))
        · exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 (add_eq_zero_iff_eq_neg.1 h)))
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hsum : Fintype.card K = ∑ z ∈ Finset.univ.image f, (Finset.univ.filter fun x => f x = z).card := by
      rw [← Finset.card_univ]
      exact Finset.card_eq_sum_card_fiberwise fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x)
    have h0_fib : (Finset.univ.filter fun x => f x = f 0).card ≤ 1 := by
      have hsub : (Finset.univ.filter fun x => f x = f 0) ⊆ ({0} : Finset K) := by
        intro x hx
        have hfx := (Finset.mem_filter.1 hx).2
        rw [hf x, hf 0] at hfx
        have hx2 : x * x = 0 * 0 := mul_left_cancel₀ ha (add_left_cancel hfx)
        rw [mul_zero, mul_self_eq_zero] at hx2
        exact Finset.mem_singleton.2 hx2
      exact (Finset.card_le_card hsub).trans (Finset.card_singleton 0).le
    have hf0_mem : f 0 ∈ Finset.univ.image f := Finset.mem_image_of_mem f (Finset.mem_univ 0)
    have hsum_le : Fintype.card K ≤ 1 + 2 * ((Finset.univ.image f).card - 1) := by
      rw [hsum, ← Finset.add_sum_erase _ _ hf0_mem]
      have hrest : ∑ z ∈ (Finset.univ.image f).erase (f 0), (Finset.univ.filter fun x => f x = z).card ≤
          2 * ((Finset.univ.image f).card - 1) := by
        calc ∑ z ∈ (Finset.univ.image f).erase (f 0), (Finset.univ.filter fun x => f x = z).card
            ≤ ∑ _z ∈ (Finset.univ.image f).erase (f 0), 2 :=
              Finset.sum_le_sum fun z hz => hfib z (Finset.mem_of_mem_erase hz)
          _ = ((Finset.univ.image f).erase (f 0)).card * 2 := Finset.sum_const _
          _ = 2 * ((Finset.univ.image f).card - 1) := by
              rw [Finset.card_erase_of_mem hf0_mem, mul_comm]
      omega
    have hpos : 1 ≤ (Finset.univ.image f).card := Finset.card_pos.2 ⟨f 0, hf0_mem⟩
    omega
  have hS1 : q + 1 ≤ 2 * S1.card := by
    rw [← hcardK]; exact h_half_le (eF ⟨q0⟩) 0 hq0 f1 (fun x => by simp [f1])
  have hS2 : q + 1 ≤ 2 * S2.card := by
    rw [← hcardK]; exact h_half_le (-eF ⟨q1⟩) (eF ⟨rhs⟩) (neg_ne_zero.2 hq1) f2 (fun y => by simp [f2]; ring)
  have hnonempty : (S1 ∩ S2).Nonempty := by
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    have hdisj' : Disjoint S1 S2 := Finset.disjoint_iff_inter_eq_empty.2 hdisj
    have hun := Finset.card_le_univ (S1 ∪ S2)
    rw [Finset.card_union_of_disjoint hdisj', hcardK] at hun
    omega
  obtain ⟨z, hz⟩ := hnonempty
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.1 hz
  obtain ⟨xK, _, hxK⟩ := Finset.mem_image.1 hx1
  obtain ⟨yK, _, hyK⟩ := Finset.mem_image.1 hx2
  let x₀ : Fin q := (eF.symm xK).val
  let y₀ : Fin q := (eF.symm yK).val
  have hok : (ops.add (ops.mul q0 (ops.mul x₀ x₀)) (ops.mul q1 (ops.mul y₀ y₀)) == rhs) = true :=
    beq_iff_eq.2 (congrArg FFCarrier.val (eF.injective (by
      rw [show (⟨ops.add (ops.mul q0 (ops.mul x₀ x₀)) (ops.mul q1 (ops.mul y₀ y₀))⟩ : FFCarrier q ops) =
        ⟨q0⟩ * (⟨x₀⟩ * ⟨x₀⟩) + ⟨q1⟩ * (⟨y₀⟩ * ⟨y₀⟩) from rfl,
        map_add, map_mul, map_mul, map_mul, map_mul]
      have hx_e : eF ⟨x₀⟩ = xK := eF.apply_symm_apply xK
      have hy_e : eF ⟨y₀⟩ = yK := eF.apply_symm_apply yK
      rw [hx_e, hy_e]
      change f1 xK + eF ⟨q1⟩ * (yK * yK) = eF ⟨rhs⟩
      rw [hxK, ← hyK]; simp [f2])))
  have hmem : (x₀, y₀) ∈ (List.finRange q).flatMap fun x => (List.finRange q).map fun y => (x, y) :=
    List.mem_flatMap.2 ⟨x₀, List.mem_finRange x₀, List.mem_map.2 ⟨y₀, List.mem_finRange y₀, rfl⟩⟩
  rcases hfind : ffFindBinaryQuadRep? ops q0 q1 rhs with _ | ⟨x, y⟩
  · exfalso; exact List.find?_eq_none.1 hfind (x₀, y₀) hmem hok
  · have hxy := beq_iff_eq.1 (List.find?_some (p := fun xy : Fin q × Fin q =>
      ops.add (ops.mul q0 (ops.mul xy.1 xy.1)) (ops.mul q1 (ops.mul xy.2 xy.2)) == rhs) hfind)
    refine ⟨x, y, rfl, ?_⟩
    have hev := congrArg (fun z : Fin q => eF ⟨z⟩) hxy
    rwa [show (⟨ops.add (ops.mul q0 (ops.mul x x)) (ops.mul q1 (ops.mul y y))⟩ : FFCarrier q ops) =
      ⟨q0⟩ * (⟨x⟩ * ⟨x⟩) + ⟨q1⟩ * (⟨y⟩ * ⟨y⟩) from rfl,
      map_add, map_mul, map_mul, map_mul, map_mul] at hev

/-! ## 3. Coset Completeness for `.sp` and `.su` -/

lemma g4_square_or_prim_mul_square {p e q : ℕ} [Fact p.Prime] (hf : 1 ≤ e) (hq : p ^ e = q)
    {ops : FFOps q} (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p e)
    (c : GaloisField p e) (hc : c ≠ 0) :
    if p = 2 then ∃ a : (GaloisField p e)ˣ, (a : GaloisField p e) * a = c
    else ∃ (a : (GaloisField p e)ˣ) (b : Bool),
      c = (if b then eF ⟨ffFindPrim q ops⟩ else 1) * ((a : GaloisField p e) * a) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let K := GaloisField p e
  split_ifs with hp2
  · have hchar2 : CharP K 2 := by subst hp2; exact inferInstance
    let frobK : K →+* K := frobenius K 2
    obtain ⟨aK, haK⟩ := (Finite.injective_iff_surjective.1 frobK.injective) c
    have ha0 : aK ≠ 0 := fun h0 => hc (by rw [← haK]; simp [frobK, frobenius_def, h0])
    exact ⟨Units.mk0 aK ha0, by rw [Units.val_mk0, ← sq]; exact haK⟩
  · obtain ⟨hpnz, _, hpgen⟩ := ffFindPrim_spec hf hq hOps eF
    let pU : Kˣ := Units.mk0 (eF ⟨ffFindPrim q ops⟩) hpnz
    let cU : Kˣ := Units.mk0 c hc
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hpgen ▸ Subgroup.mem_top cU)
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨pU ^ k, false, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      have h1 : (cU : K) = (pU ^ k : Kˣ) * (pU ^ k : Kˣ) := by
        rw [← Units.val_mul, ← zpow_add, ← hk]; exact congrArg Units.val hm.symm
      simpa [cU] using h1
    · refine ⟨pU ^ k, true, ?_⟩
      simp only [↓reduceIte]
      have h1 : (cU : K) = (pU : K) * ((pU ^ k : Kˣ) * (pU ^ k : Kˣ)) := by
        rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_one_add, ← show 2 * k + 1 = 1 + (k + k) by omega, ← hk]
        exact congrArg Units.val hm.symm
      simpa [cU, pU] using h1

private lemma g4Sp_basis_form {p fDeg q d : ℕ} [Fact p.Prime] {ops : FFOps q}
    (hOps : checkFieldOps q ops = true)
    (eF : let _ : Field (FFCarrier q ops) := ops.toField hOps
      FFCarrier q ops ≃+* GaloisField p fDeg)
    (hEven : Even d) (aMat : Fin d → Fin d → Fin q)
    (E : List (Fin d → Fin q))
    (LB : (Fin d → GaloisField p fDeg) ≃ₗ[GaloisField p fDeg] (Fin d → GaloisField p fDeg))
    (hLB_std : ∀ j : Fin d, LB (Pi.single j (1 : GaloisField p fDeg)) =
      fun r => eF ⟨(E.getD j.1 (fun _ => ops.zero)) r⟩)
    (hEGram : ∀ i j : Fin d, altFormOfMat (fun x => eF ⟨x⟩) aMat
        (fun k => eF ⟨(E.getD i.1 (fun _ => ops.zero)) k⟩)
        (fun k => eF ⟨(E.getD j.1 (fun _ => ops.zero)) k⟩) =
      if i.1 % 2 = 0 ∧ j.1 = i.1 + 1 then (1 : GaloisField p fDeg)
      else if j.1 % 2 = 0 ∧ i.1 = j.1 + 1 then (-1 : GaloisField p fDeg) else 0)
    (x y : Fin d → GaloisField p fDeg) :
    let K := GaloisField p fDeg
    let B := altFormOfMat (fun z => eF ⟨z⟩) aMat
    B (LB x) (LB y) = ∑ j : Fin d, if hj : j.1 % 2 = 0 ∧ j.1 + 1 < d then
      x j * y ⟨j.1 + 1, hj.2⟩ - x ⟨j.1 + 1, hj.2⟩ * y j else 0 := by
  let K := GaloisField p fDeg
  let B := altFormOfMat (fun z => eF ⟨z⟩) aMat
  have hx : x = ∑ i : Fin d, x i • Pi.single i (1 : K) := by
    ext r; rw [Finset.sum_apply]; simp [Pi.single_apply]
  have hy : y = ∑ j : Fin d, y j • Pi.single j (1 : K) := by
    ext r; rw [Finset.sum_apply]; simp [Pi.single_apply]
  dsimp only; conv_lhs => rw [hx, hy]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hLB_std]
  have hsplit : ∀ i : Fin d, (∑ j : Fin d, x i * (y j * B
      (fun r => eF ⟨(E.getD i.1 (fun _ => ops.zero)) r⟩)
      (fun r => eF ⟨(E.getD j.1 (fun _ => ops.zero)) r⟩))) =
      (if hi : i.1 % 2 = 0 ∧ i.1 + 1 < d then x i * y ⟨i.1 + 1, hi.2⟩
       else if hi' : i.1 % 2 = 1 ∧ 0 < i.1 then - (x i * y ⟨i.1 - 1, by omega⟩) else 0) := by
    intro i
    by_cases hi0 : i.1 % 2 = 0
    · have hi1 : i.1 + 1 < d := by obtain ⟨m, hm⟩ := hEven; omega
      rw [dite_eq_left ⟨hi0, hi1⟩, Finset.sum_eq_single ⟨i.1 + 1, hi1⟩]
      · rw [hEGram i ⟨i.1 + 1, hi1⟩, ite_eq_left ⟨hi0, rfl⟩, mul_one]
      · intro j _ hj
        have hj1 : j.1 ≠ i.1 + 1 := fun h => hj (Fin.ext h)
        have hi_ne : ¬ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) := fun h => by omega
        rw [hEGram i j, ite_eq_right (fun h => hj1 h.2), ite_eq_right hi_ne, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hi1 : i.1 % 2 = 1 := by omega
      have hi0' : 0 < i.1 := by omega
      rw [dite_eq_right (fun h => hi0 h.1), dite_eq_left ⟨hi1, hi0'⟩, Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · have hmod : (i.1 - 1) % 2 = 0 := by omega
        have heq : i.1 = (i.1 - 1) + 1 := by omega
        rw [hEGram i ⟨i.1 - 1, by omega⟩, ite_eq_right (fun h => hi0 h.1), ite_eq_left ⟨hmod, heq⟩]
        ring
      · intro j _ hj
        have hj1 : j.1 ≠ i.1 - 1 := fun h => hj (Fin.ext h)
        have h1 : ¬ (i.1 % 2 = 0 ∧ j.1 = i.1 + 1) := fun h => hi0 h.1
        have h2 : ¬ (j.1 % 2 = 0 ∧ i.1 = j.1 + 1) := fun h => hj1 (by omega)
        rw [hEGram i j, ite_eq_right h1, ite_eq_right h2, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hL : (∑ i : Fin d, ∑ j : Fin d, y j * (x i * B
      (fun r => eF ⟨(E.getD i.1 (fun _ => ops.zero)) r⟩)
      (fun r => eF ⟨(E.getD j.1 (fun _ => ops.zero)) r⟩))) =
      ∑ i : Fin d, if hi : i.1 % 2 = 0 ∧ i.1 + 1 < d then x i * y ⟨i.1 + 1, hi.2⟩
        else if hi' : i.1 % 2 = 1 ∧ 0 < i.1 then - (x i * y ⟨i.1 - 1, by omega⟩) else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (Finset.sum_congr rfl fun j _ => by ring).trans (hsplit i)
  rw [hL]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin d => i.1 % 2 = 0)]
  have hpart1 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => i.1 % 2 = 0),
      (if hi : i.1 % 2 = 0 ∧ i.1 + 1 < d then x i * y ⟨i.1 + 1, hi.2⟩
       else if hi' : i.1 % 2 = 1 ∧ 0 < i.1 then - (x i * y ⟨i.1 - 1, by omega⟩) else 0) =
      ∑ j : Fin d, if hj : j.1 % 2 = 0 ∧ j.1 + 1 < d then x j * y ⟨j.1 + 1, hj.2⟩ else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj0 : j.1 % 2 = 0
    · have hj1 : j.1 + 1 < d := by obtain ⟨m, hm⟩ := hEven; omega
      rw [ite_eq_left hj0, dite_eq_left ⟨hj0, hj1⟩, dite_eq_left ⟨hj0, hj1⟩]
    · simp [hj0]
  have hpart2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d => ¬ i.1 % 2 = 0),
      (if hi : i.1 % 2 = 0 ∧ i.1 + 1 < d then x i * y ⟨i.1 + 1, hi.2⟩
       else if hi' : i.1 % 2 = 1 ∧ 0 < i.1 then - (x i * y ⟨i.1 - 1, by omega⟩) else 0) =
      ∑ j : Fin d, if hj : j.1 % 2 = 0 ∧ j.1 + 1 < d then - (x ⟨j.1 + 1, hj.2⟩ * y j) else 0 := by
    have hrhs : (∑ j : Fin d, if hj : j.1 % 2 = 0 ∧ j.1 + 1 < d then - (x ⟨j.1 + 1, hj.2⟩ * y j) else 0) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.1 % 2 = 0),
          if hj : j.1 % 2 = 0 ∧ j.1 + 1 < d then - (x ⟨j.1 + 1, hj.2⟩ * y j) else 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj0 : j.1 % 2 = 0
      · rw [ite_eq_left hj0]
      · rw [ite_eq_right hj0, dite_eq_right (fun h => hj0 h.1)]
    rw [hrhs]
    refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
    · intro i₁ hi₁ i₂ hi₂ h; apply Fin.ext
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      have h' := congrArg Fin.val h; dsimp at h'; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj1 : j.1 + 1 < d := by obtain ⟨m, hm⟩ := hEven; omega
      exact ⟨⟨j.1 + 1, hj1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, Fin.ext (by simp)⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hi1 : i.1 % 2 = 1 := by omega
      have hi0 : 0 < i.1 := by omega
      have hmod : (i.1 - 1) % 2 = 0 := by omega
      have hlt : (i.1 - 1) + 1 < d := by omega
      have hi_eq : (⟨(i.1 - 1) + 1, hlt⟩ : Fin d) = i := Fin.ext (by dsimp; omega)
      rw [dite_eq_right (fun h => hi h.1), dite_eq_left ⟨hi1, hi0⟩, dite_eq_left ⟨hmod, hlt⟩, hi_eq]
  rw [hpart1, hpart2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

private lemma g4CosetsM?_sp_item {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (Bmat Binv : Fin D.d → Fin D.d → Fin D.q)
    (LB : (Fin D.d → GaloisField D.p D.e) ≃ₗ[GaloisField D.p D.e] (Fin D.d → GaloisField D.p D.e))
    (hLB_entry : ∀ (u : Fin D.d → GaloisField D.p D.e) i,
      LB u i = ∑ m : Fin D.d, G.eF ⟨Bmat i m⟩ * u m)
    (hLBinv : ∀ v : Fin D.d → Fin D.q,
      (fun i => G.eF ⟨ffMatMulVec D.ops Binv v i⟩) = LB.symm (fun i => G.eF ⟨v i⟩))
    (hB_LB : ∀ x y : Fin D.d → GaloisField D.p D.e,
      altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat (LB x) (LB y) =
        ∑ j : Fin D.d, if hj : j.1 % 2 = 0 ∧ j.1 + 1 < D.d then
          x j * y ⟨j.1 + 1, hj.2⟩ - x ⟨j.1 + 1, hj.2⟩ * y j else 0)
    (hS_gam : ∀ τ ∈ PGammaSp (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
      (altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat), ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩)
    (δ : Fin D.q) (hδ : G.eF ⟨δ⟩ ≠ 0) (k : ℕ) :
    letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let B := altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat
    let Mδ := ffDiagMat D.ops fun i : Fin D.d => if i.1 % 2 == 0 then δ else D.ops.one
    let σ_k := frobPowRingAut K D.p k
    ∃ (gFun : Perm V) (hgGL : gFun ∈ GammaL K V) (σm : Perm (Fin M)),
      ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat Mδ) Binv k = some σm ∧
      MatchesOnS G (projHom K V ⟨gFun, hgGL⟩) σm ∧
      projHom K V ⟨gFun, hgGL⟩ ∈ PGammaSp K V B ∧
      (∀ x y, gFun (x + y) = gFun x + gFun y) ∧
      (∀ (r : K) x, gFun (r • x) = σ_k r • gFun x) ∧
      (∀ x y, B (gFun x) (gFun y) = G.eF ⟨δ⟩ * σ_k (B x y)) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF := G.eF
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let B := altFormOfMat (fun z => eF ⟨z⟩) D.formMat
  let Mδ := ffDiagMat D.ops fun i : Fin D.d => if i.1 % 2 == 0 then δ else D.ops.one
  let σ_k := frobPowRingAut K D.p k
  let LDδ : V ≃ₗ[K] V :=
    { toFun := fun v i => (if i.1 % 2 = 0 then eF ⟨δ⟩ else 1) * v i
      invFun := fun v i => (if i.1 % 2 = 0 then (eF ⟨δ⟩)⁻¹ else 1) * v i
      left_inv := fun v => by
        ext i; dsimp only; split_ifs
        · exact inv_mul_cancel_left₀ hδ _
        · simp
      right_inv := fun v => by
        ext i; dsimp only; split_ifs
        · exact mul_inv_cancel_left₀ hδ _
        · simp
      map_add' := fun u v => by ext i; rw [Pi.add_apply, mul_add]; rfl
      map_smul' := fun c v => by
        ext i; change (if i.1 % 2 = 0 then eF ⟨δ⟩ else 1) * (c * v i) =
          c * ((if i.1 % 2 = 0 then eF ⟨δ⟩ else 1) * v i)
        ring }
  let gFun : Perm V :=
    { toFun := fun v => (LDδ.trans LB) (fun i => σ_k (LB.symm v i))
      invFun := fun w => LB (fun i => σ_k.symm (LDδ.symm (LB.symm w) i))
      left_inv := fun v => by
        dsimp only [LinearEquiv.trans_apply]
        have h1 : (fun i => σ_k.symm (LDδ.symm (LB.symm (LB (LDδ fun j => σ_k (LB.symm v j)))) i)) =
            fun i => LB.symm v i := by
          ext i; simp only [LinearEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
        rw [h1]; exact LB.apply_symm_apply v
      right_inv := fun w => by
        dsimp only [LinearEquiv.trans_apply]
        have h1 : (fun i => σ_k (LB.symm (LB fun j => σ_k.symm (LDδ.symm (LB.symm w) j)) i)) =
            fun i => LDδ.symm (LB.symm w) i := by
          ext i; simp only [LinearEquiv.symm_apply_apply, RingEquiv.apply_symm_apply]
        rw [h1, LDδ.apply_symm_apply, LB.apply_symm_apply] }
  have hLA : ∀ v : Fin D.d → Fin D.q,
      (fun i => eF ⟨ffMatMulVec D.ops (ffMatMul D.ops Bmat Mδ) v i⟩) =
      (LDδ.trans LB) (fun i => eF ⟨v i⟩) := fun v => by
    ext i
    rw [ffMatMulVec_eq G.hOps eF]
    simp_rw [ffMatMul_eq G.hOps eF]
    change ∑ j : Fin D.d, (∑ m : Fin D.d, eF ⟨Bmat i m⟩ * eF ⟨Mδ m j⟩) * eF ⟨v j⟩ =
      LB (LDδ fun j => eF ⟨v j⟩) i
    rw [hLB_entry]
    change ∑ j : Fin D.d, (∑ m : Fin D.d, eF ⟨Bmat i m⟩ * eF ⟨Mδ m j⟩) * eF ⟨v j⟩ =
      ∑ m : Fin D.d, eF ⟨Bmat i m⟩ * ((if m.1 % 2 = 0 then eF ⟨δ⟩ else 1) * eF ⟨v m⟩)
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hMd : ∀ j : Fin D.d, eF ⟨Mδ m j⟩ = if m = j then (if m.1 % 2 = 0 then eF ⟨δ⟩ else 1) else 0 := fun j => by
      dsimp only [Mδ, ffDiagMat]
      by_cases hmj : m = j
      · subst hmj; simp only [beq_self_eq_true, ↓reduceIte]
        by_cases hm2 : (m.1 % 2 == 0) = true
        · have hm0 : m.1 % 2 = 0 := by simpa using hm2
          rw [ite_eq_left hm2, ite_eq_left hm0]
        · rw [ite_eq_right hm2, ite_eq_right (fun h => absurd (by simpa using h) hm2)]
          exact (congrArg eF (show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl)).trans (map_one eF)
      · have hne : (m == j) = false := beq_false_of_ne hmj
        rw [ite_eq_right (fun h => by simp [hne] at h), ite_eq_right hmj]
        exact (congrArg eF (show (⟨D.ops.zero⟩ : FFCarrier D.q D.ops) = 0 from rfl)).trans (map_zero eF)
    rw [Finset.sum_eq_single m]
    · simp [hMd m]
    · intro j _ hjm; rw [hMd j, ite_eq_right hjm.symm, zero_mul, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hadd_g : ∀ x y, gFun (x + y) = gFun x + gFun y := fun u v => by
    change (LDδ.trans LB) (fun i => σ_k (LB.symm (u + v) i)) =
      (LDδ.trans LB) (fun i => σ_k (LB.symm u i)) + (LDδ.trans LB) (fun i => σ_k (LB.symm v i))
    rw [← (LDδ.trans LB).map_add]; congr 1; ext i; rw [LB.symm.map_add, Pi.add_apply, map_add]; rfl
  have hsm_g : ∀ (c : K) v, gFun (c • v) = σ_k c • gFun v := fun c v => by
    change (LDδ.trans LB) (fun i => σ_k (LB.symm (c • v) i)) =
      σ_k c • (LDδ.trans LB) (fun i => σ_k (LB.symm v i))
    rw [← (LDδ.trans LB).map_smul]; congr 1; ext i; rw [LB.symm.map_smul, Pi.smul_apply, smul_eq_mul, map_mul]; rfl
  have hB_g : ∀ x y, B (gFun x) (gFun y) = eF ⟨δ⟩ * σ_k (B x y) := fun x y => by
    change B (LB (LDδ (fun i => σ_k (LB.symm x i)))) (LB (LDδ (fun i => σ_k (LB.symm y i)))) =
      eF ⟨δ⟩ * σ_k (B x y)
    rw [hB_LB]
    have hBx := hB_LB (LB.symm x) (LB.symm y)
    rw [LB.apply_symm_apply x, LB.apply_symm_apply y] at hBx
    rw [hBx, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have hj1 : (j.1 + 1) % 2 ≠ 0 := by omega
      simp [LDδ, hj.1, hj1, map_sub, map_mul]; ring
    · rw [map_zero, mul_zero]
  have hgGam : gFun ∈ GammaSp K V B := ⟨σ_k, eF ⟨δ⟩, hδ, hadd_g, hsm_g, hB_g⟩
  have hgGL : gFun ∈ GammaL K V := GammaSp_le_GammaL B hgGam
  have hmem_PG : projHom K V ⟨gFun, hgGL⟩ ∈ PGammaSp K V B :=
    ⟨gFun, hgGam, fun v hv => by
      have hgv : gFun v ≠ 0 := fun h0 => hv (gFun.injective (h0.trans (GammaL_map_zero K V hgGL).symm))
      exact ⟨hgv, projPerm_mk ⟨gFun, hgGL⟩ v hv hgv⟩⟩
  obtain ⟨σm, hσm, hm⟩ := ffFrobSemilinActionM?_spec G (ffMatMul D.ops Bmat Mδ) Binv k
    (LDδ.trans LB) LB.symm hLA hLBinv σ_k (frobPowRingAut_apply K D.p k) gFun hgGL
    (fun _ => rfl) (hS_gam _ hmem_PG)
  exact ⟨gFun, hgGL, σm, hσm, hm, hmem_PG, hadd_g, hsm_g, hB_g⟩

private lemma g4CosetsM?_sp_cover {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime]
    [Nontrivial (Fin D.d → GaloisField D.p D.e)]
    (hSp_GL : Sp (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
        (altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat) ≤
      GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (g : Perm (Fin D.d → GaloisField D.p D.e))
    (hgGL : g ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (σ : GaloisField D.p D.e ≃+* GaloisField D.p D.e)
    (c : GaloisField D.p D.e) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (r : GaloisField D.p D.e) x, g (r • x) = σ r • g x)
    (hBg : ∀ x y, altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat (g x) (g y) =
      c * σ (altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat x y))
    (k : ℕ) (hσk : ∀ z : GaloisField D.p D.e, σ z = z ^ D.p ^ k)
    (a : (GaloisField D.p D.e)ˣ) (δ : Fin D.q)
    (hc_eq : c = G.eF ⟨δ⟩ * ((a : GaloisField D.p D.e) * a))
    (gC : Perm (Fin D.d → GaloisField D.p D.e))
    (hgC_GL : gC ∈ GammaL (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e))
    (hCadd : ∀ x y, gC (x + y) = gC x + gC y)
    (hCsmul : ∀ (r : GaloisField D.p D.e) x, gC (r • x) = frobPowRingAut (GaloisField D.p D.e) D.p k r • gC x)
    (hCB : ∀ x y, altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat (gC x) (gC y) =
      G.eF ⟨δ⟩ * frobPowRingAut (GaloisField D.p D.e) D.p k
        (altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat x y)) :
    projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) ⟨g, hgGL⟩ *
      (projHom (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e) ⟨gC, hgC_GL⟩)⁻¹ ∈
      PSp (GaloisField D.p D.e) (Fin D.d → GaloisField D.p D.e)
        (altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat) := by
  let K := GaloisField D.p D.e
  let V := Fin D.d → K
  let B := altFormOfMat (fun z => G.eF ⟨z⟩) D.formMat
  let g_sc : Perm V :=
    { toFun := fun v => (a⁻¹ : Kˣ) • g v
      invFun := fun v => g⁻¹ ((a : Kˣ) • v)
      left_inv := fun v => by simp [smul_smul]
      right_inv := fun v => by simp [smul_smul] }
  let hg_sc_GL : g_sc ∈ GammaL K V :=
    ⟨σ, fun u v => by simp [g_sc, hadd, smul_add], fun r v => by
      simp only [g_sc, Equiv.coe_fn_mk, hsmul]; rw [smul_comm]⟩
  have hg_sc_eq : projHom K V ⟨g, hgGL⟩ = projHom K V ⟨g_sc, hg_sc_GL⟩ := by
    ext P; induction P using Projectivization.ind with
    | h v hv =>
      have hgv : g v ≠ 0 := fun h0 => hv (g.injective (h0.trans (GammaL_map_zero K V hgGL).symm))
      have hgsv : g_sc v ≠ 0 := fun h0 => hgv (by
        change (a⁻¹ : Kˣ) • g v = 0 at h0
        rw [Units.smul_def] at h0
        exact (smul_eq_zero.1 h0).resolve_left a⁻¹.ne_zero)
      change projPerm ⟨g, hgGL⟩ _ = projPerm ⟨g_sc, hg_sc_GL⟩ _
      rw [projPerm_mk ⟨g, hgGL⟩ v hv hgv, projPerm_mk ⟨g_sc, hg_sc_GL⟩ v hv hgsv]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨a, by
        change (a : Kˣ) • ((a⁻¹ : Kˣ) • g v) = g v
        rw [smul_smul, mul_inv_cancel, one_smul]⟩
  have hσ_eq : ∀ z : K, σ z = frobPowRingAut K D.p k z := fun z =>
    (hσk z).trans (frobPowRingAut_apply K D.p k z).symm
  let gS : Perm V := g_sc * gC⁻¹
  have hCinv_add : ∀ x y : V, gC⁻¹ (x + y) = gC⁻¹ x + gC⁻¹ y := fun x y =>
    gC.injective (by rw [perm_apply_inv_self, hCadd, perm_apply_inv_self, perm_apply_inv_self])
  have hCinv_smul : ∀ (r : K) (x : V), gC⁻¹ (r • x) = (frobPowRingAut K D.p k).symm r • gC⁻¹ x :=
    fun r x => gC.injective (by rw [perm_apply_inv_self, hCsmul, perm_apply_inv_self, RingEquiv.apply_symm_apply])
  let L : V ≃ₗ[K] V :=
    { toEquiv := gS
      map_add' := fun x y => by
        change g_sc (gC⁻¹ (x + y)) = g_sc (gC⁻¹ x) + g_sc (gC⁻¹ y)
        rw [hCinv_add]; simp [g_sc, hadd, smul_add]
      map_smul' := fun r x => by
        change g_sc (gC⁻¹ (r • x)) = r • g_sc (gC⁻¹ x)
        rw [hCinv_smul]
        change (a⁻¹ : Kˣ) • g ((frobPowRingAut K D.p k).symm r • gC⁻¹ x) = r • ((a⁻¹ : Kˣ) • g (gC⁻¹ x))
        rw [hsmul, smul_comm, hσ_eq, RingEquiv.apply_symm_apply] }
  have hBL : ∀ x y, B (L x) (L y) = B x y := fun x y => by
    change B ((a⁻¹ : Kˣ) • g (gC⁻¹ x)) ((a⁻¹ : Kˣ) • g (gC⁻¹ y)) = B x y
    rw [Units.smul_def, Units.smul_def, B.map_smul, LinearMap.smul_apply, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, hBg, hc_eq]
    have hBxy : B x y = B (gC (gC⁻¹ x)) (gC (gC⁻¹ y)) := by
      rw [perm_apply_inv_self, perm_apply_inv_self]
    rw [hBxy, hCB, ← hσ_eq]
    simp only [Units.val_inv_eq_inv_val]
    field_simp [a.ne_zero]
  have hgS_Sp : gS ∈ Sp K V B := ⟨L, hBL, rfl⟩
  have hgS_GL : gS ∈ GammaL K V := hSp_GL hgS_Sp
  have hτS_eq : projHom K V ⟨g, hgGL⟩ * (projHom K V ⟨gC, hgC_GL⟩)⁻¹ = projHom K V ⟨gS, hgS_GL⟩ := by
    rw [hg_sc_eq, ← (projHom K V).map_inv, ← (projHom K V).map_mul]
    congr 1
  rw [hτS_eq, PSp, projImage_eq_map]
  · exact ⟨⟨gS, hgS_GL⟩, hgS_Sp, rfl⟩
  · exact hSp_GL

lemma g4CosetsM?_sp {n M : ℕ} {perpS : Fin M → Fin M → Bool} {D : ProjPolarData M}
    (G : VerifiedProjPolarGeom n M perpS D) [Fact D.p.Prime] (hk : D.kind = .sp) :
    let K := GaloisField D.p D.e
    let V := Fin D.d → K
    let B := altFormOfMat (fun x => G.eF ⟨x⟩) D.formMat
    ∃ cosetsM : List (Perm (Fin M)),
      g4CosetsM? D G.hMleN = some cosetsM ∧
      cosetsM.length ≤ 8 * M * M ∧
      (∀ σ ∈ cosetsM, σ ∈ pullbackS G (PGammaSp K V B)) ∧
      (∀ τ ∈ PGammaSp K V B, ∃ σ ∈ cosetsM, ∃ τc ∈ PGammaSp K V B,
        MatchesOnS G τc σ ∧ τ * τc⁻¹ ∈ PSp K V B) := by
  letI : Field (FFCarrier D.q D.ops) := D.ops.toField G.hOps
  let eF : FFCarrier D.q D.ops ≃+* GaloisField D.p D.e := G.eF
  let K := GaloisField D.p D.e
  letI : Fintype K := Fintype.ofFinite K
  let V := Fin D.d → K
  let ρ : Fin D.q → K := fun x => eF ⟨x⟩
  let B := altFormOfMat ρ D.formMat
  haveI : Nontrivial V := g4_nontrivial_V G
  have hspec := G.hKindSpec; rw [hk] at hspec; dsimp only at hspec
  rcases hspec with ⟨hNM, hEven, _, hBalt, hBnd, _, _⟩
  obtain ⟨E, hE_eq⟩ := buildSympBasis?_complete G hk
  have hE_ver : verifySympBasisB D.ops D.d D.formMat E = true := by
    unfold buildSympBasis? at hE_eq; dsimp only at hE_eq
    split_ifs at hE_eq with h
    exact Option.some.inj hE_eq ▸ h
  obtain ⟨hElen, hELI, hEGram⟩ := verifySympBasisB_sound G.hOps G.eF D.formMat E hE_ver
  let Bmat := ffColsMat D.ops E
  obtain ⟨Binv, hBinv_eq⟩ := ffColsMat_invert_complete G.hOps G.eF E hElen hELI
  obtain ⟨hBBinv, hBinvB⟩ := ffInvertMat?_sound G.hOps G.eF Bmat Binv hBinv_eq
  let LB : V ≃ₗ[K] V := linEquivOfFFMat G.hOps G.eF Bmat Binv hBBinv hBinvB
  let LBinv : V ≃ₗ[K] V := LB.symm
  have hLB_entry : ∀ (u : V) i, LB u i = ∑ m : Fin D.d, eF ⟨Bmat i m⟩ * u m :=
    fun _ _ => rfl
  have hLBinv : ∀ v : Fin D.d → Fin D.q, (fun i => G.eF ⟨ffMatMulVec D.ops Binv v i⟩) = LBinv (fun i => G.eF ⟨v i⟩) :=
    fun v => by ext i; exact ffMatMulVec_eq G.hOps G.eF Binv v i
  have hLB_std : ∀ j : Fin D.d, LB (Pi.single j (1 : K)) = fun r => ρ ((E.getD j.1 (fun _ => D.ops.zero)) r) := by
    intro j; ext r
    change (∑ k : Fin D.d, eF ⟨Bmat r k⟩ * ((Pi.single j (1 : K) : Fin D.d → K) k)) = _
    simp only [Bmat, ffColsMat, ρ, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hB_LB : ∀ x y : Fin D.d → K,
      B (LB x) (LB y) = ∑ j : Fin D.d, if hj : j.1 % 2 = 0 ∧ j.1 + 1 < D.d then
        x j * y ⟨j.1 + 1, hj.2⟩ - x ⟨j.1 + 1, hj.2⟩ * y j else 0 :=
    fun x y => g4Sp_basis_form G.hOps G.eF hEven D.formMat E LB hLB_std hEGram x y
  let deltas := if D.p == 2 then [D.ops.one] else [D.ops.one, ffFindPrim D.q D.ops]
  have hdel_nz : ∀ δ ∈ deltas, eF ⟨δ⟩ ≠ 0 := fun δ hδ => by
    dsimp only [deltas] at hδ; split_ifs at hδ
    · rcases List.mem_singleton.1 hδ with rfl
      rw [show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one]; exact one_ne_zero
    · rcases List.mem_cons.1 hδ with rfl | hδ'
      · rw [show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one]; exact one_ne_zero
      · rcases List.mem_singleton.1 hδ' with rfl; exact (ffFindPrim_spec G.he G.hq G.hOps G.eF).1
  have hS_gam : ∀ τ ∈ PGammaSp K V B, ∀ s : Fin M, ∃ t : Fin M,
      τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩) = G.ιPG ⟨t.1, Nat.lt_of_lt_of_le t.2 G.hMleN⟩ := fun τ hτ s => by
    obtain ⟨P, hP⟩ := G.ιPG.surjective (τ (G.ιPG ⟨s.1, Nat.lt_of_lt_of_le s.2 G.hMleN⟩))
    exact ⟨⟨P.1, by have := hNM; omega⟩, by rw [← hP]⟩
  have hitem_ok : ∀ (δ : Fin D.q) (hδ : eF ⟨δ⟩ ≠ 0) (k : ℕ),
      let Mδ := ffDiagMat D.ops fun i : Fin D.d => if i.1 % 2 == 0 then δ else D.ops.one
      let σ_k := frobPowRingAut K D.p k
      ∃ (gFun : Perm V) (hgGL : gFun ∈ GammaL K V) (σm : Perm (Fin M)),
        ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat Mδ) Binv k = some σm ∧
        MatchesOnS G (projHom K V ⟨gFun, hgGL⟩) σm ∧
        projHom K V ⟨gFun, hgGL⟩ ∈ PGammaSp K V B ∧
        (∀ x y, gFun (x + y) = gFun x + gFun y) ∧
        (∀ (r : K) x, gFun (r • x) = σ_k r • gFun x) ∧
        (∀ x y, B (gFun x) (gFun y) = eF ⟨δ⟩ * σ_k (B x y)) :=
    fun δ hδ k => g4CosetsM?_sp_item G Bmat Binv LB hLB_entry hLBinv hB_LB hS_gam δ hδ k
  have h_ex_σ : ∀ (δ : Fin D.q), δ ∈ deltas → ∀ k : ℕ, ∃ σm : Perm (Fin M),
      ffFrobSemilinActionM? D G.hMleN (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i =>
        if i.1 % 2 == 0 then δ else D.ops.one)) Binv k = some σm :=
    fun δ hδ k => let ⟨_, _, σm, h, _⟩ := hitem_ok δ (hdel_nz δ hδ) k; ⟨σm, h⟩
  have hmapM : ∀ l : List (Fin D.q × ℕ),
      (∀ p ∈ l, p.1 ∈ deltas) →
      ∃ cosets : List (Perm (Fin M)),
        (l.map fun p => (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then p.1 else D.ops.one), p.2)).mapM
          (fun ak => ffFrobSemilinActionM? D G.hMleN ak.1 Binv ak.2) = some cosets ∧
        cosets.length = l.length ∧
        (∀ σ ∈ cosets, ∃ p ∈ l, ffFrobSemilinActionM? D G.hMleN
          (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then p.1 else D.ops.one)) Binv p.2 = some σ) ∧
        (∀ p ∈ l, ∃ σ ∈ cosets, ffFrobSemilinActionM? D G.hMleN
          (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then p.1 else D.ops.one)) Binv p.2 = some σ) := by
    intro l hl; induction l with
    | nil => refine ⟨[], rfl, rfl, ?_, ?_⟩ <;> intro _ h <;> cases h
    | cons p t ih =>
      obtain ⟨σ0, hσ0⟩ := h_ex_σ p.1 (hl p List.mem_cons_self) p.2
      obtain ⟨cs, hcs, hlen, hf, hb⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      refine ⟨σ0 :: cs, ?_, by simp [hlen], ?_, ?_⟩
      · rw [List.map_cons, List.mapM_cons, hσ0, hcs]; rfl
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨p, List.mem_cons_self, hσ0⟩
        · obtain ⟨q, hqt, hq⟩ := hf x hx; exact ⟨q, List.mem_cons_of_mem _ hqt, hq⟩
      · intro q hq; rcases List.mem_cons.1 hq with rfl | hq
        · exact ⟨σ0, List.mem_cons_self, hσ0⟩
        · obtain ⟨σ', hσ', hm'⟩ := hb q hq; exact ⟨σ', List.mem_cons_of_mem _ hσ', hm'⟩
  let pairs := deltas.flatMap fun δ => (List.range D.e).map fun k => (δ, k)
  obtain ⟨cosetsM, hcos_eq, hlen_cos, hf_cos, hb_cos⟩ := hmapM pairs (fun p hp => by
    simp only [pairs, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨δ, hδ, _, _, rfl⟩; exact hδ)
  have hdef : g4CosetsM? D G.hMleN = some cosetsM := by
    unfold g4CosetsM?; rw [hk]; dsimp only; unfold g4CosetsSp?
    rw [hE_eq]; dsimp only; rw [hBinv_eq]; dsimp only
    have hmap_eq : (pairs.map fun p => (ffMatMul D.ops Bmat (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then p.1 else D.ops.one), p.2)) =
        deltas.flatMap (fun δ => (List.range D.e).map fun k =>
          (ffMatMul D.ops (ffColsMat D.ops E) (ffDiagMat D.ops fun i => if i.1 % 2 == 0 then δ else D.ops.one), k)) := by
      simp only [pairs, List.map_flatMap, List.map_map]; rfl
    rw [← hmap_eq, hcos_eq]
  refine ⟨cosetsM, hdef, ?_, ?_, ?_⟩
  · have hqM := g4_q_lt_M G
    have heq : D.e ≤ D.q := by
      have hp2 : 2 ≤ D.p := G.hp.out.two_le
      calc D.e ≤ 2 ^ D.e := Nat.le_of_lt Nat.lt_two_pow_self
        _ ≤ D.p ^ D.e := Nat.pow_le_pow_left hp2 D.e
        _ = D.q := G.hq
    have hdel_len : deltas.length ≤ 2 := by dsimp only [deltas]; split_ifs <;> simp
    have hpairs_len : pairs.length ≤ 2 * D.e := by
      have : ∀ l : List (Fin D.q), (l.flatMap fun δ => (List.range D.e).map fun k => (δ, k)).length = l.length * D.e := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih, List.length_cons, Nat.add_one_mul]; omega
      rw [show pairs = deltas.flatMap fun δ => (List.range D.e).map fun k => (δ, k) from rfl, this]
      exact Nat.mul_le_mul_right D.e hdel_len
    rw [hlen_cos]
    calc pairs.length ≤ 2 * D.e := hpairs_len
      _ ≤ 2 * M := Nat.mul_le_mul_left 2 (by omega)
      _ ≤ 8 * M * M := by nlinarith [show 1 ≤ M by omega]
  · intro σ hσ
    obtain ⟨p, hp, hp_act⟩ := hf_cos σ hσ
    have hpδ : p.1 ∈ deltas := by
      simp only [pairs, List.mem_flatMap, List.mem_map] at hp
      rcases hp with ⟨δ, hδ, _, _, rfl⟩; exact hδ
    obtain ⟨gC, hgC_GL, σm, hσm, hmC, hC_PG, _⟩ := hitem_ok p.1 (hdel_nz p.1 hpδ) p.2
    rw [← Option.some.inj (hp_act.symm.trans hσm)] at hmC
    exact ⟨_, hC_PG, hmC⟩
  · intro τ hτ
    rcases hτ with ⟨g, hgGam, hτ_act⟩
    have hgGL : g ∈ GammaL K V := GammaSp_le_GammaL B hgGam
    have hτ_eq : τ = projHom K V ⟨g, hgGL⟩ := by
      ext P; induction P using Projectivization.ind with
      | h v hv =>
        obtain ⟨hv', hmk⟩ := hτ_act v hv
        rw [hmk]; exact (projPerm_mk ⟨g, hgGL⟩ v hv hv').symm
    rcases hgGam with ⟨σ, c, hc0, hadd, hsmul, hBg⟩
    obtain ⟨k, hk_lt, hσk⟩ := ringAut_eq_frobPow_lt D.p D.e G.he σ
    have hsq := g4_square_or_prim_mul_square G.he G.hq G.hOps G.eF c hc0
    have h_choose : ∃ (a : Kˣ) (δ : Fin D.q), δ ∈ deltas ∧ c = eF ⟨δ⟩ * ((a : K) * a) := by
      split_ifs at hsq with hp2
      · obtain ⟨a, ha⟩ := hsq
        refine ⟨a, D.ops.one, ?_, ?_⟩
        · dsimp only [deltas]; rw [ite_eq_left (beq_iff_eq.2 hp2)]; exact List.mem_singleton.2 rfl
        · rw [show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl, map_one, one_mul]; exact ha.symm
      · obtain ⟨a, b, hab⟩ := hsq
        cases b
        · refine ⟨a, D.ops.one, ?_, ?_⟩
          · dsimp only [deltas]; rw [ite_eq_right (by simp [hp2])]; exact List.mem_cons_self
          · simpa [show (⟨D.ops.one⟩ : FFCarrier D.q D.ops) = 1 from rfl] using hab
        · refine ⟨a, ffFindPrim D.q D.ops, ?_, ?_⟩
          · dsimp only [deltas]; rw [ite_eq_right (by simp [hp2])]; exact List.mem_cons_of_mem _ (List.mem_singleton.2 rfl)
          · simpa using hab
    obtain ⟨a, δ, hδ_mem, hc_eq⟩ := h_choose
    have hδ_nz : eF ⟨δ⟩ ≠ 0 := hdel_nz δ hδ_mem
    obtain ⟨gC, hgC_GL, σm, hσm, hmC, hC_PG, hCadd, hCsmul, hCB⟩ := hitem_ok δ hδ_nz k
    have hp_mem : (δ, k) ∈ pairs := List.mem_flatMap.2 ⟨δ, hδ_mem, List.mem_map.2 ⟨k, List.mem_range.2 hk_lt, rfl⟩⟩
    obtain ⟨σc, hσc_mem, hσc_act⟩ := hb_cos (δ, k) hp_mem
    have hσeq : σm = σc := Option.some.inj (hσm.symm.trans hσc_act)
    rw [hσeq] at hmC
    refine ⟨σc, hσc_mem, projHom K V ⟨gC, hgC_GL⟩, hC_PG, hmC, ?_⟩
    have hSp_GL : Sp K V B ≤ GammaL K V := fun _ ⟨L, _, hL⟩ =>
      ⟨RingEquiv.refl K, fun u v => by rw [← hL]; exact L.map_add u v,
       fun r v => by rw [← hL]; exact L.map_smul r v⟩
    rw [hτ_eq]
    exact g4CosetsM?_sp_cover G hSp_GL g hgGL σ c hadd hsmul hBg k hσk a δ hc_eq gC hgC_GL hCadd hCsmul hCB

end

end GaloisGroups.E2E.Primitive.PhaseD_AS.G4Outer
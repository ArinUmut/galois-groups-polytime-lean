import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassDescent
import GaloisGroups.E2E.Geometry.CompP6

/-!
# Family `F2.L`: Projective Space Verifier, Coordinatization, and Incidence Lifting

Provides:
1. Computable projective-space table reconstruction & verification (`grassLineB`, `ProjSpaceData`,
   `verifyGenFieldTableB`, `normalizeVecFin`, `buildProjSpaceData?`, `verifyProjSpaceB`,
   `f2LBpts`, `f2LInc`, `liftPermViaInc?`, `findPrimElemFin`, `findPointOfVecFin`), all
   outside `noncomputable section` and verified `#assert_computable`.
2. Soundness (`verifyProjSpaceB_geom` → `VerifiedProjGeom`, `projGeom_gens_eq`,
   `liftPermViaInc?_spec`, `findPrimElemFin_spec`, `findPointOfVecFin_spec`).
3. Completeness (`buildProjSpaceData?_complete`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable projective-space reconstruction and verification -/

/-- Projective line relation extracted from `GrassResult.lines` (matching `verifyGrassB`). -/
def grassLineB {M : ℕ} (lines : List (List (Fin M))) (x y z : Fin M) : Bool :=
  if x == y then false
  else match lines.filter (fun l => x ∈ l && y ∈ l) with
    | [l] => decide (z ∈ l)
    | _ => false

/-- Verified finite-field and normalized projective-coordinate data on `Fin M`. -/
structure ProjSpaceData (M : ℕ) : Type where
  q : ℕ
  p : ℕ
  e : ℕ
  d : ℕ
  addT : Fin q → Fin q → Fin q
  mulT : Fin q → Fin q → Fin q
  zeroQ : Fin q
  oneQ : Fin q
  cvec : Fin M → Fin d → Fin q

/-- Multiplicative inverse in `(Fin q, mulT, zeroQ, oneQ)` (returns `zeroQ` at `zeroQ`). -/
def invFinQ {q : ℕ} (mulT : Fin q → Fin q → Fin q) (zeroQ oneQ c : Fin q) : Fin q :=
  if c == zeroQ then zeroQ
  else ((List.finRange q).find? fun b => mulT c b == oneQ && mulT b c == oneQ).getD zeroQ

/-- Additive inverse in `(Fin q, addT, zeroQ)`. -/
def negFinQ {q : ℕ} (addT : Fin q → Fin q → Fin q) (zeroQ c : Fin q) : Fin q :=
  ((List.finRange q).find? fun b => addT c b == zeroQ).getD zeroQ

/-- Exponentiation `a ^ r` in `(Fin q, mulT, oneQ)`. -/
def powFinQ {q : ℕ} (mulT : Fin q → Fin q → Fin q) (oneQ a : Fin q) : ℕ → Fin q
  | 0 => oneQ
  | r + 1 => mulT (powFinQ mulT oneQ a r) a

/-- Canonical projective normalization: rescale `v` so its first nonzero coordinate equals `oneQ`. -/
def normalizeVecFin {q d : ℕ} (mulT : Fin q → Fin q → Fin q) (zeroQ oneQ : Fin q)
    (v : Fin d → Fin q) : Fin d → Fin q :=
  match (List.finRange d).find? fun i => v i != zeroQ with
  | none => v
  | some i0 =>
    let inv := invFinQ mulT zeroQ oneQ (v i0)
    fun i => mulT inv (v i)

/-- Check if `v` is nonzero and canonically normalized (first nonzero entry equals `oneQ`). -/
def isNormVecFin {q d : ℕ} (zeroQ oneQ : Fin q) (v : Fin d → Fin q) : Bool :=
  match (List.finRange d).find? fun i => v i != zeroQ with
  | none => false
  | some i0 => v i0 == oneQ

/-- Check proportionality of nonzero vectors `u, v : Fin d → Fin q` over `(Fin q, mulT, zeroQ)`. -/
def collinProjFin {q d : ℕ} (mulT : Fin q → Fin q → Fin q) (zeroQ : Fin q)
    (u v : Fin d → Fin q) : Bool :=
  match (List.finRange d).find? fun i => u i != zeroQ with
  | none => false
  | some i0 =>
    (v i0 != zeroQ) && (List.finRange d).all fun i => mulT (v i0) (u i) == mulT (u i0) (v i)

/-- Check if `w` lies on the projective line through `u` and `v` over `(Fin q, addT, mulT, zeroQ)`. -/
def onLineProjFin {q d : ℕ} (addT mulT : Fin q → Fin q → Fin q) (zeroQ : Fin q)
    (u v w : Fin d → Fin q) : Bool :=
  collinProjFin mulT zeroQ w u || collinProjFin mulT zeroQ w v ||
    (List.finRange q).any fun t =>
      collinProjFin mulT zeroQ w (fun i => addT (u i) (mulT t (v i)))

/-- General finite-field table check for arbitrary prime power `q = p ^ e ≥ 2`. -/
def verifyGenFieldTableB (q p e : ℕ) (addT mulT : Fin q → Fin q → Fin q)
    (zeroQ oneQ : Fin q) : Bool :=
  isPrimeB p && decide (1 ≤ e) && decide (p ^ e = q) && decide (2 ≤ q) &&
  (zeroQ != oneQ) &&
  (List.finRange q).all (fun a =>
    addT a zeroQ == a && addT zeroQ a == a &&
    ((List.finRange q).any fun b => addT a b == zeroQ && addT b a == zeroQ) &&
    mulT a oneQ == a && mulT oneQ a == a && mulT a zeroQ == zeroQ && mulT zeroQ a == zeroQ &&
    (a == zeroQ || (List.finRange q).any fun b => mulT a b == oneQ && mulT b a == oneQ)) &&
  (List.finRange q).all (fun a => (List.finRange q).all fun b =>
    addT a b == addT b a && mulT a b == mulT b a) &&
  (List.finRange q).all (fun a => (List.finRange q).all fun b => (List.finRange q).all fun c =>
    addT (addT a b) c == addT a (addT b c) &&
    mulT (mulT a b) c == mulT a (mulT b c) &&
    mulT a (addT b c) == addT (mulT a b) (mulT a c))

/-- Reconstruct `ProjSpaceData M` from `(q, d, Lb)` via `Geometry.gFrame` and `Geometry.CompP2`,
with canonically normalized coordinates `cvec`. -/
def buildProjSpaceData? {M : ℕ} (q d : ℕ) (Lb : Fin M → Fin M → Fin M → Bool) :
    Option (ProjSpaceData M) :=
  if hM0 : M = 0 then none
  else if hd9 : 9 ≤ d then
    if hq2 : 2 ≤ q then
      have : NeZero M := ⟨hM0⟩
      let kfr := d - 3
      let F := Geometry.gFrame Lb kfr
      let baseL := Geometry.baseList Lb F
      if hlen : baseL.length = q then
        let p := q.minFac
        let e := Nat.log p q
        let idxOfBase (z : Fin M) : Fin q :=
          match baseL.findIdx? (fun w => w == z) with
          | some idx => if h : idx < q then ⟨idx, h⟩ else ⟨0, by omega⟩
          | none => ⟨0, by omega⟩
        let ptOfBase (c : Fin q) : Fin M := baseL.get (finCongr hlen.symm c)
        let zeroQ : Fin q := idxOfBase (Geometry.zeroP F)
        let oneQ : Fin q := idxOfBase (Geometry.oneP F)
        let addT (a b : Fin q) : Fin q :=
          idxOfBase (Geometry.addP Lb F (ptOfBase a) (ptOfBase b))
        let mulT (a b : Fin q) : Fin q :=
          idxOfBase (Geometry.mulP Lb F (ptOfBase a) (ptOfBase b))
        let rawCvec (x : Fin M) (j : Fin d) : Fin q :=
          idxOfBase (Geometry.cvec Lb F x ⟨j.1, by omega⟩)
        let cvec (x : Fin M) : Fin d → Fin q := normalizeVecFin mulT zeroQ oneQ (rawCvec x)
        some ⟨q, p, e, d, addT, mulT, zeroQ, oneQ, cvec⟩
      else none
    else none
  else none

/-- Computable certificate that `S : ProjSpaceData M` is a genuine normalized `PG(d - 1, q)`
(`d ≥ 9`, `M ≤ n`, `M = [d]_q`) whose projective lines match `Lb`. -/
def verifyProjSpaceB (n M : ℕ) (Lb : Fin M → Fin M → Fin M → Bool) (S : ProjSpaceData M) : Bool :=
  decide (9 ≤ S.d) &&
  decide (M ≤ n) &&
  decide (M = qBinom S.q S.d 1) &&
  verifyGenFieldTableB S.q S.p S.e S.addT S.mulT S.zeroQ S.oneQ &&
  (List.finRange M).all (fun x => isNormVecFin S.zeroQ S.oneQ (S.cvec x)) &&
  (List.finRange M).all (fun x => (List.finRange M).all fun y =>
    (x == y) == collinProjFin S.mulT S.zeroQ (S.cvec x) (S.cvec y)) &&
  (List.finRange M).all (fun x => (List.finRange M).all fun y =>
    x == y || (List.finRange M).all fun z =>
      Lb x y z == onLineProjFin S.addT S.mulT S.zeroQ (S.cvec x) (S.cvec y) (S.cvec z))

/-- Point-incidence subsets `B_pts p = {v : Fin n | p ∈ psiTop v}` for `subsetFamilyResolventP`. -/
def f2LBpts {n M : ℕ} (psiTop : Fin n → List (Fin M)) : Fin M → List (Fin n) :=
  fun p => (List.finRange n).filter fun v => decide (p ∈ psiTop v)

/-- Canonical sorted point-set incidence `inc v = canonFinList (psiTop v)`. -/
def f2LInc {n M : ℕ} (psiTop : Fin n → List (Fin M)) : Fin n → List (Fin M) :=
  fun v => canonFinList (psiTop v)

/-- Lift a permutation `g : Perm (Fin M)` along an injective incidence map `inc : Fin n → List (Fin M)`. -/
def f2LLiftPerm? {n M : ℕ} (inc : Fin n → List (Fin M)) (g : Perm (Fin M)) :
    Option (Perm (Fin n)) :=
  let imgs := (List.finRange n).map fun v =>
    let tgt := canonFinList ((inc v).map g)
    (List.finRange n).find? fun w => inc w == tgt
  if imgs.any Option.isNone then none
  else
    let f : Fin n → Fin n := fun v => (imgs.getD v.1 none).getD v
    let okInj := (List.finRange n).all fun u => (List.finRange n).all fun w =>
      u == w || (f u != f w)
    if okInj then some (permOfFun f) else none

/-- Find a primitive element of `(Fin S.q)ˣ` computably (falls back to `S.oneQ` if `S.q ≤ 2`). -/
def findPrimElemFin {M : ℕ} (S : ProjSpaceData M) : Fin S.q :=
  ((List.finRange S.q).find? fun a =>
    a != S.zeroQ &&
      (List.range (S.q - 2)).all fun r => powFinQ S.mulT S.oneQ a (r + 1) != S.oneQ).getD S.oneQ

/-- Find the unique projective point `x : Fin M` represented by a nonzero vector `v : Fin S.d → Fin S.q`. -/
def findPointOfVecFin {M : ℕ} (S : ProjSpaceData M) (v : Fin S.d → Fin S.q) (hM : 0 < M) : Fin M :=
  ((List.finRange M).find? fun x => collinProjFin S.mulT S.zeroQ (S.cvec x) v).getD ⟨0, hM⟩

#assert_computable grassLineB invFinQ negFinQ powFinQ normalizeVecFin isNormVecFin collinProjFin
  onLineProjFin verifyGenFieldTableB buildProjSpaceData? verifyProjSpaceB f2LBpts f2LInc
  f2LLiftPerm? findPrimElemFin findPointOfVecFin

/-! ## 2. Verified finite field and `VerifiedProjGeom` soundness -/

noncomputable section ProjVerifyProofs

/-- Wrapper type carrying a verified computable field table without `Fin` typeclass diamonds. -/
structure ProjFinF (q : ℕ) where
  val : Fin q
deriving DecidableEq

instance {q : ℕ} : Fintype (ProjFinF q) :=
  Fintype.ofEquiv (Fin q) ⟨ProjFinF.mk, ProjFinF.val, fun _ => rfl, fun ⟨_⟩ => rfl⟩

/-- `ProjFinF q` is equivalent to `Fin q`. -/
def projFinFEquiv (q : ℕ) : ProjFinF q ≃ Fin q :=
  ⟨ProjFinF.val, ProjFinF.mk, fun ⟨_⟩ => rfl, fun _ => rfl⟩

theorem card_projFinF (q : ℕ) : Fintype.card (ProjFinF q) = q := by
  rw [Fintype.card_congr (projFinFEquiv q), Fintype.card_fin]

theorem f2L_isPrimeB_iff {p : ℕ} : isPrimeB p = true ↔ p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  rw [Nat.prime_def_lt]
  constructor
  · rintro ⟨hp2, hall⟩
    refine ⟨hp2, fun m hm hdvd => ?_⟩
    have hm0 : m ≠ 0 := by rintro rfl; simp at hdvd; omega
    rcases hall m hm with hlt | hmod
    · omega
    · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
  · rintro ⟨hp2, hdiv⟩
    refine ⟨hp2, fun m hm => ?_⟩
    by_cases hlt : m < 2
    · exact Or.inl hlt
    · right; intro hmod
      have hm1 := hdiv m hm (Nat.dvd_of_mod_eq_zero hmod)
      omega

theorem f2L_isPrimeB_sound {p : ℕ} (h : isPrimeB p = true) : p.Prime :=
  f2L_isPrimeB_iff.1 h

/-- Construct an honest `Field (ProjFinF q)` from `verifyGenFieldTableB = true`. -/
@[instance_reducible]
def fieldOfVerifyGenTable {q p e : ℕ} {addT mulT : Fin q → Fin q → Fin q} {zeroQ oneQ : Fin q}
    (hv : verifyGenFieldTableB q p e addT mulT zeroQ oneQ = true) :
    Field (ProjFinF q) := by
  classical
  simp only [verifyGenFieldTableB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    List.all_eq_true, List.any_eq_true, List.mem_finRange, true_and, true_implies, Bool.or_eq_true,
    beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, h01⟩, hunit⟩, hcomm⟩, hassoc⟩ := hv
  have hneg_spec : ∀ a : Fin q,
      addT a (negFinQ addT zeroQ a) = zeroQ ∧ addT (negFinQ addT zeroQ a) a = zeroQ := fun a => by
    unfold negFinQ
    rcases hfd : (List.finRange q).find? (fun b => addT a b == zeroQ) with _ | b
    · exfalso
      obtain ⟨b, hb1, _⟩ := (hunit a).1.1.1.1.1.2
      have hn := List.find?_eq_none.1 hfd b (List.mem_finRange b)
      simp [hb1] at hn
    · have hs := List.find?_some hfd
      simp only [beq_iff_eq] at hs
      exact ⟨hs, (hcomm b a).1.trans hs⟩
  have hinv_spec : ∀ a : Fin q, a ≠ zeroQ →
      mulT a (invFinQ mulT zeroQ oneQ a) = oneQ ∧ mulT (invFinQ mulT zeroQ oneQ a) a = oneQ := by
    intro a ha
    unfold invFinQ
    have ha' : (a == zeroQ) = false := beq_eq_false_iff_ne.2 ha
    simp only [ha', Bool.false_eq_true, ↓reduceIte]
    rcases hfd : (List.finRange q).find? (fun b => mulT a b == oneQ && mulT b a == oneQ) with _ | b
    · exfalso
      rcases (hunit a).2 with rfl | ⟨b, hb1, hb2⟩
      · exact ha rfl
      · have hn := List.find?_eq_none.1 hfd b (List.mem_finRange b)
        simp [hb1, hb2] at hn
    · have hs := List.find?_some hfd
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      exact hs
  letI : Zero (ProjFinF q) := ⟨⟨zeroQ⟩⟩
  letI : One (ProjFinF q) := ⟨⟨oneQ⟩⟩
  letI : Add (ProjFinF q) := ⟨fun a b => ⟨addT a.1 b.1⟩⟩
  letI : Neg (ProjFinF q) := ⟨fun a => ⟨negFinQ addT zeroQ a.1⟩⟩
  letI : Mul (ProjFinF q) := ⟨fun a b => ⟨mulT a.1 b.1⟩⟩
  letI : Inv (ProjFinF q) := ⟨fun a => ⟨invFinQ mulT zeroQ oneQ a.1⟩⟩
  exact
    { add := (· + ·)
      add_assoc := fun a b c => congrArg ProjFinF.mk (hassoc a.1 b.1 c.1).1.1
      zero := 0
      zero_add := fun a => congrArg ProjFinF.mk (hunit a.1).1.1.1.1.1.1.2
      add_zero := fun a => congrArg ProjFinF.mk (hunit a.1).1.1.1.1.1.1.1
      neg := (- ·)
      neg_add_cancel := fun a => congrArg ProjFinF.mk (hneg_spec a.1).2
      add_comm := fun a b => congrArg ProjFinF.mk (hcomm a.1 b.1).1
      nsmul := nsmulRec
      zsmul := zsmulRec
      mul := (· * ·)
      left_distrib := fun a b c => congrArg ProjFinF.mk (hassoc a.1 b.1 c.1).2
      right_distrib := fun a b c => congrArg ProjFinF.mk (by
        change mulT (addT a.1 b.1) c.1 = addT (mulT a.1 c.1) (mulT b.1 c.1)
        rw [(hcomm (addT a.1 b.1) c.1).2, (hassoc c.1 a.1 b.1).2,
          (hcomm c.1 a.1).2, (hcomm c.1 b.1).2])
      zero_mul := fun a => congrArg ProjFinF.mk (hunit a.1).1.2
      mul_zero := fun a => congrArg ProjFinF.mk (hunit a.1).1.1.2
      mul_assoc := fun a b c => congrArg ProjFinF.mk (hassoc a.1 b.1 c.1).1.2
      one := 1
      one_mul := fun a => congrArg ProjFinF.mk (hunit a.1).1.1.1.2
      mul_one := fun a => congrArg ProjFinF.mk (hunit a.1).1.1.1.1.2
      mul_comm := fun a b => congrArg ProjFinF.mk (hcomm a.1 b.1).2
      inv := Inv.inv
      exists_pair_ne := ⟨⟨zeroQ⟩, ⟨oneQ⟩, fun h => h01 (congrArg ProjFinF.val h)⟩
      mul_inv_cancel := fun a ha =>
        congrArg ProjFinF.mk (hinv_spec a.1 (fun h => ha (congrArg ProjFinF.mk h))).1
      inv_zero := congrArg ProjFinF.mk (by
        change invFinQ mulT zeroQ oneQ zeroQ = zeroQ
        simp [invFinQ])
      nnqsmul := _
      nnqsmul_def := fun _ _ => rfl
      qsmul := _
      qsmul_def := fun _ _ => rfl }

/-- Projective bijection induced by a linear equivalence. -/
private def projMapEquiv {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (e : V₁ ≃ₗ[K] V₂) : ℙ K V₁ ≃ ℙ K V₂ where
  toFun := Projectivization.map e.toLinearMap e.injective
  invFun := Projectivization.map e.symm.toLinearMap e.symm.injective
  left_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    simp [Projectivization.map_mk]
  right_inv p := by
    induction p using Projectivization.ind with | h v hv =>
    simp [Projectivization.map_mk]

private theorem projMapEquiv_isLineIso {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] (e : V₁ ≃ₗ[K] V₂) :
    IsLineIso OnLine OnLine (projMapEquiv e) := by
  intro a b c _
  induction a using Projectivization.ind with | h va ha =>
  induction b using Projectivization.ind with | h vb hb =>
  induction c using Projectivization.ind with | h vc hc =>
  simp only [projMapEquiv, Equiv.coe_fn_mk, Projectivization.map_mk, onLine_mk_iff]
  constructor
  · rintro ⟨s, t, hst⟩
    exact ⟨s, t, by rw [← map_smul, ← map_smul, ← map_add, hst]⟩
  · rintro ⟨s, t, hst⟩
    exact ⟨s, t, e.injective (by rw [map_add, map_smul, map_smul]; exact hst)⟩

private theorem tr_projMapEquiv_eq {K : Type*} [Field K] {d₁ d₂ : ℕ} (hd : d₁ = d₂) :
    let eDim : (Fin d₁ → K) ≃ₗ[K] (Fin d₂ → K) :=
      LinearEquiv.funCongrLeft K K (finCongr hd.symm)
    tr (projMapEquiv eDim) (PSL K (Fin d₁ → K)) = PSL K (Fin d₂ → K) ∧
    tr (projMapEquiv eDim) (PGammaL K (Fin d₁ → K)) = PGammaL K (Fin d₂ → K) := by
  subst hd
  dsimp only
  let e0 : (Fin d₁ → K) ≃ₗ[K] (Fin d₁ → K) := LinearEquiv.funCongrLeft K K (finCongr (rfl : d₁ = d₁))
  have heP : projMapEquiv e0 = Equiv.refl (ℙ K (Fin d₁ → K)) := by
    ext p
    induction p using Projectivization.ind with | h v hv =>
    change Projectivization.map e0.toLinearMap e0.injective (Projectivization.mk K v hv) =
      Projectivization.mk K v hv
    rw [Projectivization.map_mk]
    exact mk_congr _ _ rfl
  change tr (projMapEquiv e0) _ = _ ∧ tr (projMapEquiv e0) _ = _
  rw [heP, tr_refl, tr_refl]
  exact ⟨rfl, rfl⟩

/-- Verified geometric certificate extracted from `verifyProjSpaceB n M Lb S = true`. -/
structure VerifiedProjGeom {M : ℕ} (n : ℕ) (Lb : Fin M → Fin M → Fin M → Bool)
    (S : ProjSpaceData M) where
  hp : Fact S.p.Prime
  he : 1 ≤ S.e
  hd9 : 9 ≤ S.d
  hMn : M ≤ n
  hq : S.p ^ S.e = S.q
  hM_eq : M = qBinom S.q S.d 1
  eK : Fin S.q ≃ GaloisField S.p S.e
  eK_zero : eK S.zeroQ = 0
  eK_one : eK S.oneQ = 1
  eK_add : ∀ a b, eK (S.addT a b) = eK a + eK b
  eK_mul : ∀ a b, eK (S.mulT a b) = eK a * eK b
  hcvec_ne : ∀ x : Fin M, (fun j => eK (S.cvec x j)) ≠ 0
  hcvec_norm : ∀ x : Fin M, ∃ i0 : Fin S.d,
    eK (S.cvec x i0) = 1 ∧ ∀ j : Fin S.d, j.1 < i0.1 → eK (S.cvec x j) = 0
  ι : Fin M ≃ ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)
  hι_mk : ∀ x : Fin M, ι x = Projectivization.mk (GaloisField S.p S.e) (fun j => eK (S.cvec x j)) (hcvec_ne x)
  hiso : IsLineIso (LR Lb) OnLine ι

/-- Shared characterization of `onLineProjFin` via `onLine_mk_iff`. -/
private theorem onLineProjFin_iff_onLine {q d : ℕ} {K : Type*} [Field K]
    {addT mulT : Fin q → Fin q → Fin q} {zeroQ : Fin q}
    (eK : Fin q ≃ K) (_heK_zero : eK zeroQ = 0)
    (heK_add : ∀ a b, eK (addT a b) = eK a + eK b)
    (heK_mul : ∀ a b, eK (mulT a b) = eK a * eK b)
    (hcol_iff : ∀ u v : Fin d → Fin q, (fun j => eK (u j)) ≠ 0 → (fun j => eK (v j)) ≠ 0 →
      (collinProjFin mulT zeroQ u v = true ↔
        ∃ c : Kˣ, (c : K) • (fun j => eK (u j)) = fun j => eK (v j)))
    {ux uy uz : Fin d → Fin q}
    (hux : (fun j => eK (ux j)) ≠ 0) (huy : (fun j => eK (uy j)) ≠ 0) (huz : (fun j => eK (uz j)) ≠ 0)
    (hne : Projectivization.mk K (fun j => eK (ux j)) hux ≠ Projectivization.mk K (fun j => eK (uy j)) huy) :
    onLineProjFin addT mulT zeroQ ux uy uz = true ↔
      OnLine (Projectivization.mk K (fun j => eK (ux j)) hux)
        (Projectivization.mk K (fun j => eK (uy j)) huy)
        (Projectivization.mk K (fun j => eK (uz j)) huz) := by
  let vx : Fin d → K := fun j => eK (ux j)
  let vy : Fin d → K := fun j => eK (uy j)
  let vz : Fin d → K := fun j => eK (uz j)
  have hcomb_ne : ∀ t : Fin q, (fun j => eK (addT (ux j) (mulT t (uy j)))) ≠ 0 := by
    intro t h0
    have hlin : vx + eK t • vy = 0 := funext fun j => by
      have hj := congrFun h0 j
      simpa [vx, vy, heK_add, heK_mul] using hj
    by_cases ht0 : eK t = 0
    · rw [ht0, zero_smul, add_zero] at hlin; exact hux hlin
    · apply hne
      change Projectivization.mk K vx hux = Projectivization.mk K vy huy
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 (-(eK t)) (neg_ne_zero.2 ht0), ?_⟩
      change (-(eK t)) • vy = vx
      rw [neg_smul]
      exact (eq_neg_of_add_eq_zero_left hlin).symm
  simp only [onLineProjFin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and]
  rw [hcol_iff _ _ huz hux, hcol_iff _ _ huz huy, onLine_mk_iff]
  constructor
  · rintro ((⟨c, hc⟩ | ⟨c, hc⟩) | ⟨t, ht⟩)
    · exact ⟨(c⁻¹ : Kˣ), 0, by rw [zero_smul, add_zero, ← hc, ← Units.smul_def, ← Units.smul_def, inv_smul_smul]⟩
    · exact ⟨0, (c⁻¹ : Kˣ), by rw [zero_smul, zero_add, ← hc, ← Units.smul_def, ← Units.smul_def, inv_smul_smul]⟩
    · obtain ⟨c, hc⟩ := (hcol_iff _ _ huz (hcomb_ne t)).1 ht
      have hcomb : (fun j => eK (addT (ux j) (mulT t (uy j)))) = vx + eK t • vy :=
        funext fun j => by simp [vx, vy, heK_add, heK_mul]
      rw [hcomb] at hc
      have hz : vz = (c⁻¹ : Kˣ) • (vx + eK t • vy) := by rw [← hc, ← Units.smul_def, inv_smul_smul]
      exact ⟨(c⁻¹ : Kˣ), (c⁻¹ : Kˣ) * eK t, by
        change ((c⁻¹ : Kˣ) : K) • vx + (((c⁻¹ : Kˣ) : K) * eK t) • vy = vz
        rw [hz, Units.smul_def, smul_add, smul_smul]⟩
  · rintro ⟨a, b, hcomb⟩
    by_cases ha : a = 0
    · left; right
      have hb : b ≠ 0 := fun hb0 => by
        rw [ha, hb0, zero_smul, zero_smul, add_zero] at hcomb
        exact huz hcomb.symm
      refine ⟨Units.mk0 b⁻¹ (inv_ne_zero hb), ?_⟩
      change b⁻¹ • (fun j => eK (uz j)) = fun j => eK (uy j)
      rw [← hcomb, ha, zero_smul, zero_add, inv_smul_smul₀ hb]
    · right
      refine ⟨eK.symm (a⁻¹ * b), (hcol_iff _ _ huz (hcomb_ne _)).2 ?_⟩
      refine ⟨Units.mk0 a⁻¹ (inv_ne_zero ha), funext fun j => ?_⟩
      have hj := congrFun hcomb j
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, heK_add, heK_mul, eK.apply_symm_apply] at hj ⊢
      change a⁻¹ * eK (uz j) = eK (ux j) + a⁻¹ * b * eK (uy j)
      rw [← hj, mul_add, inv_mul_cancel_left₀ ha, mul_assoc]

/-- Soundness of `verifyProjSpaceB`: constructs a genuine `VerifiedProjGeom` certificate. -/
theorem verifyProjSpaceB_geom {n M : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (hv : verifyProjSpaceB n M Lb S = true) : Nonempty (VerifiedProjGeom n Lb S) := by
  classical
  simp only [verifyProjSpaceB, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨⟨⟨⟨hd9, hMn⟩, hM_eq⟩, hft⟩, hnorm⟩, hcol⟩, hline⟩ := hv
  have hft' := hft
  simp only [verifyGenFieldTableB, Bool.and_eq_true, decide_eq_true_eq] at hft'
  have hp_pr : S.p.Prime := f2L_isPrimeB_sound hft'.1.1.1.1.1.1.1
  have : Fact S.p.Prime := ⟨hp_pr⟩
  have he : 1 ≤ S.e := hft'.1.1.1.1.1.1.2
  have hq : S.p ^ S.e = S.q := hft'.1.1.1.1.1.2
  let _ : Field (ProjFinF S.q) := fieldOfVerifyGenTable hft
  let _ : Fintype (GaloisField S.p S.e) := Fintype.ofFinite _
  have hcard_eq : Fintype.card (ProjFinF S.q) = Fintype.card (GaloisField S.p S.e) := by
    rw [card_projFinF, Fintype.card_eq_nat_card, GaloisField.card S.p S.e (by omega), hq]
  let rEquiv : ProjFinF S.q ≃+* GaloisField S.p S.e := FiniteField.ringEquivOfCardEq hcard_eq
  let eK : Fin S.q ≃ GaloisField S.p S.e := (projFinFEquiv S.q).symm.trans rEquiv.toEquiv
  have heK_zero : eK S.zeroQ = 0 := rEquiv.map_zero
  have heK_one : eK S.oneQ = 1 := rEquiv.map_one
  have heK_add : ∀ a b, eK (S.addT a b) = eK a + eK b := fun a b => rEquiv.map_add ⟨a⟩ ⟨b⟩
  have heK_mul : ∀ a b, eK (S.mulT a b) = eK a * eK b := fun a b => rEquiv.map_mul ⟨a⟩ ⟨b⟩
  have heK_eq_zero : ∀ a, eK a = 0 ↔ a = S.zeroQ := fun a => by
    rw [← heK_zero]; exact eK.injective.eq_iff
  -- Normalization and nonvanishing of `cvec`.
  have hnorm_spec : ∀ x : Fin M, ∃ i0 : Fin S.d,
      eK (S.cvec x i0) = 1 ∧ ∀ j : Fin S.d, j.1 < i0.1 → eK (S.cvec x j) = 0 := fun x => by
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hnorm
    have hx := hnorm x
    unfold isNormVecFin at hx
    rcases hfd : (List.finRange S.d).find? (fun i => S.cvec x i != S.zeroQ) with _ | i0
    · rw [hfd] at hx; cases hx
    · rw [hfd, beq_iff_eq] at hx
      refine ⟨i0, by rw [hx, heK_one], fun j hj => ?_⟩
      rw [heK_eq_zero]
      by_contra hne
      have hidx := List.find?_eq_some_iff_getElem.1 hfd
      obtain ⟨_, idx, hidx_lt, hget, hbef⟩ := hidx
      have hi0_eq : idx = i0.1 := by
        have := congrArg Fin.val hget; simpa using this
      have hbef_j := hbef j.1 (by omega)
      simp only [List.getElem_finRange] at hbef_j
      exact hne (by simpa [Fin.eta] using hbef_j)
  have hcvec_ne : ∀ x : Fin M, (fun j => eK (S.cvec x j)) ≠ 0 := fun x h0 => by
    obtain ⟨i0, hi0, _⟩ := hnorm_spec x
    have := congrFun h0 i0
    simp [hi0] at this
  -- Proportionality characterization `collinProjFin`.
  have hcol_iff : ∀ u v : Fin S.d → Fin S.q, (fun j => eK (u j)) ≠ 0 → (fun j => eK (v j)) ≠ 0 →
      (collinProjFin S.mulT S.zeroQ u v = true ↔
        ∃ c : (GaloisField S.p S.e)ˣ, (c : GaloisField S.p S.e) • (fun j => eK (u j)) = fun j => eK (v j)) := by
    intro u v hu hv
    unfold collinProjFin
    rcases hfd : (List.finRange S.d).find? (fun i => u i != S.zeroQ) with _ | i0
    · exfalso; apply hu; funext i
      change eK (u i) = 0
      rw [heK_eq_zero]
      have hn := List.find?_eq_none.1 hfd i (List.mem_finRange i)
      simpa using hn
    · have hi0_ne : eK (u i0) ≠ 0 := by
        have hs := List.find?_some hfd; simp only [bne_iff_ne, ne_eq] at hs
        rwa [ne_eq, heK_eq_zero]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq]
      constructor
      · rintro ⟨hv0, hall⟩
        have hvi0 : eK (v i0) ≠ 0 := by rwa [ne_eq, heK_eq_zero]
        refine ⟨Units.mk0 (eK (v i0) * (eK (u i0))⁻¹) (mul_ne_zero hvi0 (inv_ne_zero hi0_ne)), funext fun j => ?_⟩
        have hj := congrArg eK (hall j)
        rw [heK_mul, heK_mul] at hj
        change (eK (v i0) * (eK (u i0))⁻¹) * eK (u j) = eK (v j)
        have h1 : eK (u i0) * ((eK (v i0) * (eK (u i0))⁻¹) * eK (u j)) = eK (u i0) * eK (v j) := by
          calc eK (u i0) * ((eK (v i0) * (eK (u i0))⁻¹) * eK (u j))
              = (eK (u i0) * (eK (u i0))⁻¹) * (eK (v i0) * eK (u j)) := by ring
            _ = eK (v i0) * eK (u j) := by rw [mul_inv_cancel₀ hi0_ne, one_mul]
            _ = eK (u i0) * eK (v j) := hj
        exact mul_left_cancel₀ hi0_ne h1
      · rintro ⟨c, hc⟩
        have hvi0 : eK (v i0) = (c : GaloisField S.p S.e) * eK (u i0) := (congrFun hc i0).symm
        refine ⟨fun h0 => mul_ne_zero c.ne_zero hi0_ne (by rw [← hvi0, h0, heK_zero]), fun j => eK.injective ?_⟩
        rw [heK_mul, heK_mul, hvi0, ← congrFun hc j]
        change (c : GaloisField S.p S.e) * eK (u i0) * eK (u j) = eK (u i0) * ((c : GaloisField S.p S.e) * eK (u j))
        ring
  -- Build bijection `ι : Fin M ≃ ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)`.
  let toP : Fin M → ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e) := fun x =>
    Projectivization.mk (GaloisField S.p S.e) (fun j => eK (S.cvec x j)) (hcvec_ne x)
  have htoP_inj : Function.Injective toP := fun x y hxy => by
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff _ _ _ _ _).1 hxy
    have hct : collinProjFin S.mulT S.zeroQ (S.cvec x) (S.cvec y) = true :=
      (hcol_iff _ _ (hcvec_ne x) (hcvec_ne y)).2 ⟨c⁻¹, by rw [← hc, ← Units.smul_def, inv_smul_smul]⟩
    simp only [List.all_eq_true, List.mem_finRange, true_implies] at hcol
    have heq := hcol x y
    rw [hct] at heq
    exact beq_iff_eq.1 heq
  let _ : Fintype (ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) := Fintype.ofFinite _
  have hcard_PG : Fintype.card (Fin M) = Fintype.card (ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, card_PG_eq_qBinom_one,
      GaloisField.card S.p S.e (by omega), hq]
    exact hM_eq
  let ι : Fin M ≃ ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e) :=
    Equiv.ofBijective toP ((Fintype.bijective_iff_injective_and_card toP).2 ⟨htoP_inj, hcard_PG⟩)
  -- `IsLineIso (LR Lb) OnLine ι`.
  have hiso : IsLineIso (LR Lb) OnLine ι := by
    intro x y z hxy
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq] at hline
    have hlb : Lb x y z = onLineProjFin S.addT S.mulT S.zeroQ (S.cvec x) (S.cvec y) (S.cvec z) :=
      (hline x y).resolve_left hxy z
    rw [LR, hlb]
    exact onLineProjFin_iff_onLine eK heK_zero heK_add heK_mul hcol_iff
      (hcvec_ne x) (hcvec_ne y) (hcvec_ne z) (ι.injective.ne hxy)
  exact ⟨⟨⟨hp_pr⟩, he, hd9, hMn, hq, hM_eq, eK, heK_zero, heK_one, heK_add, heK_mul,
    hcvec_ne, hnorm_spec, ι, fun _ => rfl, hiso⟩⟩

/-- From `VerifiedProjGeom`, `Geometry.transvList` and `Geometry.gensA` generate exact
`tr ι.symm PSL` and `tr ι.symm PGammaL` (without needing `Core.setOrbP`). -/
theorem projGeom_gens_eq {n M : ℕ} [NeZero M] {Lb : Fin M → Fin M → Fin M → Bool}
    {S : ProjSpaceData M} (G : VerifiedProjGeom n Lb S) :
    have : Fact S.p.Prime := G.hp
    let F := Geometry.gFrame Lb (S.d - 3)
    genGroup (Geometry.transvList Lb F) =
      tr G.ι.symm (PSL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) ∧
    genGroup (Geometry.gensA Lb F) =
      tr G.ι.symm (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) := by
  classical
  have : Fact S.p.Prime := G.hp
  have hd_eq : S.d - 3 + 3 = S.d := by have := G.hd9; omega
  let eDim : (Fin (S.d - 3 + 3) → GaloisField S.p S.e) ≃ₗ[GaloisField S.p S.e]
      (Fin S.d → GaloisField S.p S.e) := LinearEquiv.funCongrLeft _ _ (finCongr hd_eq.symm)
  let eP : ℙ (GaloisField S.p S.e) (Fin (S.d - 3 + 3) → GaloisField S.p S.e) ≃
      ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e) := projMapEquiv eDim
  let ψ : Fin M ≃ ℙ (GaloisField S.p S.e) (Fin (S.d - 3 + 3) → GaloisField S.p S.e) :=
    G.ι.trans eP.symm
  have hψ : IsLineIso (LR Lb) OnLine ψ := G.hiso.trans (projMapEquiv_isLineIso eDim).symm
  obtain ⟨σ, ι', D, hS', hA'⟩ := Geometry.exists_pdata (F := Geometry.gFrame Lb (S.d - 3)) ψ hψ
    (Geometry.isFrame_greedy Lb hψ) (Geometry.thirdPts_yfC Lb hψ)
  have h1 := Geometry.genGroup_transvList D
  have h2 := Geometry.genGroup_gensA D S.p
  rw [hS'] at h1; rw [hA'] at h2
  obtain ⟨htrP, htrG⟩ := tr_projMapEquiv_eq (K := GaloisField S.p S.e) hd_eq
  have hψ_symm : ψ.symm = eP.trans G.ι.symm := rfl
  have htr_PSL : tr ψ.symm (PSL (GaloisField S.p S.e) (Fin (S.d - 3 + 3) → GaloisField S.p S.e)) =
      tr G.ι.symm (PSL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) := by
    rw [hψ_symm, ← tr_trans, htrP]
  have htr_PG : tr ψ.symm (PGammaL (GaloisField S.p S.e) (Fin (S.d - 3 + 3) → GaloisField S.p S.e)) =
      tr G.ι.symm (PGammaL (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) := by
    rw [hψ_symm, ← tr_trans, htrG]
  exact ⟨h1.trans htr_PSL, h2.trans htr_PG⟩

/-! ## 3. Completeness of `buildProjSpaceData?` and `verifyProjSpaceB` -/

/-- On any genuine `PG(d - 1, GaloisField p e)` (`9 ≤ d`, `M ≤ n`) with `IsLineIso (LR Lb) OnLine ψ`,
`buildProjSpaceData? (p ^ e) d Lb` succeeds and passes `verifyProjSpaceB`. -/
theorem buildProjSpaceData?_complete {n M p e d : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (hMn : M ≤ n) {Lb : Fin M → Fin M → Fin M → Bool}
    (ψ : Fin M ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hψ : IsLineIso (LR Lb) OnLine ψ) :
    ∃ S : ProjSpaceData M,
      buildProjSpaceData? (p ^ e) d Lb = some S ∧ verifyProjSpaceB n M Lb S = true := by
  classical
  let K := GaloisField p e
  let q := p ^ e
  have hp : p.Prime := Fact.out
  have hq : Nat.card K = q := GaloisField.card p e (by omega)
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hM_eq : M = qBinom q d 1 := by
    have := Nat.card_congr ψ
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_PG_eq_qBinom_one, hq] at this
    exact this
  have hM0 : M ≠ 0 := by
    have : 0 < M := by rw [hM_eq]; exact qBinom_pos (by omega) (by omega)
    omega
  have : NeZero M := ⟨hM0⟩
  have hd_eq : d - 3 + 3 = d := by omega
  let eDim : (Fin (d - 3 + 3) → K) ≃ₗ[K] (Fin d → K) := LinearEquiv.funCongrLeft _ _ (finCongr hd_eq.symm)
  let eP : ℙ K (Fin (d - 3 + 3) → K) ≃ ℙ K (Fin d → K) := projMapEquiv eDim
  let ψ' : Fin M ≃ ℙ K (Fin (d - 3 + 3) → K) := ψ.trans eP.symm
  have hψ' : IsLineIso (LR Lb) OnLine ψ' := hψ.trans (projMapEquiv_isLineIso eDim).symm
  let kfr := d - 3
  let F := Geometry.gFrame Lb kfr
  have hfr : IsFrame (LR Lb) F.e F.u := Geometry.isFrame_greedy Lb hψ'
  have hyf : ThirdPts (LR Lb) F.e F.yf := Geometry.thirdPts_yfC Lb hψ'
  obtain ⟨σ, hσ⟩ := Geometry.exists_tableIso ψ' hψ' hfr (RingEquiv.refl K)
  obtain ⟨ρ, g, hvec, hbase, hzero, hone, hinj, hclosed⟩ :=
    Geometry.coordMap_data ψ' hψ' hfr hyf hσ
  let ι' : Fin M ≃ ℙ K (Fin (kfr + 3) → K) :=
    (ψ'.trans (Geometry.projPerm g).symm).trans (Geometry.pmap ρ (kfr + 3))
  have D : PData Lb F σ ι' := by
    refine ⟨?_, ?_, ?_, ?_, hzero, ?_, hone, ?_, hinj, ?_, ?_⟩
    · intro x i
      have := hbase x i
      rwa [← Geometry.coordWithC_eq Lb] at this
    · intro a b ha hb
      have := hclosed a b ha hb
      rwa [← Geometry.vsAddC_eq, ← Geometry.vsMulC_eq] at this
    · intro a b ha hb
      have := hσ.add a b ha hb
      rwa [← Geometry.vsAddC_eq] at this
    · intro a b ha hb
      have := hσ.mul a b ha hb
      rwa [← Geometry.vsMulC_eq] at this
    · exact ⟨Geometry.onJ_left _ _, Geometry.eg_ne hfr⟩
    · have h := hfr.unit (Geometry.i1 kfr) (Geometry.i01 kfr).symm
      exact ⟨h.1, h.2.2⟩
    · intro c
      obtain ⟨z, hz, hzc⟩ := hσ.bij.surjOn (Set.mem_univ c)
      exact ⟨z, hz, hzc⟩
    · intro x
      obtain ⟨c, hc, hv, hmk⟩ := hvec x
      have hv' : Geometry.sv σ (Geometry.cvec Lb F x) = Geometry.vmap ρ (kfr + 3) c := by
        funext i
        have := congrFun hv i
        simpa [Geometry.sv, Geometry.cvec, Geometry.coordWithC_eq] using this
      have hne : Geometry.sv σ (Geometry.cvec Lb F x) ≠ 0 := by
        rw [hv']; exact Geometry.vmap_ne_zero ρ _ hc
      refine ⟨hne, ?_⟩
      show Geometry.pmap ρ (kfr + 3) ((ψ'.trans (Geometry.projPerm g).symm) x) = _
      rw [← hmk, Geometry.pmap_mk]
      exact mk_congr _ _ hv'.symm
  have hι'_iso : IsLineIso (LR Lb) OnLine ι' :=
    (hψ'.trans (Geometry.isLineIso_projPerm g).symm).trans (Geometry.isLineIso_pmap ρ (kfr + 3))
  let baseL := Geometry.baseList Lb F
  have hbase_nd : baseL.Nodup := (List.nodup_finRange M).filter _
  -- `σ` gives a bijection `Fin baseL.length ≃ K`, hence `baseL.length = q`.
  have hσ_bij : Function.Bijective (fun i : Fin baseL.length => σ (baseL.get i)) := by
    constructor
    · intro i j hij
      have hiB : OnBase (LR Lb) F.e (baseL.get i) := (Geometry.mem_baseList Lb F).1 (List.get_mem _ i)
      have hjB : OnBase (LR Lb) F.e (baseL.get j) := (Geometry.mem_baseList Lb F).1 (List.get_mem _ j)
      have hget : baseL.get i = baseL.get j := D.inj _ _ hiB hjB hij
      exact (List.nodup_iff_injective_get.1 hbase_nd) hget
    · intro c
      obtain ⟨s, hsB, hsc⟩ := D.surj c
      have hsm : s ∈ baseL := (Geometry.mem_baseList Lb F).2 hsB
      obtain ⟨i, hi⟩ := List.mem_iff_get.1 hsm
      exact ⟨i, by dsimp only; rw [hi, hsc]⟩
  have hlen : baseL.length = q := by
    have := Nat.card_congr (Equiv.ofBijective _ hσ_bij)
    rw [Nat.card_eq_fintype_card, Fintype.card_fin, hq] at this
    exact this
  have hminFac : q.minFac = p := by
    have hpe : (p ^ e).minFac = p := by
      have hp1 : p ^ e ≠ 1 := by
        have := hp.one_lt; exact Nat.ne_of_gt (lt_of_lt_of_le this (Nat.le_self_pow (by omega) p))
      have hdvd : (p ^ e).minFac ∣ p ^ e := Nat.minFac_dvd (p ^ e)
      have hpr : (p ^ e).minFac.Prime := Nat.minFac_prime hp1
      have hdvd_p : (p ^ e).minFac ∣ p := hpr.dvd_of_dvd_pow hdvd
      exact (hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hpr.ne_one
    exact hpe
  have hlog : Nat.log p q = e := Nat.log_pow hp.one_lt e
  -- Build `S` matching `buildProjSpaceData? q d Lb`.
  let idxOfBase : Fin M → Fin q := fun z =>
    match baseL.findIdx? (fun w => w == z) with
    | some idx => if h : idx < q then ⟨idx, h⟩ else ⟨0, by omega⟩
    | none => ⟨0, by omega⟩
  let ptOfBase : Fin q → Fin M := fun c => baseL.get (finCongr hlen.symm c)
  have hidx_pt : ∀ c : Fin q, idxOfBase (ptOfBase c) = c := fun c => by
    have hfi : baseL.findIdx? (fun w => w == ptOfBase c) = some c.1 := by
      rw [List.findIdx?_eq_some_iff_getElem]
      refine ⟨by omega, by simp [ptOfBase], fun j hj => ?_⟩
      rw [beq_iff_eq]
      intro heq
      have hinj := List.nodup_iff_injective_getElem.1 hbase_nd
      have hjc : j = c.1 := congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨c.1, by omega⟩) (by simpa [ptOfBase] using heq))
      omega
    simp only [idxOfBase, hfi, c.2, ↓reduceDIte]
  have hpt_idx : ∀ z : Fin M, OnBase (LR Lb) F.e z → ptOfBase (idxOfBase z) = z := fun z hz => by
    have hmem : z ∈ baseL := (Geometry.mem_baseList Lb F).2 hz
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
    have h1 : z = ptOfBase (finCongr hlen i) := by
      change z = baseL.get ((finCongr hlen.symm) ((finCongr hlen) i))
      rw [← hi]; congr 1
    rw [h1, hidx_pt]
  let eK : Fin q ≃ K := (finCongr hlen.symm).trans (Equiv.ofBijective _ hσ_bij)
  have heK_def : ∀ c : Fin q, eK c = σ (ptOfBase c) := fun _ => rfl
  have heK_idx : ∀ z : Fin M, OnBase (LR Lb) F.e z → eK (idxOfBase z) = σ z := fun z hz => by
    rw [heK_def, hpt_idx z hz]
  let zeroQ := idxOfBase (Geometry.zeroP F)
  let oneQ := idxOfBase (Geometry.oneP F)
  let addT := fun a b : Fin q => idxOfBase (Geometry.addP Lb F (ptOfBase a) (ptOfBase b))
  let mulT := fun a b : Fin q => idxOfBase (Geometry.mulP Lb F (ptOfBase a) (ptOfBase b))
  let rawCvec := fun (x : Fin M) (j : Fin d) => idxOfBase (Geometry.cvec Lb F x ⟨j.1, by omega⟩)
  let cvec := fun x : Fin M => normalizeVecFin mulT zeroQ oneQ (rawCvec x)
  let S : ProjSpaceData M := ⟨q, p, e, d, addT, mulT, zeroQ, oneQ, cvec⟩
  have hbuild : buildProjSpaceData? q d Lb = some S := by
    unfold buildProjSpaceData?
    simp only [hM0, ↓reduceDIte, hd9, hq2, hlen, hminFac, hlog, S, addT, mulT, zeroQ, oneQ, cvec,
      rawCvec, idxOfBase, ptOfBase, kfr, F, baseL]
  have hptB : ∀ c : Fin q, OnBase (LR Lb) F.e (ptOfBase c) := fun c =>
    (Geometry.mem_baseList Lb F).1 (List.get_mem _ _)
  have heK_zero : eK zeroQ = 0 := (heK_idx _ D.zeroB).trans D.zero
  have heK_one : eK oneQ = 1 := (heK_idx _ D.oneB).trans D.one
  have heK_add : ∀ a b, eK (addT a b) = eK a + eK b := fun a b =>
    (heK_idx _ (D.closed _ _ (hptB a) (hptB b)).1).trans (D.add _ _ (hptB a) (hptB b))
  have heK_mul : ∀ a b, eK (mulT a b) = eK a * eK b := fun a b =>
    (heK_idx _ (D.closed _ _ (hptB a) (hptB b)).2).trans (D.mul _ _ (hptB a) (hptB b))
  have hft_ok : verifyGenFieldTableB q p e addT mulT zeroQ oneQ = true := by
    have hpe_q : p ^ e = q := rfl
    simp only [verifyGenFieldTableB, f2L_isPrimeB_iff.2 hp, he, hpe_q, hq2, decide_true,
      Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.any_eq_true, List.mem_finRange,
      true_and, true_implies, Bool.or_eq_true, beq_iff_eq]
    refine ⟨⟨⟨fun h => zero_ne_one (by rw [← heK_zero, ← heK_one, h]), fun a => ?_⟩,
      fun a b => ⟨eK.injective (by rw [heK_add, heK_add, add_comm]),
        eK.injective (by rw [heK_mul, heK_mul, mul_comm])⟩⟩,
      fun a b c => ⟨⟨eK.injective (by simp [heK_add, add_assoc]),
        eK.injective (by simp [heK_mul, mul_assoc])⟩,
        eK.injective (by simp [heK_add, heK_mul, mul_add])⟩⟩
    refine ⟨⟨⟨⟨⟨⟨⟨eK.injective (by rw [heK_add, heK_zero, add_zero]),
        eK.injective (by rw [heK_add, heK_zero, zero_add])⟩,
        ⟨eK.symm (-eK a), eK.injective (by simp [heK_add, heK_zero]),
          eK.injective (by simp [heK_add, heK_zero])⟩⟩,
        eK.injective (by rw [heK_mul, heK_one, mul_one])⟩,
        eK.injective (by rw [heK_mul, heK_one, one_mul])⟩,
        eK.injective (by rw [heK_mul, heK_zero, mul_zero])⟩,
        eK.injective (by rw [heK_mul, heK_zero, zero_mul])⟩, ?_⟩
    rcases eq_or_ne a zeroQ with rfl | ha
    · exact Or.inl rfl
    · right
      have ha0 : eK a ≠ 0 := fun h => ha (eK.injective (h.trans heK_zero.symm))
      exact ⟨eK.symm (eK a)⁻¹, eK.injective (by simp [heK_mul, heK_one, mul_inv_cancel₀ ha0]),
        eK.injective (by simp [heK_mul, heK_one, inv_mul_cancel₀ ha0])⟩
  -- Check `invFinQ` matches `Inv.inv` under `eK`, and `cvec x` is proportional to `rawCvec x` & normalized.
  have hinv_eK : ∀ a : Fin q, a ≠ zeroQ → eK (invFinQ mulT zeroQ oneQ a) = (eK a)⁻¹ := by
    intro a ha
    have ha0 : eK a ≠ 0 := fun h => ha (eK.injective (h.trans heK_zero.symm))
    unfold invFinQ
    simp only [beq_eq_false_iff_ne.2 ha, Bool.false_eq_true, ↓reduceIte]
    rcases hfd : (List.finRange q).find? (fun b => mulT a b == oneQ && mulT b a == oneQ) with _ | b
    · exfalso
      have hn := List.find?_eq_none.1 hfd (eK.symm (eK a)⁻¹) (List.mem_finRange _)
      have h1 : mulT a (eK.symm (eK a)⁻¹) = oneQ := eK.injective (by simp [heK_mul, heK_one, mul_inv_cancel₀ ha0])
      have h2 : mulT (eK.symm (eK a)⁻¹) a = oneQ := eK.injective (by simp [heK_mul, heK_one, inv_mul_cancel₀ ha0])
      simp [h1, h2] at hn
    · have hs := List.find?_some hfd
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      have hmul : eK a * eK b = 1 := by rw [← heK_mul, hs.1, heK_one]
      simp only [Option.getD_some]
      exact eq_inv_of_mul_eq_one_right hmul
  have hraw_eq : ∀ (x : Fin M) (j : Fin d), eK (rawCvec x j) = σ (Geometry.cvec Lb F x ⟨j.1, by omega⟩) :=
    fun x j => heK_idx _ (D.base x ⟨j.1, by omega⟩)
  have hraw_ne : ∀ x : Fin M, (fun j => eK (rawCvec x j)) ≠ 0 := fun x h0 => by
    obtain ⟨hc, _⟩ := D.coord x
    apply hc; funext i
    have := congrFun h0 ⟨i.1, by omega⟩
    simpa [hraw_eq, Geometry.sv] using this
  have hcvec_norm_scale : ∀ x : Fin M, isNormVecFin zeroQ oneQ (cvec x) = true ∧
      ∃ c : Kˣ, (fun j => eK (cvec x j)) = (c : K) • (fun j => eK (rawCvec x j)) := fun x => by
    rcases hfd : (List.finRange d).find? (fun i => rawCvec x i != zeroQ) with _ | i0
    · exfalso; apply hraw_ne x; funext i
      have hn := List.find?_eq_none.1 hfd i (List.mem_finRange i)
      simp only [bne_iff_ne, ne_eq, not_not] at hn
      change eK (rawCvec x i) = 0
      rw [hn, heK_zero]
    · have hi0_ne : rawCvec x i0 ≠ zeroQ := by
        have hs := List.find?_some hfd; simpa using hs
      have hi0_eK : eK (rawCvec x i0) ≠ 0 := fun h => hi0_ne (eK.injective (h.trans heK_zero.symm))
      have hcvec_def : cvec x = fun j => mulT (invFinQ mulT zeroQ oneQ (rawCvec x i0)) (rawCvec x j) := by
        simp [cvec, normalizeVecFin, hfd]
      have hsc : ∀ j : Fin d, eK (cvec x j) = (eK (rawCvec x i0))⁻¹ * eK (rawCvec x j) := fun j => by
        rw [hcvec_def, heK_mul, hinv_eK _ hi0_ne]
      have hnz_iff : ∀ j : Fin d, (cvec x j != zeroQ) = (rawCvec x j != zeroQ) := fun j => by
        rw [Bool.eq_iff_iff]; simp only [bne_iff_ne, ne_eq]
        constructor <;> intro h hj
        · apply h; apply eK.injective; rw [hsc j, hj, heK_zero, mul_zero]
        · apply h; apply eK.injective
          have h0 : (eK (rawCvec x i0))⁻¹ * eK (rawCvec x j) = 0 := by rw [← hsc j, hj, heK_zero]
          exact ((mul_eq_zero.1 h0).resolve_left (inv_ne_zero hi0_eK)).trans heK_zero.symm
      have hfd' : (List.finRange d).find? (fun i => cvec x i != zeroQ) = some i0 := by
        simpa [hnz_iff] using hfd
      refine ⟨?_, Units.mk0 (eK (rawCvec x i0))⁻¹ (inv_ne_zero hi0_eK), funext hsc⟩
      simp only [isNormVecFin, hfd', beq_iff_eq]
      exact eK.injective (by rw [hsc i0, inv_mul_cancel₀ hi0_eK, heK_one])
  -- Check `collinProjFin` and `onLineProjFin` via `D.coord` and `ι'`.
  have hcol_iff : ∀ u v : Fin d → Fin q, (fun j => eK (u j)) ≠ 0 → (fun j => eK (v j)) ≠ 0 →
      (collinProjFin mulT zeroQ u v = true ↔
        ∃ c : Kˣ, (c : K) • (fun j => eK (u j)) = fun j => eK (v j)) := by
    intro u v hu hv
    unfold collinProjFin
    rcases hfd : (List.finRange d).find? (fun i => u i != zeroQ) with _ | i0
    · exfalso; apply hu; funext i
      have hn := List.find?_eq_none.1 hfd i (List.mem_finRange i)
      simp only [bne_iff_ne, ne_eq, not_not] at hn
      change eK (u i) = 0
      rw [hn, heK_zero]
    · have hi0_ne : eK (u i0) ≠ 0 := by
        have hs := List.find?_some hfd; simp only [bne_iff_ne, ne_eq] at hs
        exact fun h => hs (eK.injective (h.trans heK_zero.symm))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq]
      constructor
      · rintro ⟨hv0, hall⟩
        have hvi0 : eK (v i0) ≠ 0 := fun h => hv0 (eK.injective (h.trans heK_zero.symm))
        refine ⟨Units.mk0 (eK (v i0) * (eK (u i0))⁻¹) (mul_ne_zero hvi0 (inv_ne_zero hi0_ne)), funext fun j => ?_⟩
        have hj := congrArg eK (hall j)
        rw [heK_mul, heK_mul] at hj
        change (eK (v i0) * (eK (u i0))⁻¹) * eK (u j) = eK (v j)
        exact mul_left_cancel₀ hi0_ne (by
          calc eK (u i0) * ((eK (v i0) * (eK (u i0))⁻¹) * eK (u j))
              = (eK (u i0) * (eK (u i0))⁻¹) * (eK (v i0) * eK (u j)) := by ring
            _ = eK (v i0) * eK (u j) := by rw [mul_inv_cancel₀ hi0_ne, one_mul]
            _ = eK (u i0) * eK (v j) := hj)
      · rintro ⟨c, hc⟩
        have hvi0 : eK (v i0) = (c : K) * eK (u i0) := (congrFun hc i0).symm
        refine ⟨fun h0 => mul_ne_zero c.ne_zero hi0_ne (by rw [← hvi0, h0, heK_zero]), fun j => eK.injective ?_⟩
        rw [heK_mul, heK_mul, hvi0, ← congrFun hc j]
        change (c : K) * eK (u i0) * eK (u j) = eK (u i0) * ((c : K) * eK (u j))
        ring
  have hcvec_ne : ∀ x : Fin M, (fun j => eK (cvec x j)) ≠ 0 := fun x h0 => by
    obtain ⟨_, c, hc⟩ := hcvec_norm_scale x
    rw [hc] at h0
    exact hraw_ne x ((smul_eq_zero.1 h0).resolve_left c.ne_zero)
  have hmk_eq : ∀ x : Fin M,
      Projectivization.mk K (fun j => eK (cvec x j)) (hcvec_ne x) = eP (ι' x) := fun x => by
    obtain ⟨hc, hιx⟩ := D.coord x
    obtain ⟨_, c, hsc⟩ := hcvec_norm_scale x
    rw [hιx]
    change Projectivization.mk K (fun j => eK (cvec x j)) (hcvec_ne x) =
      Projectivization.map eDim.toLinearMap eDim.injective
        (Projectivization.mk K (Geometry.sv σ (Geometry.cvec Lb F x)) hc)
    rw [Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨c, ?_⟩
    funext j
    have h1 := congrFun hsc j
    simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, hraw_eq] at h1 ⊢
    exact h1.symm
  refine ⟨S, hbuild, ?_⟩
  have hMn_dec : decide (M ≤ n) = true := decide_eq_true hMn
  have hMeq_dec : decide (M = qBinom q d 1) = true := decide_eq_true hM_eq
  simp only [verifyProjSpaceB, S, hd9, hMn_dec, hMeq_dec, hft_ok, decide_true, Bool.and_eq_true,
    List.all_eq_true, List.mem_finRange, true_and, true_implies]
  refine ⟨⟨fun x => (hcvec_norm_scale x).1, fun x y => ?_⟩, fun x y => ?_⟩
  · rw [beq_iff_eq, Bool.eq_iff_iff, beq_iff_eq, hcol_iff _ _ (hcvec_ne x) (hcvec_ne y)]
    constructor
    · rintro rfl; exact ⟨1, by simp⟩
    · rintro ⟨c, hc⟩
      have hmk : Projectivization.mk K (fun j => eK (cvec x j)) (hcvec_ne x) =
          Projectivization.mk K (fun j => eK (cvec y j)) (hcvec_ne y) :=
        (Projectivization.mk_eq_mk_iff _ _ _ _ _).2 ⟨c⁻¹, by rw [← hc, ← Units.smul_def, inv_smul_smul]⟩
      rw [hmk_eq x, hmk_eq y] at hmk
      exact ι'.injective (eP.injective hmk)
  · simp only [Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange, true_implies]
    by_cases hxy : x = y
    · exact Or.inl hxy
    · right; intro z
      have hlb_iff : Lb x y z = true ↔ OnLine (eP (ι' x)) (eP (ι' y)) (eP (ι' z)) := by
        change LR Lb x y z ↔ OnLine (eP (ι' x)) (eP (ι' y)) (eP (ι' z))
        rw [hι'_iso x y z hxy, ← projMapEquiv_isLineIso eDim (ι' x) (ι' y) (ι' z) (ι'.injective.ne hxy)]
      have honline_iff : onLineProjFin addT mulT zeroQ (cvec x) (cvec y) (cvec z) = true ↔
          OnLine (eP (ι' x)) (eP (ι' y)) (eP (ι' z)) := by
        rw [← hmk_eq x, ← hmk_eq y, ← hmk_eq z]
        exact onLineProjFin_iff_onLine eK heK_zero heK_add heK_mul hcol_iff
          (hcvec_ne x) (hcvec_ne y) (hcvec_ne z)
          (by rw [hmk_eq x, hmk_eq y]; exact eP.injective.ne (ι'.injective.ne hxy))
      rw [Bool.eq_iff_iff, hlb_iff, honline_iff]

/-! ## 4. Specifications of `findPrimElemFin`, `findPointOfVecFin`, and `liftPermViaInc?` -/

theorem powFinQ_spec {n M : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (a : Fin S.q) (r : ℕ) :
    G.eK (powFinQ S.mulT S.oneQ a r) = G.eK a ^ r := by
  induction r with
  | zero => simpa [powFinQ] using G.eK_one
  | succ r ih =>
    simp only [powFinQ, G.eK_mul, ih, pow_succ]

/-- `findPrimElemFin S` returns a multiplicative generator of `(GaloisField S.p S.e)ˣ`. -/
theorem findPrimElemFin_spec {n M : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) :
    let g0 := G.eK (findPrimElemFin S)
    ∃ hg0 : g0 ≠ 0, orderOf (Units.mk0 g0 hg0) = S.q - 1 := by
  classical
  have : Fact S.p.Prime := G.hp
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = S.q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Fintype.card Kˣ = S.q - 1 := by rw [Fintype.card_units, hcardK]
  have hq2 : 2 ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    rw [← G.hq]; exact le_trans hp2 (Nat.le_self_pow (by have := G.he; omega) S.p)
  -- `Kˣ` is cyclic so there exists a primitive element of order `S.q - 1`.
  obtain ⟨u0, hu0⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hu0_ord : orderOf u0 = S.q - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu0, Nat.card_eq_fintype_card, hcardU]
  let a0 : Fin S.q := G.eK.symm (u0 : K)
  have ha0_pred : (a0 != S.zeroQ &&
      (List.range (S.q - 2)).all fun r => powFinQ S.mulT S.oneQ a0 (r + 1) != S.oneQ) = true := by
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range]
    refine ⟨fun h => u0.ne_zero (by have := congrArg G.eK h; simp [a0, G.eK_zero] at this),
      fun r hr heq => ?_⟩
    have hpow : (u0 : K) ^ (r + 1) = 1 := by
      have := congrArg G.eK heq
      rw [powFinQ_spec G, G.eK.apply_symm_apply, G.eK_one] at this
      exact this
    have hu_pow : u0 ^ (r + 1) = 1 := Units.ext (by simpa using hpow)
    have hdvd : orderOf u0 ∣ r + 1 := orderOf_dvd_of_pow_eq_one hu_pow
    rw [hu0_ord] at hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  unfold findPrimElemFin
  rcases hfd : (List.finRange S.q).find? (fun a => a != S.zeroQ &&
      (List.range (S.q - 2)).all fun r => powFinQ S.mulT S.oneQ a (r + 1) != S.oneQ) with _ | a
  · exfalso
    have hn := List.find?_eq_none.1 hfd a0 (List.mem_finRange a0)
    simp [ha0_pred] at hn
  · have hs := List.find?_some hfd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_range] at hs
    have ha_ne : G.eK a ≠ 0 := fun h0 => hs.1 (G.eK.injective (h0.trans G.eK_zero.symm))
    refine ⟨ha_ne, ?_⟩
    have hdvd : orderOf (Units.mk0 (G.eK a) ha_ne) ∣ S.q - 1 := by
      rw [← hcardU]; exact orderOf_dvd_card
    have hpos : 0 < orderOf (Units.mk0 (G.eK a) ha_ne) := orderOf_pos _
    have hle : orderOf (Units.mk0 (G.eK a) ha_ne) ≤ S.q - 1 := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    have hlt : orderOf (Units.mk0 (G.eK a) ha_ne) < S.q - 1 := lt_of_le_of_ne hle hne
    let r := orderOf (Units.mk0 (G.eK a) ha_ne) - 1
    have hr : r < S.q - 2 := by omega
    have h1 : (Units.mk0 (G.eK a) ha_ne) ^ (r + 1) = 1 := by
      rw [show r + 1 = orderOf (Units.mk0 (G.eK a) ha_ne) by omega]; exact pow_orderOf_eq_one _
    have h2 : G.eK a ^ (r + 1) = 1 := congrArg Units.val h1
    apply hs.2 r hr
    exact G.eK.injective (by rw [powFinQ_spec G, h2, G.eK_one])

/-- `findPointOfVecFin S v hM` returns the unique `x : Fin M` with `G.ι x = [eK ∘ v]`. -/
theorem findPointOfVecFin_spec {n M : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (v : Fin S.d → Fin S.q)
    (hv : (fun j => G.eK (v j)) ≠ 0) (hM : 0 < M) :
    G.ι (findPointOfVecFin S v hM) = Projectivization.mk _ (fun j => G.eK (v j)) hv := by
  classical
  have : Fact S.p.Prime := G.hp
  let x0 : Fin M := G.ι.symm (Projectivization.mk _ (fun j => G.eK (v j)) hv)
  have hcol_iff : ∀ u w : Fin S.d → Fin S.q,
      (fun j => G.eK (u j)) ≠ 0 → (fun j => G.eK (w j)) ≠ 0 →
      (collinProjFin S.mulT S.zeroQ u w = true ↔
        ∃ c : (GaloisField S.p S.e)ˣ, (c : GaloisField S.p S.e) • (fun j => G.eK (u j)) =
          fun j => G.eK (w j)) := by
    intro u w hu hw
    unfold collinProjFin
    rcases hfd : (List.finRange S.d).find? (fun i => u i != S.zeroQ) with _ | i0
    · exfalso; apply hu; funext i
      have hn := List.find?_eq_none.1 hfd i (List.mem_finRange i)
      simp only [bne_iff_ne, ne_eq, not_not] at hn
      change G.eK (u i) = 0
      rw [hn, G.eK_zero]
    · have hi0_ne : G.eK (u i0) ≠ 0 := by
        have hs := List.find?_some hfd; simp only [bne_iff_ne, ne_eq] at hs
        exact fun h => hs (G.eK.injective (h.trans G.eK_zero.symm))
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
        true_implies, beq_iff_eq]
      constructor
      · rintro ⟨hw0, hall⟩
        have hwi0 : G.eK (w i0) ≠ 0 := fun h => hw0 (G.eK.injective (h.trans G.eK_zero.symm))
        refine ⟨Units.mk0 (G.eK (w i0) * (G.eK (u i0))⁻¹) (mul_ne_zero hwi0 (inv_ne_zero hi0_ne)),
          funext fun j => ?_⟩
        have hj := congrArg G.eK (hall j)
        rw [G.eK_mul, G.eK_mul] at hj
        change (G.eK (w i0) * (G.eK (u i0))⁻¹) * G.eK (u j) = G.eK (w j)
        exact mul_left_cancel₀ hi0_ne (by
          calc G.eK (u i0) * ((G.eK (w i0) * (G.eK (u i0))⁻¹) * G.eK (u j))
              = (G.eK (u i0) * (G.eK (u i0))⁻¹) * (G.eK (w i0) * G.eK (u j)) := by ring
            _ = G.eK (w i0) * G.eK (u j) := by rw [mul_inv_cancel₀ hi0_ne, one_mul]
            _ = G.eK (u i0) * G.eK (w j) := hj)
      · rintro ⟨c, hc⟩
        have hwi0 : G.eK (w i0) = (c : GaloisField S.p S.e) * G.eK (u i0) := (congrFun hc i0).symm
        refine ⟨fun h0 => mul_ne_zero c.ne_zero hi0_ne (by rw [← hwi0, h0, G.eK_zero]),
          fun j => G.eK.injective ?_⟩
        rw [G.eK_mul, G.eK_mul, hwi0, ← congrFun hc j]
        change (c : GaloisField S.p S.e) * G.eK (u i0) * G.eK (u j) =
          G.eK (u i0) * ((c : GaloisField S.p S.e) * G.eK (u j))
        ring
  have hx0_col : collinProjFin S.mulT S.zeroQ (S.cvec x0) v = true := by
    rw [hcol_iff _ _ (G.hcvec_ne x0) hv]
    have hmk : Projectivization.mk (GaloisField S.p S.e) (fun j => G.eK (S.cvec x0 j)) (G.hcvec_ne x0) =
        Projectivization.mk (GaloisField S.p S.e) (fun j => G.eK (v j)) hv := by
      rw [← G.hι_mk x0]; exact G.ι.apply_symm_apply _
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff (GaloisField S.p S.e) _ _ (G.hcvec_ne x0) hv).1 hmk
    exact ⟨c⁻¹, by rw [← hc, ← Units.smul_def, inv_smul_smul]⟩
  unfold findPointOfVecFin
  rcases hfd : (List.finRange M).find? (fun x => collinProjFin S.mulT S.zeroQ (S.cvec x) v) with _ | x
  · exfalso
    have hn := List.find?_eq_none.1 hfd x0 (List.mem_finRange x0)
    simp [hx0_col] at hn
  · have hs := List.find?_some hfd
    obtain ⟨c, hc⟩ := (hcol_iff _ _ (G.hcvec_ne x) hv).1 hs
    simp only [Option.getD_some]
    rw [G.hι_mk x]
    exact (Projectivization.mk_eq_mk_iff _ _ _ (G.hcvec_ne x) hv).2 ⟨c⁻¹, by rw [← hc, ← Units.smul_def, inv_smul_smul]⟩

/-- Specification of `f2LLiftPerm?`:
1. Soundness: if `f2LLiftPerm? inc g = some σ`, then `inc (σ v) = canonFinList ((inc v).map g)`
   for every `v : Fin n`.
2. Completeness: if `inc` is injective and `σ : Perm (Fin n)` satisfies
   `∀ v, inc (σ v) = canonFinList ((inc v).map g)`, then `f2LLiftPerm? inc g = some σ`. -/
theorem f2LLiftPerm?_sound {n M : ℕ} {inc : Fin n → List (Fin M)} {g : Perm (Fin M)}
    {σ : Perm (Fin n)} (h : f2LLiftPerm? inc g = some σ) :
    ∀ v : Fin n, inc (σ v) = canonFinList ((inc v).map g) := by
  unfold f2LLiftPerm? at h
  dsimp only at h
  split_ifs at h with hnone hok
  injection h with hσ
  subst hσ
  have hnot_none : ∀ v : Fin n,
      ((List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)).isSome := fun v => by
    have hmem : ((List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)) ∈
        (List.finRange n).map (fun v => (List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)) :=
      List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩
    by_contra hns
    have hisN : ((List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)).isNone = true := by
      cases hopt : ((List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)) <;> simp_all
    exact hnone (List.any_eq_true.2 ⟨_, hmem, hisN⟩)
  let imgs := (List.finRange n).map fun v =>
    (List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)
  let f : Fin n → Fin n := fun v => (imgs.getD v.1 none).getD v
  have hf_inj : Function.Injective f := fun u w huw => by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq] at hok
    exact (hok u w).resolve_right (not_not.2 huw)
  intro v
  rw [permOfFun_apply hf_inj v]
  have hget : imgs.getD v.1 none =
      (List.finRange n).find? (fun w => inc w == canonFinList ((inc v).map g)) := by
    have hlt : v.1 < imgs.length := by simp [imgs]
    rw [List.getD_eq_getElem _ _ hlt]
    simp [imgs]
  rcases hopt : (List.finRange n).find? (fun w => inc w == canonFinList ((inc v).map g)) with _ | w0
  · exfalso; have := hnot_none v; simp [hopt] at this
  · have hfv : f v = w0 := by dsimp only [f]; rw [hget, hopt]; rfl
    rw [hfv]
    exact beq_iff_eq.1 (List.find?_some (p := fun w => inc w == canonFinList ((inc v).map g)) hopt)

theorem f2LLiftPerm?_complete {n M : ℕ} {inc : Fin n → List (Fin M)} (hinj : Function.Injective inc)
    {g : Perm (Fin M)} {σ : Perm (Fin n)}
    (hact : ∀ v : Fin n, inc (σ v) = canonFinList ((inc v).map g)) :
    f2LLiftPerm? inc g = some σ := by
  have hfind : ∀ v : Fin n,
      (List.finRange n).find? (fun w => inc w == canonFinList ((inc v).map g)) = some (σ v) := fun v => by
    rcases hfd : (List.finRange n).find? (fun w => inc w == canonFinList ((inc v).map g)) with _ | w0
    · exfalso
      have hn := List.find?_eq_none.1 hfd (σ v) (List.mem_finRange _)
      simp [hact v] at hn
    · congr 1
      exact hinj ((beq_iff_eq.1 (List.find?_some (p := fun w => inc w == canonFinList ((inc v).map g)) hfd)).trans (hact v).symm)
  unfold f2LLiftPerm?
  dsimp only
  have hnone : ((List.finRange n).map fun v =>
      (List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)).any Option.isNone = false := by
    rw [Bool.eq_false_iff]; intro h
    rw [List.any_eq_true] at h
    obtain ⟨opt, hmem, hisN⟩ := h
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hmem
    simp [hfind v] at hisN
  simp only [hnone, Bool.false_eq_true, ↓reduceIte]
  let imgs := (List.finRange n).map fun v =>
    (List.finRange n).find? fun w => inc w == canonFinList ((inc v).map g)
  let f : Fin n → Fin n := fun v => (imgs.getD v.1 none).getD v
  have hf_eq : f = σ := funext fun v => by
    have hlt : v.1 < imgs.length := by simp [imgs]
    have hget : imgs.getD v.1 none = some (σ v) := by
      rw [List.getD_eq_getElem _ _ hlt]; simp [imgs, hfind v]
    dsimp only [f]; rw [hget]; rfl
  have hok : ((List.finRange n).all fun u => (List.finRange n).all fun w =>
      u == w || (f u != f w)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq, bne_iff_ne, ne_eq, hf_eq]
    intro u w
    by_cases h : u = w
    · exact Or.inl h
    · exact Or.inr fun heq => h (σ.injective heq)
  change (if ((List.finRange n).all fun u => (List.finRange n).all fun w =>
      u == w || (f u != f w)) then some (permOfFun f) else none) = some σ
  simp only [hok, ↓reduceIte]
  congr 1
  ext v
  have hf_inj : Function.Injective f := hf_eq ▸ σ.injective
  change (permOfFun f v).1 = (σ v).1
  rw [permOfFun_apply hf_inj v, hf_eq]

end ProjVerifyProofs

end GaloisGroups.E2E.Primitive

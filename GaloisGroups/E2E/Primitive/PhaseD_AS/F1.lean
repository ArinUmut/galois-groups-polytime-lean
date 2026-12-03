import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.FrontEnd
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers

/-!
# Family `F1`: Primitive partition actions of `A_m` and `S_m` (`Theorem P`, QRH-free)

Implements `f1BranchP` and proves `f1BranchP_isASBranchQRHFreeAlg`:

1. Fall back to `Core.landauLabP f a (f.natDegree ^ 8)` for small-order instances.
2. Run `Lemma B` at `t = 3, r = 1` (`Core.tupleOrbP f a 3`, `PolyTools.tupleOrbitalGraphsP`,
   `PolyTools.graphComponentsP`, `PolyTools.lemmaBResolventsP`) and test the quotient with
   `Core.giantP` (`m = parts.length ≥ 8`).
3. Recover the `G`-equivariant `(Fin n × Fin m × Fin m)` orbit partition via `Core.labResP` and
   `factorOrbitsOfP` on `E_triple c (r, j₁, j₂) = var r + c * E_B j₁ + c^2 * E_B j₂`.
4. Verify an equivalence relation `rel` of type `(a^b)` (`a ≥ 3, b ≥ 2`), injectivity of
   `r ↦ rel r`, and exact permutation closure under `giantGens m isSym`, then induce
   `giantGens m isSym` back to `Fin n`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry

/-! ## 1. `IsF1PartitionAS` predicate and elementary combinatorics -/

/-- An equipartition of `Fin m` into `b` disjoint blocks of size `a`. -/
def IsEquipartition {m : ℕ} (a b : ℕ) (P : Finset (Finset (Fin m))) : Prop :=
  P.card = b ∧ (∀ B ∈ P, B.card = a) ∧
    (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧ P.sup id = Finset.univ

/-- The type of `(a^b)`-equipartitions of `Fin m`. -/
abbrev Equipartition (a b m : ℕ) : Type :=
  {P : Finset (Finset (Fin m)) // IsEquipartition a b P}

/-- Action of `Perm (Fin m)` on `Equipartition a b m`. -/
def partAct {a b m : ℕ} (σ : Perm (Fin m)) (P : Equipartition a b m) : Equipartition a b m :=
  ⟨P.1.image (Finset.map σ.toEmbedding), by
    obtain ⟨hcard, hsz, hdisj, hsup⟩ := P.2
    have himgInj : Function.Injective (Finset.map σ.toEmbedding) := by
      intro B₁ B₂ h
      exact Finset.map_injective σ.toEmbedding h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ himgInj, hcard]
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hB'
      rw [Finset.card_map, hsz B hB]
    · intro B₁' hB₁' B₂' hB₂' hne
      obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.1 hB₁'
      obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.1 hB₂'
      have hne12 : B₁ ≠ B₂ := fun h => hne (by rw [h])
      exact (Finset.disjoint_map (f := σ.toEmbedding)).2 (hdisj B₁ hB₁ B₂ hB₂ hne12)
    · ext x
      simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, iff_true]
      have hx : σ⁻¹ x ∈ P.1.sup id := by rw [hsup]; exact Finset.mem_univ _
      obtain ⟨B, hB, hxB⟩ := Finset.mem_sup.1 hx
      refine ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩, Finset.mem_map.2 ⟨σ⁻¹ x, hxB, by simp⟩⟩⟩

private theorem finset_map_perm_comp {m : ℕ} (σ₁ σ₂ : Perm (Fin m)) (B : Finset (Fin m)) :
    (B.map σ₁.toEmbedding).map σ₂.toEmbedding = B.map (σ₂ * σ₁).toEmbedding := by
  rw [Finset.map_map]
  rfl

private theorem finset_map_perm_one {m : ℕ} (B : Finset (Fin m)) :
    B.map (1 : Perm (Fin m)).toEmbedding = B := by
  ext x
  simp only [Finset.mem_map, Equiv.coe_toEmbedding, Perm.coe_one, id_eq, exists_eq_right]

/-- Group homomorphism `Perm (Fin m) →* Perm (Equipartition a b m)`. -/
def partActHom (a b m : ℕ) : Perm (Fin m) →* Perm (Equipartition a b m) where
  toFun σ :=
    { toFun := partAct σ
      invFun := partAct σ⁻¹
      left_inv := fun P => by
        ext B
        simp only [partAct, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
          rw [finset_map_perm_comp, inv_mul_cancel, finset_map_perm_one]
          exact hB₀
        · intro hB
          refine ⟨B.map σ.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
          rw [finset_map_perm_comp, inv_mul_cancel, finset_map_perm_one]
      right_inv := fun P => by
        ext B
        simp only [partAct, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
          rw [finset_map_perm_comp, mul_inv_cancel, finset_map_perm_one]
          exact hB₀
        · intro hB
          refine ⟨B.map σ⁻¹.toEmbedding, ⟨B, hB, rfl⟩, ?_⟩
          rw [finset_map_perm_comp, mul_inv_cancel, finset_map_perm_one] }
  map_one' := by
    apply Equiv.ext; intro P; apply Subtype.ext
    change (partAct 1 P).1 = P.1
    ext B
    simp only [partAct, Finset.mem_image]
    constructor
    · rintro ⟨B₀, hB₀, rfl⟩; rwa [finset_map_perm_one]
    · intro hB; exact ⟨B, hB, finset_map_perm_one B⟩
  map_mul' σ₁ σ₂ := by
    apply Equiv.ext; intro P; apply Subtype.ext
    change (partAct (σ₁ * σ₂) P).1 = (partAct σ₁ (partAct σ₂ P)).1
    ext B
    simp only [partAct, Finset.mem_image]
    constructor
    · rintro ⟨B₀, hB₀, rfl⟩
      refine ⟨B₀.map σ₂.toEmbedding, ⟨B₀, hB₀, rfl⟩, ?_⟩
      rw [finset_map_perm_comp]
    · rintro ⟨_, ⟨B₀, hB₀, rfl⟩, rfl⟩
      refine ⟨B₀, hB₀, ?_⟩
      rw [finset_map_perm_comp]

/-- Family `F1`: `G` is `A_m` or `S_m` (`m = a * b ≥ 8`, `a ≥ 3`, `b ≥ 2`) acting on `(a^b)`-partitions
of `[m]`. -/
def IsF1PartitionAS {n : ℕ} (G : Subgroup (Perm (Fin n))) : Prop :=
  ∃ (a b : ℕ) (e : Fin n ≃ Equipartition a b (a * b)),
    3 ≤ a ∧ 2 ≤ b ∧ 8 ≤ a * b ∧
    let G' := G.map (permCongrHom e).toMonoidHom
    (alternatingGroup (Fin (a * b))).map (partActHom a b (a * b)) ≤ G' ∧
      G' ≤ (partActHom a b (a * b)).range

/-! ## 2. Computable `F1` branch (`f1BranchP`) -/

/-- Map `(r, j₁, j₂) : Fin n × Fin m × Fin m` to `Fin (n * m * m)`. -/
def tripleIdx {n m : ℕ} (r : Fin n) (j₁ j₂ : Fin m) : Fin (n * m * m) :=
  ⟨r.1 * (m * m) + j₁.1 * m + j₂.1, by
    have h1 : j₁.1 * m + j₂.1 < m * m := by
      have hm1 : j₁.1 + 1 ≤ m := j₁.2
      nlinarith [j₂.2]
    have hr1 : r.1 + 1 ≤ n := r.2
    have hbound : (r.1 + 1) * (m * m) ≤ n * (m * m) := Nat.mul_le_mul_right _ hr1
    rw [Nat.mul_assoc]
    nlinarith⟩

/-- Unpack `k : Fin (n * m * m)` into `(r, j₁, j₂)`. -/
def idxToTriple (n m : ℕ) (k : Fin (n * m * m)) : Fin n × Fin m × Fin m :=
  let mm := m * m
  have hk : k.1 < n * m * m := k.2
  have hmm : 0 < mm := by
    by_contra h0
    have hmm0 : mm = 0 := by omega
    have hk' : k.1 < n * mm := by rwa [show n * mm = n * m * m by ring]
    rw [hmm0, Nat.mul_zero] at hk'
    omega
  have hm : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    simp [mm, hm0] at hmm
  let r : ℕ := k.1 / mm
  let rem : ℕ := k.1 % mm
  let j₁ : ℕ := rem / m
  let j₂ : ℕ := rem % m
  (⟨r, Nat.div_lt_of_lt_mul (by
      calc k.1 < n * m * m := hk
        _ = mm * n := by ring)⟩,
   ⟨j₁, Nat.div_lt_of_lt_mul (Nat.mod_lt k.1 hmm)⟩,
   ⟨j₂, Nat.mod_lt rem hm⟩)

/-- Expression tree `X_r + c * B_{j₁} + c^2 * B_{j₂}` on `Fin n`. -/
def tripleE (n : ℕ) (parts : List (List (Fin 3 ↪ Fin n))) (c₀ : ℕ) (c₁ : ℤ) (c : ℕ)
    (k : Fin (n * parts.length * parts.length)) : SExpr n :=
  let t := idxToTriple n parts.length k
  let e1 := blockSymE n 3 c₀ c₁ (parts.get t.2.1)
  let e2 := blockSymE n 3 c₀ c₁ (parts.get t.2.2)
  .add (.var t.1) (.add (.mul (.const (c : ℤ)) e1) (.mul (.const ((c * c : ℕ) : ℤ)) e2))

/-- Compiled SLP for `tripleE`. -/
def tripleSLP (n : ℕ) (parts : List (List (Fin 3 ↪ Fin n))) (c₀ : ℕ) (c₁ : ℤ) (c : ℕ)
    (k : Fin (n * parts.length * parts.length)) : SLP n :=
  (tripleE n parts c₀ c₁ c k).toSLP

/-- Search `c = 1, ..., k` for a separating `Core.labResP` on `Fin (n * m * m)`.

Uncharged local steps: constructing `tripleSLP` (`O(m^2 n · |O_orb|)` gates per `c`) and matching
`Option`. -/
def tripleLoopP (f : ℤ[X]) (a : List (ℚ × ℚ)) (parts : List (List (Fin 3 ↪ Fin f.natDegree)))
    (c₀ : ℕ) (c₁ : ℤ) : ℕ → GProg (Option (ℤ[X] × List (ℚ × ℚ)))
  | 0 => pure none
  | c + 1 => do
    let N := f.natDegree * parts.length * parts.length
    let res ← Core.labResP f a N (tripleSLP f.natDegree parts c₀ c₁ (c + 1))
    match res with
    | some hb => pure (some hb)
    | none => tripleLoopP f a parts c₀ c₁ c

/-- Extract connected components of `Γ` as sublists of `O_orb`. -/
def liftComps {n N : ℕ} (O_orb : List (Fin 3 ↪ Fin n)) (comps : List (List (Fin N))) :
    List (List (Fin 3 ↪ Fin n)) :=
  comps.map fun blk => blk.filterMap fun idx =>
    if h : idx.1 < O_orb.length then some (O_orb.get ⟨idx.1, h⟩) else none

/-- Check that `parts` is a valid non-empty, nodup, pairwise-disjoint cover of `O_orb` of size `8 ≤ m ≤ n`. -/
def validBlockPartsB {n : ℕ} (O_orb : List (Fin 3 ↪ Fin n))
    (parts : List (List (Fin 3 ↪ Fin n))) : Bool :=
  let m := parts.length
  O_orb.Nodup && decide (8 ≤ m) && decide (m ≤ n) &&
  parts.all (fun B => !B.isEmpty && B.Nodup && B.all (fun ω => decide (ω ∈ O_orb))) &&
  O_orb.all (fun ω => parts.any (fun B => decide (ω ∈ B))) &&
  (List.finRange m).all fun i => (List.finRange m).all fun j =>
    i == j || (parts.get i).all fun ω => !(decide (ω ∈ parts.get j))

/-- Canonical equivalence classes of a Boolean relation `rel : Fin m → Fin m → Bool`. -/
def canonClasses {m : ℕ} (rel : Fin m → Fin m → Bool) : List (List (Fin m)) :=
  let raw := (List.finRange m).map fun x => (List.finRange m).filter fun y => rel x y
  (raw.eraseDups).mergeSort fun A B =>
    match A.head?, B.head? with
    | some a, some b => decide (a.1 ≤ b.1)
    | _, _ => true

/-- Check that `rel` is an equivalence relation on `Fin m` with `b ≥ 2` equal classes of size `a ≥ 3`. -/
def isEquivPartitionAB {m : ℕ} (rel : Fin m → Fin m → Bool) (a b : ℕ) : Bool :=
  let refl := (List.finRange m).all fun x => rel x x
  let symm := (List.finRange m).all fun x => (List.finRange m).all fun y =>
    !(rel x y) || rel y x
  let trans := (List.finRange m).all fun x => (List.finRange m).all fun y =>
    (List.finRange m).all fun z => !(rel x y && rel y z) || rel x z
  let cls := canonClasses rel
  refl && symm && trans && (cls.length == b) && cls.all fun B => B.length == a

/-- Find `r' : Fin n` whose equivalence relation matches `rel r` pushed forward by `g`. -/
def pushClassTarget? {n m : ℕ} (rel : Fin n → Fin m → Fin m → Bool)
    (g : Perm (Fin m)) (r : Fin n) : Option (Fin n) :=
  (List.finRange n).find? fun r' =>
    (List.finRange m).all fun j₁ => (List.finRange m).all fun j₂ =>
      rel r' (g j₁) (g j₂) == rel r j₁ j₂

/-- Verify `O₁ : List (Fin (n * m * m))` gives an `(a^b)`-partition system closed under `giantGens m isSym`,
and return the induced generators on `Fin n`. -/
def verifyF1Orbit (n m : ℕ) (isSym : Bool) (O₁ : List (Fin (n * m * m))) :
    Option (List (Perm (Fin n))) :=
  if hm : 8 ≤ m ∧ m ≤ n then
    let hn : 0 < n := Nat.lt_of_lt_of_le (by omega) hm.2
    let rel : Fin n → Fin m → Fin m → Bool := fun r j₁ j₂ =>
      (j₁ == j₂) || decide (tripleIdx r j₁ j₂ ∈ O₁)
    let cls0 := canonClasses (rel ⟨0, hn⟩)
    let b := cls0.length
    let a := (cls0.headD []).length
    if !(decide (3 ≤ a) && decide (2 ≤ b) && decide (a * b = m)) then none
    else
      let allPart := (List.finRange n).all fun r => isEquivPartitionAB (rel r) a b
      let injPart := ((List.finRange n).map fun r => canonClasses (rel r)).Nodup
      if !allPart || !injPart then none
      else
        let gensM := giantGens m isSym
        let pushed := gensM.map fun g =>
          let imgs := (List.finRange n).map (pushClassTarget? rel g)
          if imgs.any Option.isNone then none
          else
            let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
            if ((List.finRange n).map f).Nodup then some (permOfFun f) else none
        if pushed.any Option.isNone then none
        else some (pushed.filterMap id)
  else none

/-- Try a candidate `t = 3` orbit `O_orb` and orbital graph `Γ` for `F1` (`Theorem P`).

Uncharged local steps: `liftComps`, `validBlockPartsB`, checking `verifyF1Orbit` across orbits of
`factorOrbitsOfP` (`O(|orbs| · n^2 · m^3)` list operations). -/
def tryF1GraphP (f : ℤ[X]) (a : List (ℚ × ℚ)) (O_orb : List (Fin 3 ↪ Fin f.natDegree))
    (Γ : GraphData) : GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let comps ← graphComponentsP Γ
  let parts := liftComps O_orb comps
  if !validBlockPartsB O_orb parts then pure none
  else
    let resB ← lemmaBResolventsP f a 3 O_orb parts
    match resB with
    | none => pure none
    | some (c₀, c₁, hPi, bPi) =>
      let facs ← Core.factorQP hPi
      if facs.length != 1 then pure none
      else
      let gt ← Core.giantP hPi bPi
      if !gt.1 then pure none
      else
        let m := parts.length
        let N := f.natDegree * m * m
        let res3 ← tripleLoopP f a parts c₀ c₁ (2 * N * N + 1)
        match res3 with
        | none => pure none
        | some (H₃, b₃) =>
          let orbs3 ← factorOrbitsOfP N H₃ b₃
          let offDiag := orbs3.filter fun blk =>
            blk.any fun idx =>
              let t := idxToTriple f.natDegree m idx
              t.1.1 == 0 && t.2.1 != t.2.2
          stepsP (offDiag.length * (f.natDegree ^ 2 * m ^ 3 + 1) + 1)
          pure (offDiag.findSome? (verifyF1Orbit f.natDegree m gt.2))

/-- Try a candidate `t = 3` orbit `O_orb` for `F1`.

Uncharged local steps: those of `tupleOrbitalGraphsP` and `tryF1GraphP`. -/
def tryF1OrbitP (f : ℤ[X]) (a : List (ℚ × ℚ)) (O_orb : List (Fin 3 ↪ Fin f.natDegree)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let Gs ← tupleOrbitalGraphsP f a 3 (by decide) O_orb
  firstSomeM (tryF1GraphP f a O_orb) Gs

/-- **QRH-free `F1` primitive partition branch (`Theorem P`)**.

Uncharged local steps:
* `f.natDegree ^ 8` (`3` squarings);
* filtering `orbs3` to `O_orb.Nodup ∧ 8 ≤ O_orb.length ≤ n^3` (`O(|orbs3| · |O_orb|)` comparisons);
* `firstSomeM` pattern-matching across candidates and the uncharged work listed in `tryF1OrbitP`. -/
def f1BranchP : BranchProg := fun f a => do
  let o8 ← Core.landauLabP f a (f.natDegree ^ 8)
  match o8 with
  | some gens => pure (some gens)
  | none =>
    let orbs3 ← Core.tupleOrbP f a 3
    let cands := orbs3.filter fun O_orb =>
      O_orb.Nodup && decide (8 ≤ O_orb.length) && decide (O_orb.length ≤ f.natDegree ^ 3)
    firstSomeM (tryF1OrbitP f a) cands
/-! ## 3. Soundness of `f1BranchP` -/

noncomputable section F1Proofs

theorem tripleIdx_idxToTriple {n m : ℕ} (k : Fin (n * m * m)) :
    tripleIdx (idxToTriple n m k).1 (idxToTriple n m k).2.1 (idxToTriple n m k).2.2 = k := by
  ext
  simp only [tripleIdx, idxToTriple]
  have h1 : (k.1 % (m * m)) / m * m + (k.1 % (m * m)) % m = k.1 % (m * m) := by
    rw [mul_comm]; exact Nat.div_add_mod _ m
  have h2 : k.1 / (m * m) * (m * m) + k.1 % (m * m) = k.1 := by
    rw [mul_comm]; exact Nat.div_add_mod _ (m * m)
  omega

theorem idxToTriple_tripleIdx {n m : ℕ} (r : Fin n) (j₁ j₂ : Fin m) :
    idxToTriple n m (tripleIdx r j₁ j₂) = (r, j₁, j₂) := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) j₁.2
  have hmm : 0 < m * m := Nat.mul_pos hm hm
  have hrem : j₁.1 * m + j₂.1 < m * m := by
    have hj1 : j₁.1 + 1 ≤ m := j₁.2
    nlinarith [j₂.2]
  have hdiv : (r.1 * (m * m) + (j₁.1 * m + j₂.1)) / (m * m) = r.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hmm, Nat.div_eq_of_lt hrem, zero_add]
  have hmod : (r.1 * (m * m) + (j₁.1 * m + j₂.1)) % (m * m) = j₁.1 * m + j₂.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hrem]
  have hjdiv : (j₁.1 * m + j₂.1) / m = j₁.1 := by
    rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j₂.2, zero_add]
  have hjmod : (j₁.1 * m + j₂.1) % m = j₂.1 := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₂.2]
  ext <;> simp [idxToTriple, tripleIdx, add_assoc, hdiv, hmod, hjdiv, hjmod]

theorem slpVal_tripleSLP {f : ℤ[X]} (ℓ : Labelling f)
    (parts : List (List (Fin 3 ↪ Fin f.natDegree))) (c₀ : ℕ) (c₁ : ℤ) (c : ℕ)
    (k : Fin (f.natDegree * parts.length * parts.length)) :
    slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c k) =
      (ℓ (idxToTriple f.natDegree parts.length k).1 : ℂ) +
      (c : ℂ) * slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁
        (parts.get (idxToTriple f.natDegree parts.length k).2.1)) +
      ((c * c : ℕ) : ℂ) * slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁
        (parts.get (idxToTriple f.natDegree parts.length k).2.2)) := by
  simp only [tripleSLP, tripleE, slpVal, SExpr.eval_toSLP, SExpr.eval, Int.cast_natCast]
  simp only [blockSymSLP, SExpr.eval_toSLP]
  ring

theorem relabel_tripleSLP_eval {f : ℤ[X]} (ℓ : Labelling f)
    (parts : List (List (Fin 3 ↪ Fin f.natDegree))) (c₀ : ℕ) (c₁ : ℤ) (c : ℕ)
    (k : Fin (f.natDegree * parts.length * parts.length)) (π : Perm (Fin f.natDegree)) :
    slpVal ℓ ((tripleSLP f.natDegree parts c₀ c₁ c k).relabel π) =
      (ℓ (π (idxToTriple f.natDegree parts.length k).1) : ℂ) +
      (c : ℂ) * slpVal ℓ ((blockSymSLP f.natDegree 3 c₀ c₁
        (parts.get (idxToTriple f.natDegree parts.length k).2.1)).relabel π) +
      ((c * c : ℕ) : ℂ) * slpVal ℓ ((blockSymSLP f.natDegree 3 c₀ c₁
        (parts.get (idxToTriple f.natDegree parts.length k).2.2)).relabel π) := by
  rw [slpVal_relabel, tripleSLP, SExpr.eval_toSLP]
  simp only [tripleE, SExpr.eval, Int.cast_natCast, slpVal, SLP.eval_relabel, Function.comp_def]
  simp only [blockSymSLP, SExpr.eval_toSLP]
  ring

/-- Equality `GalLab H (labelOfProd hv hH) = range φ_Pi` for `PolyTools.lemmaBResolventsP`. -/
theorem lemmaBResolventsP_galois_eq {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) {t : ℕ}
    {O_orb : List (Fin t ↪ Fin f.natDegree)} {parts : List (List (Fin t ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ))
    {c₀ : ℕ} {c₁ : ℤ} {H : ℤ[X]} {b : List (ℚ × ℚ)}
    (hres : (lemmaBResolventsP f a t O_orb parts).run O = some (c₀, c₁, H, b)) :
    let E : Fin parts.length → SLP f.natDegree := fun i =>
      blockSymSLP f.natDegree t c₀ c₁ (parts.get i)
    ∃ (hv : Function.Injective (fun i => slpVal ℓ (E i)))
      (hH : H.map (Int.castRingHom ℂ) = ∏ i, (X - C (slpVal ℓ (E i)))),
      H.Monic ∧ (fQ H).Separable ∧ H.natDegree = parts.length ∧
      LabelledBy (fQ H) b (labelOfProd hv hH) ∧
      ∀ σ : Perm (Fin H.natDegree),
        σ ∈ GalLab H (labelOfProd hv hH) ↔
          ∃ π, ∃ (hπ : π ∈ GalLab f ℓ),
            σ = Equiv.permCongr (finCongr (natDegree_of_prod hH)).symm
              (permOnTupleBlocks hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ)
                (hsys.2.2.2.2 π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ))) := by
  intro E
  obtain ⟨hv, hH, hHm, hHs, hHdeg, _, hLab⟩ := lemmaBResolventsP_sound hO hg hsys hres
  refine ⟨hv, hH, hHm, hHs, hHdeg, hLab, fun σ => ?_⟩
  let τ : GalLab f ℓ →* Perm (Fin parts.length) :=
    { toFun := fun g => permOnTupleBlocks hsys.1 hsys.2.2.2.1 g.1 (hsys.2.2.2.2 g.1 g.2)
        (hsys.2.2.2.2 g.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g.2))
      map_one' := by
        apply Equiv.ext; intro i
        obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
        have hmem := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 1 (hsys.2.2.2.2 1 (GalLab f ℓ).one_mem)
          (hsys.2.2.2.2 1⁻¹ (GalLab f ℓ).one_mem) i ω₀).2 ⟨ω₀, hω₀, by ext; rfl⟩
        by_contra hne
        exact hsys.2.2.2.1 _ i hne ω₀ hmem hω₀
      map_mul' := fun g₁ g₂ => by
        apply Equiv.ext; intro i
        obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
        have h2 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₂.1 (hsys.2.2.2.2 g₂.1 g₂.2)
          (hsys.2.2.2.2 g₂.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₂.2)) i
          (ω₀.trans g₂.1.toEmbedding)).2 ⟨ω₀, hω₀, rfl⟩
        have h1 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₁.1 (hsys.2.2.2.2 g₁.1 g₁.2)
          (hsys.2.2.2.2 g₁.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₁.2)) _
          ((ω₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding)).2 ⟨_, h2, rfl⟩
        have h12 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 (g₁.1 * g₂.1)
          (hsys.2.2.2.2 (g₁.1 * g₂.1) ((GalLab f ℓ).mul_mem g₁.2 g₂.2))
          (hsys.2.2.2.2 (g₁.1 * g₂.1)⁻¹ (Subgroup.inv_mem (GalLab f ℓ) ((GalLab f ℓ).mul_mem g₁.2 g₂.2)))
          i (ω₀.trans (g₁.1 * g₂.1).toEmbedding)).2 ⟨ω₀, hω₀, rfl⟩
        have heq : (ω₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding =
            ω₀.trans (g₁.1 * g₂.1).toEmbedding := by
          ext a; rfl
        rw [heq] at h1
        by_contra hne
        exact hsys.2.2.2.1 _ _ hne _ h12 h1 }
  let L := rootField (fQ f) ℂ
  have hirr : Irreducible (fQ f) := irreducible_map_rat hg.1.isPrimitive hg.2.1
  have hsep : (fQ f).Separable := hirr.separable
  haveI : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  haveI : FiniteDimensional ℚ L := finiteDimensional_adjoin_rootSet (fQ f) (IsAlgClosed.splits _)
  haveI : IsGalois ℚ L := isGalois_adjoin_rootSet (fQ f) hsep (IsAlgClosed.splits _)
  let toGalLab : Gal(L/ℚ) →* GalLab f ℓ :=
    { toFun := fun g => ⟨permOfAut (fQ f) ℂ ℓ g, permOfAut_mem (fQ f) ℂ ℓ g⟩
      map_one' := by
        apply Subtype.ext; apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext
        rw [coe_permOfAut]; rfl
      map_mul' := fun σ₁ σ₂ => by
        apply Subtype.ext; apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext
        rw [coe_permOfAut, AlgEquiv.mul_apply, Subgroup.coe_mul, Perm.mul_apply, coe_permOfAut]
        congr 1; congr 1; apply Subtype.ext; rw [coe_permOfAut] }
  let act : Gal(L/ℚ) →* Perm (Fin parts.length) := τ.comp toGalLab
  let vL : Fin parts.length → L := fun j => ⟨slpVal ℓ (E j), by
    rw [slpVal_eq_exprVal]; exact exprVal_mem_rootField ℓ _⟩
  have hvL : Function.Injective vL := fun i j h => hv (congrArg Subtype.val h)
  have hveq : ∀ (g : Gal(L/ℚ)) (j : Fin parts.length), vL (act g j) = g (vL j) := by
    intro g j
    have hπ := permOfAut_mem (fQ f) ℂ ℓ g
    have hrel : slpVal ℓ ((E j).relabel (permOfAut (fQ f) ℂ ℓ g)) =
        slpVal ℓ (E (τ ⟨permOfAut (fQ f) ℂ ℓ g, hπ⟩ j)) := by
      change slpVal ℓ ((blockSymSLP f.natDegree t c₀ c₁ (parts.get j)).relabel _) =
        slpVal ℓ (blockSymSLP f.natDegree t c₀ c₁ (parts.get _))
      rw [slpVal_relabel_blockSymSLP]
      refine slpVal_blockSymSLP_perm_eq ℓ c₀ c₁ ?_ (hsys.2.1 _ (List.get_mem _ _)) fun ω => ?_
      · refine List.Nodup.map (fun ω₁ ω₂ h => ?_) (hsys.2.1 _ (List.get_mem _ _))
        exact Function.Embedding.ext fun a =>
          (permOfAut (fQ f) ℂ ℓ g).injective (congrArg (fun u : Fin t ↪ Fin f.natDegree => u a) h)
      · simp only [List.mem_map]
        change (∃ a ∈ parts.get j, a.trans (permOfAut (fQ f) ℂ ℓ g).toEmbedding = ω) ↔
          ω ∈ parts.get (permOnTupleBlocks hsys.1 hsys.2.2.2.1 (permOfAut (fQ f) ℂ ℓ g)
            (hsys.2.2.2.2 _ hπ) (hsys.2.2.2.2 _ (Subgroup.inv_mem (GalLab f ℓ) hπ)) j)
        rw [permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 _ (hsys.2.2.2.2 _ hπ)
          (hsys.2.2.2.2 _ (Subgroup.inv_mem (GalLab f ℓ) hπ)) j ω]
        exact ⟨fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩, fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩⟩
    apply Subtype.ext
    change slpVal ℓ (E (act g j)) = (g (vL j) : ℂ)
    have hact_eq : act g j = τ ⟨permOfAut (fQ f) ℂ ℓ g, hπ⟩ j := rfl
    rw [hact_eq, ← hrel, slpVal_relabel_eq_exprVal_rename, ← coe_aeval_labL, ← algEquiv_aeval_labL]
    congr 1; congr 1; apply Subtype.ext
    rw [coe_aeval_labL, ← slpVal_eq_exprVal]
  have hH_L : (fQ H).map (algebraMap ℚ L) = ∏ j : Fin parts.length, (X - C (vL j)) := by
    apply Polynomial.map_injective (algebraMap L ℂ) (RingHom.injective _)
    rw [Polynomial.map_map, show (algebraMap L ℂ).comp (algebraMap ℚ L) = algebraMap ℚ ℂ from rfl,
      map_fQ_of_prod hH, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [vL, E]
  haveI : Fact (((fQ H).map (algebraMap ℚ ℂ)).Splits) := ⟨by
    rw [map_fQ_of_prod hH]; exact prodSplits _⟩
  have hres' := mem_galPermGroup_resolvent_of_tower (K := ℚ) (L := L) (E := ℂ)
    act vL hvL hveq (fQ H) hH_L (finCongr (natDegree_of_prod hH)) (labelOfProd hv hH)
    (fun i => by rw [labelOfProd_apply]; rfl) σ
  change σ ∈ GalLab H (labelOfProd hv hH) ↔ _ at hres'
  rw [hres']
  constructor
  · rintro ⟨g, hg'⟩
    refine ⟨permOfAut (fQ f) ℂ ℓ g, permOfAut_mem (fQ f) ℂ ℓ g, ?_⟩
    apply Equiv.ext; intro i
    have hi := hg' i
    exact (finCongr (natDegree_of_prod hH)).injective
      (by simpa [τ, act, toGalLab] using hi.symm)
  · rintro ⟨π, hπ, rfl⟩
    obtain ⟨g, hg'⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ π).1 hπ
    have hperm : permOfAut (fQ f) ℂ ℓ g = π := by
      apply Equiv.ext; intro i; apply ℓ.injective; apply Subtype.ext
      rw [coe_permOfAut, hg' i]
    refine ⟨g, fun i => ?_⟩
    have hτ_eq : τ ⟨permOfAut (fQ f) ℂ ℓ g, permOfAut_mem (fQ f) ℂ ℓ g⟩ = τ ⟨π, hπ⟩ :=
      congrArg τ (Subtype.ext hperm)
    simp only [act, MonoidHom.coe_comp, Function.comp_apply, Equiv.permCongr_apply,
      Equiv.apply_symm_apply]
    change τ ⟨permOfAut (fQ f) ℂ ℓ g, permOfAut_mem (fQ f) ℂ ℓ g⟩ _ = _
    rw [hτ_eq]; rfl

/-- Every block in `(Core.tupleOrbP f a t).run O` is closed under the `GalLab f ℓ` action. -/
theorem mem_tupleOrbP_closed {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (t : ℕ) :
    ∀ B ∈ (Core.tupleOrbP f a t).run O, ∀ x ∈ B, ∀ π ∈ GalLab f ℓ,
      x.trans π.toEmbedding ∈ B := by
  set cands := (Core.candsP f a t).run O
  have hcands : cands = (List.range (t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1)).map
      fun k => (k + 1, (Core.injCheckP f a t (k + 1)).run O) := by
    simp only [cands, Core.candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure',
      Core.length_tupleList]
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := Core.exists_tuple_injective ℓ t
  have hsome : (cands.find? (fun p : ℕ × Bool => p.2)).isSome := by
    rw [List.find?_isSome]
    refine ⟨(c₀, true), ?_, rfl⟩
    rw [hcands, List.mem_map]
    exact ⟨c₀ - 1, List.mem_range.2 (by omega), by
      rw [Nat.sub_add_cancel hc₀1, (Core.injCheck_spec hO hg t c₀ hc₀1).2 hc₀]⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  have hp2 : p.2 = true := List.find?_some hp
  have hpmem : p ∈ cands := List.mem_of_find?_eq_some hp
  rw [hcands, List.mem_map] at hpmem
  obtain ⟨k, -, rfl⟩ := hpmem
  have hinj := (Core.injCheck_spec hO hg t (k + 1) (by omega)).1 hp2
  have hrun : (Core.tupleOrbP f a t).run O = (Core.orbitsWithP f a t (k + 1)).run O := by
    simp only [Core.tupleOrbP, Prog.run_bind]
    change (match cands.find? (fun p : ℕ × Bool => p.2) with
      | none => pure []
      | some p => Core.orbitsWithP f a t p.1).run O = _
    rw [hp]
  rw [hrun]
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set K := Core.tK f t N (k + 1)
  set Ωl := Core.tupleList t f.natDegree
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (Core.tupleExpr (k + 1) x)
  set R := (Core.symPolySLPP f a (Ωl.map (Core.tupleSLP (k + 1)))).run O
  have hR := Core.symPolySLP_spec hO hg _ (Core.tuple_stable_slp ℓ t (k + 1))
  rw [Core.prod_tupleList_slp] at hR
  change R.map (Int.castRingHom ℂ) = ∏ x, (X - C (v x)) at hR
  have hRm : R.Monic := by
    have hm_map : (R.map (Int.castRingHom ℂ)).Monic := by
      rw [hR]; exact Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _
    rw [Polynomial.Monic]
    apply (Int.castRingHom ℂ).injective_int
    rw [← Polynomial.leadingCoeff_map_of_injective (Int.castRingHom ℂ).injective_int,
      hm_map.leadingCoeff, map_one]
  obtain ⟨hF1, hF2⟩ := hO.lll R hRm
  set F := ansFactorQ O R
  set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h =>
    (Core.blockP ((1 / 4) ^ K) (K + 2) Ωl (Ωl.map (Core.tupVal O f a t (k + 1))) h).run O
  have horbRun : (Core.orbitsWithP f a t (k + 1)).run O = F.map blk := by
    simp only [Core.orbitsWithP, Prog.run_bind, Core.run_powQP hO, Core.run_valsS,
      List.map_map, Prog.run_mapM, Core.run_factorQP, Core.length_tupleList]
    rfl
  have haevalR : ∀ z : ℂ, Polynomial.aeval z R = ∏ x, (z - v x) := by
    intro z
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, hR, Polynomial.eval_prod]
    simp
  have hroots : ∀ h ∈ F, ∀ z : ℂ, Polynomial.aeval z h = 0 → ∃ x, z = v x := by
    intro h hh z hz
    obtain ⟨q, hq⟩ : h ∣ R := hF2 ▸ List.dvd_prod hh
    have h0 : Polynomial.aeval z R = 0 := by rw [hq, map_mul, hz, zero_mul]
    rw [haevalR] at h0
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨x, sub_eq_zero.1 hx⟩
  rw [horbRun]
  intro B hB x hx π hπ
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
  have hmemB : ∀ y, y ∈ blk h ↔ Polynomial.aeval (v y) h = 0 := fun y => by
    simp only [blk]
    rw [Core.mem_run_blockP hO,
      Core.mem_block_iff hO hg (by omega) hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) y]
    simp only [Ωl, Core.mem_tupleList, true_and]
    rfl
  rw [hmemB] at hx ⊢
  exact Core.factor_of_orbit ℓ Core.tupleAct (Core.tupleExpr (k + 1))
    (Core.tupleExpr_equivariant ℓ t (k + 1)) hinj ⟨π, hπ, rfl⟩ hx
theorem validBlockPartsB_spec {n : ℕ}
    {O_orb : List (Fin 3 ↪ Fin n)}
    {parts : List (List (Fin 3 ↪ Fin n))}
    {G : Subgroup (Perm (Fin n))}
    (hv : validBlockPartsB O_orb parts = true)
    (hinv : ∀ π ∈ G, ∀ B ∈ parts, ∃ B' ∈ parts,
      ∀ ω, ω ∈ B' ↔ ∃ ω₀ ∈ B, ω = ω₀.trans π.toEmbedding) :
    IsTupleBlockSystem O_orb parts G ∧ O_orb.Nodup ∧ 8 ≤ parts.length ∧ parts.length ≤ n := by
  simp only [validBlockPartsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true'] at hv
  obtain ⟨⟨⟨⟨⟨hndO, hm8⟩, hmn⟩, hparts⟩, _⟩, hdisj⟩ := hv
  refine ⟨⟨?_, ?_, ?_, ?_, fun π hπ i => ?_⟩, hndO, hm8, hmn⟩
  · intro B hB hnil
    have h0 := (hparts B hB).1.1
    rw [hnil] at h0; simp at h0
  · intro B hB; exact (hparts B hB).1.2
  · intro B hB ω hω; exact (hparts B hB).2 ω hω
  · intro i j hij ω hi hj
    rcases hdisj i j with rfl | hnot
    · exact hij rfl
    · exact (decide_eq_false_iff_not.1 (hnot ω hi)) hj
  · obtain ⟨B', hB', hB'eq⟩ := hinv π hπ (parts.get i) (List.get_mem _ _)
    obtain ⟨j, hj⟩ := List.get_of_mem hB'
    exact ⟨j, by rw [← hj] at hB'eq; exact hB'eq⟩

theorem mem_canonClasses_iff {m : ℕ} (rel : Fin m → Fin m → Bool)
    (hrefl : ∀ x : Fin m, rel x x = true)
    (hsymm : ∀ x y : Fin m, rel x y = true → rel y x = true)
    (htrans : ∀ x y z : Fin m, rel x y = true → rel y z = true → rel x z = true)
    (x y : Fin m) :
    (∃ C ∈ canonClasses rel, x ∈ C ∧ y ∈ C) ↔ rel x y = true := by
  constructor
  · rintro ⟨C, hC, hxC, hyC⟩
    rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hC
    obtain ⟨z, -, rfl⟩ := hC
    simp only [List.mem_filter, List.mem_finRange, true_and] at hxC hyC
    exact htrans x z y (hsymm z x hxC) hyC
  · intro hxy
    let C := (List.finRange m).filter fun w => rel x w
    have hC : C ∈ canonClasses rel := by
      rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map]
      exact ⟨x, List.mem_finRange x, rfl⟩
    refine ⟨C, hC, ?_, ?_⟩ <;> simp [C, hrefl x, hxy]

theorem tripleLoopP_run_some {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ))
    (parts : List (List (Fin 3 ↪ Fin f.natDegree))) (c₀ : ℕ) (c₁ : ℤ) :
    ∀ k H b, (tripleLoopP f a parts c₀ c₁ k).run O = some (H, b) →
      ∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
        (Core.labResP f a (f.natDegree * parts.length * parts.length)
          (tripleSLP f.natDegree parts c₀ c₁ c)).run O = some (H, b)
  | 0, H, b, h => by simp [tripleLoopP] at h
  | k + 1, H, b, h => by
    simp only [tripleLoopP, Prog.run_bind] at h
    rcases hr : (Core.labResP f a (f.natDegree * parts.length * parts.length)
        (tripleSLP f.natDegree parts c₀ c₁ (k + 1))).run O with _ | ⟨H₀, b₀⟩
    · rw [hr] at h
      obtain ⟨c, hc1, hck, hres⟩ := tripleLoopP_run_some f a parts c₀ c₁ k H b h
      exact ⟨c, hc1, Nat.le_succ_of_le hck, hres⟩
    · rw [hr] at h
      simp only [Prog.run_pure'] at h
      obtain ⟨rfl⟩ := Option.some.inj h
      exact ⟨k + 1, Nat.succ_pos k, le_rfl, hr⟩

theorem tripleLoopP_run_isSome {O : GOracle} (f : ℤ[X]) (a : List (ℚ × ℚ))
    (parts : List (List (Fin 3 ↪ Fin f.natDegree))) (c₀ : ℕ) (c₁ : ℤ) :
    ∀ k, (∃ c : ℕ, 1 ≤ c ∧ c ≤ k ∧
        ∃ H₀ b₀, (Core.labResP f a (f.natDegree * parts.length * parts.length)
          (tripleSLP f.natDegree parts c₀ c₁ c)).run O = some (H₀, b₀)) →
      ∃ H b, (tripleLoopP f a parts c₀ c₁ k).run O = some (H, b)
  | 0, ⟨_, hc1, hck, _⟩ => by omega
  | k + 1, ⟨c, hc1, hck, H₀, b₀, hres⟩ => by
    simp only [tripleLoopP, Prog.run_bind]
    rcases hr : (Core.labResP f a (f.natDegree * parts.length * parts.length)
        (tripleSLP f.natDegree parts c₀ c₁ (k + 1))).run O with _ | ⟨H₁, b₁⟩
    · simp only [hr]
      have hle : c ≤ k := by
        rcases Nat.lt_or_eq_of_le hck with hlt | rfl
        · omega
        · rw [hr] at hres; cases hres
      exact tripleLoopP_run_isSome f a parts c₀ c₁ k ⟨c, hc1, hle, H₀, b₀, hres⟩
    · exact ⟨H₁, b₁, by simp [hr, Prog.run_pure']⟩

theorem injective_of_nodup_map_finRange {n : ℕ} {α : Type*} (g : Fin n → α)
    (hnd : ((List.finRange n).map g).Nodup) : Function.Injective g := by
  intro i j hij
  have h1 : ((List.finRange n).map g)[i.1]'(by simp) = ((List.finRange n).map g)[j.1]'(by simp) := by
    simpa using hij
  exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h1)

theorem canonClasses_eq_of_rel_eq {m : ℕ} {rel₁ rel₂ : Fin m → Fin m → Bool}
    (h : ∀ x y, rel₁ x y = rel₂ x y) :
    canonClasses rel₁ = canonClasses rel₂ := by
  have hr : rel₁ = rel₂ := funext fun x => funext fun y => h x y
  rw [hr]

theorem verifyF1Orbit_sound {n m : ℕ} {isSym : Bool} {G : Subgroup (Perm (Fin n))}
    (φ : G →* Perm (Fin m)) (hφ_surj : ∀ g ∈ giantGens m isSym, ∃ π : G, φ π = g)
    (hgen : genGroup (giantGens m isSym) = φ.range)
    {O₁ : List (Fin (n * m * m))}
    (hO₁ : ∀ x ∈ O₁, ∀ π : G,
      tripleIdx (π.1 (idxToTriple n m x).1) (φ π (idxToTriple n m x).2.1)
        (φ π (idxToTriple n m x).2.2) ∈ O₁)
    {gens : List (Perm (Fin n))}
    (hv : verifyF1Orbit n m isSym O₁ = some gens) :
    genGroup gens = G := by
  classical
  unfold verifyF1Orbit at hv
  by_cases hm : 8 ≤ m ∧ m ≤ n
  · rw [dif_pos hm] at hv
    obtain ⟨hm8, hmn⟩ := hm
    let hn : 0 < n := by omega
    let rel : Fin n → Fin m → Fin m → Bool := fun r j₁ j₂ =>
      (j₁ == j₂) || decide (tripleIdx r j₁ j₂ ∈ O₁)
    let cls0 := canonClasses (rel ⟨0, hn⟩)
    let b := cls0.length
    let a := (cls0.headD []).length
    by_cases habm : (decide (3 ≤ a) && decide (2 ≤ b) && decide (a * b = m)) = true
    · change (if !(decide (3 ≤ a) && decide (2 ≤ b) && decide (a * b = m)) then none else _) = some gens at hv
      simp only [habm, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv
      let allPart := (List.finRange n).all fun r => isEquivPartitionAB (rel r) a b
      let injPart := ((List.finRange n).map fun r => canonClasses (rel r)).Nodup
      by_cases hpi : (allPart && decide injPart) = true
      · change (if !allPart || !decide injPart then none else _) = some gens at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpi
        simp only [hpi.1, hpi.2, Bool.not_true, decide_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte] at hv
        change (if ((giantGens m isSym).map fun g =>
            let imgs := (List.finRange n).map (pushClassTarget? rel g)
            if imgs.any Option.isNone then none
            else
              let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
              if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).any Option.isNone = true
          then none else some _) = some gens at hv
        have hpush : ((giantGens m isSym).map fun g =>
            let imgs := (List.finRange n).map (pushClassTarget? rel g)
            if imgs.any Option.isNone then none
            else
              let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
              if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).any Option.isNone = false := by
          cases h : ((giantGens m isSym).map fun g =>
            let imgs := (List.finRange n).map (pushClassTarget? rel g)
            if imgs.any Option.isNone then none
            else
              let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
              if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).any Option.isNone with
          | true => rw [h] at hv; cases hv
          | false => rfl
        rw [hpush] at hv
        have hgens_eq : ((giantGens m isSym).map fun g =>
            let imgs := (List.finRange n).map (pushClassTarget? rel g)
            if imgs.any Option.isNone then none
            else
              let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
              if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).filterMap id =
            gens := Option.some.inj hv
        have hinjR : Function.Injective (fun r : Fin n => canonClasses (rel r)) :=
          injective_of_nodup_map_finRange _ hpi.2
        have hrel_equivar : ∀ (π : G) (r : Fin n) (j₁ j₂ : Fin m),
            rel (π.1 r) (φ π j₁) (φ π j₂) = rel r j₁ j₂ := by
          intro π r j₁ j₂
          apply Bool.eq_iff_iff.2
          simp only [rel, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          constructor
          · rintro (heq | hmem)
            · exact Or.inl ((φ π).injective heq)
            · right
              have hinv := hO₁ _ hmem π⁻¹
              rw [idxToTriple_tripleIdx] at hinv
              simpa [map_inv] using hinv
          · rintro (rfl | hmem)
            · exact Or.inl rfl
            · right
              have hfwd := hO₁ _ hmem π
              rw [idxToTriple_tripleIdx] at hfwd
              exact hfwd
        have hφ_inj : Function.Injective φ := by
          rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
          intro π hπ
          apply Subtype.ext
          ext r
          apply congrArg Fin.val
          apply hinjR
          apply canonClasses_eq_of_rel_eq
          intro j₁ j₂
          have hev := hrel_equivar π r j₁ j₂
          rw [show φ π = 1 from hπ] at hev
          exact hev
        -- Every generator in `gens` lies in `G` and projects to the corresponding generator in `giantGens m isSym`
        have hno_none : ∀ g ∈ giantGens m isSym,
            ∃ (hdom : ∀ r : Fin n, (pushClassTarget? rel g r).isSome = true)
              (hinj : Function.Injective (fun r : Fin n => (pushClassTarget? rel g r).getD r)),
              permOfFun (fun r : Fin n => (pushClassTarget? rel g r).getD r) ∈ gens := by
          intro g hg
          have hnot_mem_none : none ∉ ((giantGens m isSym).map fun g' =>
              let imgs := (List.finRange n).map (pushClassTarget? rel g')
              if imgs.any Option.isNone then none
              else
                let f : Fin n → Fin n := fun r => (pushClassTarget? rel g' r).getD r
                if ((List.finRange n).map f).Nodup then some (permOfFun f) else none) := by
            intro hn
            have h_any : (((giantGens m isSym).map fun g' =>
                let imgs := (List.finRange n).map (pushClassTarget? rel g')
                if imgs.any Option.isNone then none
                else
                  let f : Fin n → Fin n := fun r => (pushClassTarget? rel g' r).getD r
                  if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).any Option.isNone) = true :=
              List.any_eq_true.2 ⟨none, hn, rfl⟩
            rw [h_any] at hpush; cases hpush
          have hres := fun hbad => hnot_mem_none (List.mem_map.2 ⟨g, hg, hbad⟩)
          have himgs : ((List.finRange n).map (pushClassTarget? rel g)).any Option.isNone = false := by
            by_contra htrue
            have ht : ((List.finRange n).map (pushClassTarget? rel g)).any Option.isNone = true := by
              cases hb : ((List.finRange n).map (pushClassTarget? rel g)).any Option.isNone <;> simp_all
            exact hres (by simp [ht])
          have hnd : ((List.finRange n).map fun r => (pushClassTarget? rel g r).getD r).Nodup := by
            by_contra hnotnd
            exact hres (by simp [himgs, hnotnd])
          refine ⟨fun r => ?_, injective_of_nodup_map_finRange _ hnd, ?_⟩
          · cases ho : pushClassTarget? rel g r with
            | none =>
              exfalso
              have hmem : none ∈ (List.finRange n).map (pushClassTarget? rel g) :=
                List.mem_map.2 ⟨r, List.mem_finRange r, ho⟩
              have ht : ((List.finRange n).map (pushClassTarget? rel g)).any Option.isNone = true :=
                List.any_eq_true.2 ⟨none, hmem, rfl⟩
              rw [ht] at himgs; cases himgs
            | some r' => rfl
          · rw [← hgens_eq]
            refine List.mem_filterMap.2 ⟨some (permOfFun _), List.mem_map.2 ⟨g, hg, ?_⟩, rfl⟩
            simp [himgs, hnd]
        have hgens_in_G : ∀ σ ∈ ((giantGens m isSym).map fun g =>
            let imgs := (List.finRange n).map (pushClassTarget? rel g)
            if imgs.any Option.isNone then none
            else
              let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
              if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).filterMap id,
            σ ∈ G ∧ ∃ g ∈ giantGens m isSym, ∃ hπ : σ ∈ G, φ ⟨σ, hπ⟩ = g := by
          intro σ hσ
          obtain ⟨opt, hopt_mem, hopt_eq⟩ := List.mem_filterMap.1 hσ
          obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hopt_mem
          dsimp only at hopt_eq
          split_ifs at hopt_eq with h1 h2
          · cases hopt_eq
          · obtain ⟨rfl⟩ := Option.some.inj hopt_eq
            obtain ⟨πg, hπg⟩ := hφ_surj g hg
            let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
            have hfeq : permOfFun f = πg.1 := by
              ext r
              rw [permOfFun_apply (injective_of_nodup_map_finRange f h2)]
              apply congrArg Fin.val
              apply hinjR
              apply canonClasses_eq_of_rel_eq
              have hsome : ∃ r', pushClassTarget? rel g r = some r' := by
                rcases ho : pushClassTarget? rel g r with _ | r'
                · exfalso
                  have hmem : none ∈ (List.finRange n).map (pushClassTarget? rel g) :=
                    List.mem_map.2 ⟨r, List.mem_finRange r, ho⟩
                  have ht : ((List.finRange n).map (pushClassTarget? rel g)).any Option.isNone = true :=
                    List.any_eq_true.2 ⟨none, hmem, rfl⟩
                  exact absurd ht h1
                · exact ⟨r', rfl⟩
              obtain ⟨r', hr'⟩ := hsome
              have hfind := List.find?_some hr'
              simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hfind
              have hfr : f r = r' := by simp [f, hr']
              rw [hfr]
              intro u v
              have hu := hrel_equivar πg r (g⁻¹ u) (g⁻¹ v)
              rw [hπg] at hu
              have hf_eq := hfind (g⁻¹ u) (g⁻¹ v)
              have hgg : ∀ x : Fin m, g (g⁻¹ x) = x := fun x => by
                rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
              rw [hgg u, hgg v] at hf_eq hu
              rw [hf_eq]
              exact hu.symm
            have hinG : permOfFun f ∈ G := by rw [hfeq]; exact πg.2
            refine ⟨hinG, g, hg, hinG, ?_⟩
            have hsub : (⟨permOfFun f, hinG⟩ : G) = πg := Subtype.ext hfeq
            rw [hsub, hπg]
          · cases hopt_eq
        have hle : genGroup (((giantGens m isSym).map fun g =>
            let imgs := (List.finRange n).map (pushClassTarget? rel g)
            if imgs.any Option.isNone then none
            else
              let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
              if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).filterMap id) ≤ G := by
          rw [genGroup, Subgroup.closure_le]
          intro σ hσ
          exact (hgens_in_G σ hσ).1
        rw [← hgens_eq]
        apply le_antisymm hle
        intro π hπG
        have hmem_range : φ ⟨π, hπG⟩ ∈ genGroup (giantGens m isSym) := by
          rw [hgen]; exact ⟨⟨π, hπG⟩, rfl⟩
        -- Map `genGroup gens` inside `G` through `φ`
        let L := ((giantGens m isSym).map fun g =>
          let imgs := (List.finRange n).map (pushClassTarget? rel g)
          if imgs.any Option.isNone then none
          else
            let f : Fin n → Fin n := fun r => (pushClassTarget? rel g r).getD r
            if ((List.finRange n).map f).Nodup then some (permOfFun f) else none).filterMap id
        let Hsub : Subgroup G := (genGroup L).subgroupOf G
        have hHmap : Hsub.map φ = genGroup (giantGens m isSym) := by
          rw [hgen]
          apply le_antisymm
          · rintro g ⟨π', _, rfl⟩; exact ⟨π', rfl⟩
          · rintro g ⟨π', rfl⟩
            have hg_mem : φ π' ∈ genGroup (giantGens m isSym) := by rw [hgen]; exact ⟨π', rfl⟩
            rw [genGroup] at hg_mem
            have hg_in_map : ∀ x ∈ genGroup (giantGens m isSym), x ∈ Hsub.map φ := by
              intro x hx
              rw [genGroup] at hx
              induction hx using Subgroup.closure_induction with
              | mem g₀ hg₀ =>
                obtain ⟨hdom, hinj_f, hmemL⟩ := hno_none g₀ hg₀
                have hmemL' : permOfFun (fun r => (pushClassTarget? rel g₀ r).getD r) ∈ L := by
                  dsimp only [L]; rw [hgens_eq]; exact hmemL
                let f₀ : Fin n → Fin n := fun r => (pushClassTarget? rel g₀ r).getD r
                obtain ⟨πg, hπg⟩ := hφ_surj g₀ hg₀
                have hfeq₀ : permOfFun f₀ = πg.1 := by
                  ext r
                  rw [permOfFun_apply hinj_f]
                  apply congrArg Fin.val
                  apply hinjR
                  apply canonClasses_eq_of_rel_eq
                  have hsome : ∃ r', pushClassTarget? rel g₀ r = some r' := by
                    cases ho : pushClassTarget? rel g₀ r with
                    | none =>
                      exfalso; have := hdom r; rw [ho] at this; simp at this
                    | some r' => exact ⟨r', rfl⟩
                  obtain ⟨r', hr'⟩ := hsome
                  have hfind := List.find?_some hr'
                  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at hfind
                  have hfr : f₀ r = r' := by simp [f₀, hr']
                  intro u v
                  change rel (f₀ r) u v = rel (πg.1 r) u v
                  rw [hfr]
                  have hu := hrel_equivar πg r (g₀⁻¹ u) (g₀⁻¹ v)
                  rw [hπg] at hu
                  have hf_eq := hfind (g₀⁻¹ u) (g₀⁻¹ v)
                  have hgg : ∀ x : Fin m, g₀ (g₀⁻¹ x) = x := fun x => by
                    rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
                  rw [hgg u, hgg v] at hf_eq hu
                  rw [hf_eq]
                  exact hu.symm
                have hinG' : permOfFun f₀ ∈ G := by rw [hfeq₀]; exact πg.2
                have hφeq₀ : φ ⟨permOfFun f₀, hinG'⟩ = g₀ := by
                  have hsub : (⟨permOfFun f₀, hinG'⟩ : G) = πg := Subtype.ext hfeq₀
                  rw [hsub, hπg]
                refine ⟨⟨_, hinG'⟩, ?_, hφeq₀⟩
                exact Subgroup.mem_subgroupOf.2 (Subgroup.subset_closure hmemL')
              | one => exact ⟨1, Hsub.one_mem, φ.map_one⟩
              | mul x y _ _ hx hy =>
                obtain ⟨a, ha, rfl⟩ := hx
                obtain ⟨b, hb, rfl⟩ := hy
                exact ⟨a * b, Hsub.mul_mem ha hb, φ.map_mul a b⟩
              | inv x _ hx =>
                obtain ⟨a, ha, rfl⟩ := hx
                exact ⟨a⁻¹, Hsub.inv_mem ha, φ.map_inv a⟩
            exact hg_in_map _ hg_mem
        have hmem_map : φ ⟨π, hπG⟩ ∈ Hsub.map φ := by
          rw [hHmap, hgen]; exact ⟨⟨π, hπG⟩, rfl⟩
        obtain ⟨π', hπ'H, hφeq⟩ := hmem_map
        have hπeq := hφ_inj hφeq
        have hπval : π = π'.1 := (congrArg Subtype.val hπeq).symm
        rw [hπval]
        exact Subgroup.mem_subgroupOf.1 hπ'H
      · have hpi_neg : (!allPart || !decide injPart) = true := by
          by_contra hf
          have hpi' : (allPart && decide injPart) = true := by
            cases ha : allPart <;> cases hb : decide injPart <;> simp_all
          exact hpi hpi'
        change (if !allPart || !decide injPart then none else _) = some gens at hv
        rw [hpi_neg, if_pos rfl] at hv; cases hv
    · change (if !(decide (3 ≤ a) && decide (2 ≤ b) && decide (a * b = m)) then none else _) = some gens at hv
      rw [Bool.eq_false_iff.2 habm] at hv; simp at hv
  · rw [dite_eq_right hm] at hv; cases hv
theorem tdeg_blockSymE_le {n t : ℕ} (c₀ : ℕ) (c₁ : ℤ) (B : List (Fin t ↪ Fin n)) :
    (blockSymE n t c₀ c₁ B).tdeg ≤ B.length * (t + 4) + 1 := by
  unfold blockSymE
  rw [SExpr.tdeg_prodE]
  have hd := SExpr.sum_map_le (B.map fun ω => SExpr.sub (.const c₁) (tupleLinearE n t c₀ ω))
    SExpr.tdeg (t + 4) fun y hy => by
      obtain ⟨ω, -, rfl⟩ := List.mem_map.1 hy
      simp only [SExpr.tdeg, tupleLinearE]
      have hsm := SExpr.tdeg_sumE_le ((List.finRange t).map fun j =>
          SExpr.mul (.const ((c₀ : ℤ) ^ j.1)) (.var (ω j))) 2 fun z hz => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
        simp [SExpr.tdeg]
      rw [List.length_map, List.length_finRange] at hsm
      omega
  rw [List.length_map] at hd
  omega

theorem slpMeasure_tripleSLP_le {n : ℕ} (parts : List (List (Fin 3 ↪ Fin n)))
    (c₀ : ℕ) (c₁ : ℤ) (c : ℕ) (k : Fin (n * parts.length * parts.length)) :
    slpMeasure (tripleSLP n parts c₀ c₁ c k) ≤
      2 * ((parts.map List.length).sum * (3 * (3 * c₀ + 13) + c₁.natAbs + 16 + 7) + 4) +
        c * c + c + 25 := by
  set t := idxToTriple n parts.length k
  set B₁ := parts.get t.2.1
  set B₂ := parts.get t.2.2
  have hB1 : B₁.length ≤ (parts.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ _))
  have hB2 : B₂.length ≤ (parts.map List.length).sum :=
    List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ _))
  have hm1 := slpMeasure_blockSymSLP_le (n := n) (t := 3) c₀ c₁ B₁
  have hm2 := slpMeasure_blockSymSLP_le (n := n) (t := 3) c₀ c₁ B₂
  have hs1 : (blockSymE n 3 c₀ c₁ B₁).nodes + (blockSymE n 3 c₀ c₁ B₁).cbits ≤
      (parts.map List.length).sum * (3 * (3 * c₀ + 13) + c₁.natAbs + 16) + 4 := by
    have hsz : (blockSymSLP n 3 c₀ c₁ B₁).size =
        (blockSymE n 3 c₀ c₁ B₁).nodes + (blockSymE n 3 c₀ c₁ B₁).cbits :=
      SExpr.size_toSLP _
    have hle : (blockSymSLP n 3 c₀ c₁ B₁).size ≤ slpMeasure (blockSymSLP n 3 c₀ c₁ B₁) := by
      simp [slpMeasure]
    have hmul := Nat.mul_le_mul_right (3 * (3 * c₀ + 13) + c₁.natAbs + 16) hB1
    omega
  have hs2 : (blockSymE n 3 c₀ c₁ B₂).nodes + (blockSymE n 3 c₀ c₁ B₂).cbits ≤
      (parts.map List.length).sum * (3 * (3 * c₀ + 13) + c₁.natAbs + 16) + 4 := by
    have hsz : (blockSymSLP n 3 c₀ c₁ B₂).size =
        (blockSymE n 3 c₀ c₁ B₂).nodes + (blockSymE n 3 c₀ c₁ B₂).cbits :=
      SExpr.size_toSLP _
    have hle : (blockSymSLP n 3 c₀ c₁ B₂).size ≤ slpMeasure (blockSymSLP n 3 c₀ c₁ B₂) := by
      simp [slpMeasure]
    have hmul := Nat.mul_le_mul_right (3 * (3 * c₀ + 13) + c₁.natAbs + 16) hB2
    omega
  have hd1 : (blockSymE n 3 c₀ c₁ B₁).tdeg ≤ (parts.map List.length).sum * 7 + 1 := by
    have := tdeg_blockSymE_le (n := n) (t := 3) c₀ c₁ B₁
    have := Nat.mul_le_mul_right 7 hB1
    omega
  have hd2 : (blockSymE n 3 c₀ c₁ B₂).tdeg ≤ (parts.map List.length).sum * 7 + 1 := by
    have := tdeg_blockSymE_le (n := n) (t := 3) c₀ c₁ B₂
    have := Nat.mul_le_mul_right 7 hB2
    omega
  have hbl1 : bitLen (c : ℤ) ≤ c + 2 := (bitLen_le_natAbs_add_one (c : ℤ)).trans (by simp)
  have hbl2 : bitLen ((c * c : ℕ) : ℤ) ≤ c * c + 2 :=
    (bitLen_le_natAbs_add_one ((c * c : ℕ) : ℤ)).trans (by simp [Int.natAbs_mul, Int.natAbs_natCast])
  unfold slpMeasure tripleSLP
  have hsz_tot : (tripleE n parts c₀ c₁ c k).toSLP.size ≤
      (blockSymE n 3 c₀ c₁ B₁).nodes + (blockSymE n 3 c₀ c₁ B₁).cbits +
      ((blockSymE n 3 c₀ c₁ B₂).nodes + (blockSymE n 3 c₀ c₁ B₂).cbits) +
      bitLen (c : ℤ) + bitLen ((c * c : ℕ) : ℤ) + 7 := by
    rw [SExpr.size_toSLP]
    simp only [tripleE, SExpr.nodes, SExpr.cbits, t, B₁, B₂]
    omega
  have hdg_tot : (tripleE n parts c₀ c₁ c k).toSLP.deg ≤
      max (blockSymE n 3 c₀ c₁ B₁).tdeg (blockSymE n 3 c₀ c₁ B₂).tdeg + 3 := by
    refine (SExpr.deg_toSLP_le _).trans ?_
    simp only [tripleE, SExpr.tdeg, t, B₁, B₂]
    omega
  have hsum_bd : 2 * ((parts.map List.length).sum * (3 * (3 * c₀ + 13) + c₁.natAbs + 16) + 4) +
      ((parts.map List.length).sum * 7 + 1) ≤
      2 * ((parts.map List.length).sum * (3 * (3 * c₀ + 13) + c₁.natAbs + 16 + 7) + 4) + 1 := by
    ring_nf; omega
  omega

theorem tripleLoopP_cost_le {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a (parts : List (List (Fin 3 ↪ Fin f.natDegree))) (c₀ : ℕ) (c₁ : ℤ) (bound : ℕ),
      (∀ H b, (tripleLoopP f a parts c₀ c₁ bound).run O = some (H, b) →
        polySize H + approxListSize b ≤
          K * (f.natDegree + inSize f a + parts.length + (parts.map List.length).sum +
            c₀ + c₁.natAbs + bound + 2) ^ K) ∧
      (tripleLoopP f a parts c₀ c₁ bound).cost O ≤
        K * (f.natDegree + inSize f a + parts.length + (parts.map List.length).sum +
          c₀ + c₁.natAbs + bound + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.labRes_cost hO hA
  let MB : ℕ → ℕ := fun X => 2 * (X * (3 * (3 * X + 13) + X + 23) + 4) + X * X + X + 25
  let NB : ℕ → ℕ := fun X => X * X * X
  let LB : ℕ → ℕ := fun X => Kl * (X + X + NB X + NB X * MB X + 2) ^ Kl
  let B : ℕ → ℕ := fun X => (X + 1) * LB X
  have hMB : PolyB MB := by
    refine polyB_add (polyB_add (polyB_add (polyB_mul (polyB_const 2) (polyB_add (polyB_mul polyB_id
      (polyB_add (polyB_add (polyB_mul (polyB_const 3) (polyB_add (polyB_mul (polyB_const 3) polyB_id)
      (polyB_const 13))) polyB_id) (polyB_const 23))) (polyB_const 4))) (polyB_mul polyB_id polyB_id))
      polyB_id) (polyB_const 25)
  have hNB : PolyB NB := polyB_mul (polyB_mul polyB_id polyB_id) polyB_id
  have hLB : PolyB LB := polyB_mul (polyB_const Kl) (polyB_pow (polyB_add (polyB_add (polyB_add
    (polyB_add polyB_id polyB_id) hNB) (polyB_mul hNB hMB)) (polyB_const 2)) Kl)
  have hB : PolyB B := polyB_mul (polyB_add polyB_id (polyB_const 1)) hLB
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a parts c₀ c₁ bound => ?_⟩
  set X := f.natDegree + inSize f a + parts.length + (parts.map List.length).sum + c₀ + c₁.natAbs + bound
  set N := f.natDegree * parts.length * parts.length
  have hN_le : N ≤ NB X := by
    have h1 : f.natDegree ≤ X := by omega
    have h2 : parts.length ≤ X := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h2
  have hitem : ∀ c, c ≤ bound →
      (∀ H b, (Core.labResP f a N (tripleSLP f.natDegree parts c₀ c₁ c)).run O = some (H, b) →
        polySize H + approxListSize b ≤ LB X) ∧
      (Core.labResP f a N (tripleSLP f.natDegree parts c₀ c₁ c)).cost O ≤ LB X := by
    intro c hc
    have hsum : (∑ j : Fin N, slpMeasure (tripleSLP f.natDegree parts c₀ c₁ c j)) ≤ NB X * MB X := by
      have hitem_j : ∀ j : Fin N, slpMeasure (tripleSLP f.natDegree parts c₀ c₁ c j) ≤ MB X := fun j => by
        have h1 : (parts.map List.length).sum ≤ X := by omega
        have h2 : c₀ ≤ X := by omega
        have h3 : c₁.natAbs ≤ X := by omega
        have h4 : c ≤ X := by omega
        have hcc : c * c ≤ X * X := Nat.mul_le_mul h4 h4
        have hm1 : 3 * (3 * c₀ + 13) + c₁.natAbs + 16 + 7 ≤ 3 * (3 * X + 13) + X + 23 := by omega
        have hm2 := Nat.mul_le_mul h1 hm1
        have hle0 := slpMeasure_tripleSLP_le parts c₀ c₁ c j
        simp only [MB]; omega
      calc ∑ j : Fin N, slpMeasure (tripleSLP f.natDegree parts c₀ c₁ c j)
          ≤ ∑ _ : Fin N, MB X := Finset.sum_le_sum fun j _ => hitem_j j
        _ = N * MB X := by simp
        _ ≤ NB X * MB X := Nat.mul_le_mul_right _ hN_le
    have hl := hKl f a N (tripleSLP f.natDegree parts c₀ c₁ c)
    have hle : f.natDegree + inSize f a + N +
        ∑ j : Fin N, slpMeasure (tripleSLP f.natDegree parts c₀ c₁ c j) + 2 ≤
        X + X + NB X + NB X * MB X + 2 := by
      have hnX : f.natDegree ≤ X := by omega
      have haX : inSize f a ≤ X := by omega
      omega
    have hpow := Nat.mul_le_mul_left Kl (Nat.pow_le_pow_left hle Kl)
    refine ⟨fun H b hr => (hl.1 H b hr).trans hpow, hl.2.trans hpow⟩
  have hloop : ∀ k, k ≤ bound →
      (∀ H b, (tripleLoopP f a parts c₀ c₁ k).run O = some (H, b) →
        polySize H + approxListSize b ≤ K * (X + 2) ^ K) ∧
      (tripleLoopP f a parts c₀ c₁ k).cost O ≤ (k + 1) * LB X := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨fun _ _ h => by simp [tripleLoopP] at h, ?_⟩
      simp [tripleLoopP]
    | succ k ih =>
      have hk' : k + 1 ≤ bound := hk
      have ih' := ih (Nat.le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk))
      have hi := hitem (k + 1) hk'
      constructor
      · intro H b h
        simp only [tripleLoopP, Prog.run_bind] at h
        rcases hr : (Core.labResP f a N (tripleSLP f.natDegree parts c₀ c₁ (k + 1))).run O with _ | ⟨H₀, b₀⟩
        · rw [hr] at h; exact ih'.1 H b h
        · rw [hr, Prog.run_pure'] at h
          obtain ⟨rfl⟩ := Option.some.inj h
          have h1 := hi.1 H b hr
          have h2 : LB X ≤ B X := Nat.le_mul_of_pos_left (LB X) (Nat.succ_pos X)
          exact h1.trans (h2.trans (hK X))
      · simp only [tripleLoopP, Prog.cost_bind]
        rcases hr : (Core.labResP f a N (tripleSLP f.natDegree parts c₀ c₁ (k + 1))).run O with _ | ⟨H₀, b₀⟩
        · change (Core.labResP f a N _).cost O + (tripleLoopP f a parts c₀ c₁ k).cost O ≤ _
          have h1 := hi.2; have h2 := ih'.2
          rw [Nat.succ_mul]; omega
        · simp only [Prog.cost_pure', add_zero]
          change (Core.labResP f a N _).cost O ≤ _
          have h1 := hi.2
          have hle : LB X ≤ (k + 1 + 1) * LB X := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          exact h1.trans hle
  have hres := hloop bound le_rfl
  refine ⟨fun H b h => hres.1 H b h, hres.2.trans ?_⟩
  have h1 : (bound + 1) * LB X ≤ B X := by
    dsimp only [B]
    exact Nat.mul_le_mul_right _ (by omega)
  exact h1.trans (hK X)
theorem tripleSLP_equivariant {f : ℤ[X]} (ℓ : Labelling f)
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)} {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (hsys : IsTupleBlockSystem O_orb parts (GalLab f ℓ)) (c₀ : ℕ) (c₁ : ℤ) (c : ℕ) :
    let φ : GalLab f ℓ →* Perm (Fin parts.length) :=
      { toFun := fun g => permOnTupleBlocks hsys.1 hsys.2.2.2.1 g.1 (hsys.2.2.2.2 g.1 g.2)
          (hsys.2.2.2.2 g.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g.2))
        map_one' := by
          apply Equiv.ext; intro i
          obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
          have hmem := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 1
            (hsys.2.2.2.2 1 (GalLab f ℓ).one_mem)
            (hsys.2.2.2.2 1⁻¹ (GalLab f ℓ).one_mem) i ω₀).2 ⟨ω₀, hω₀, by ext; rfl⟩
          by_contra hne
          exact hsys.2.2.2.1 _ i hne ω₀ hmem hω₀
        map_mul' := fun g₁ g₂ => by
          apply Equiv.ext; intro i
          obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
          have h2 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₂.1 (hsys.2.2.2.2 g₂.1 g₂.2)
            (hsys.2.2.2.2 g₂.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₂.2)) i
            (ω₀.trans g₂.1.toEmbedding)).2 ⟨ω₀, hω₀, rfl⟩
          have h1 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₁.1 (hsys.2.2.2.2 g₁.1 g₁.2)
            (hsys.2.2.2.2 g₁.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₁.2)) _
            ((ω₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding)).2 ⟨_, h2, rfl⟩
          have h12 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 (g₁.1 * g₂.1)
            (hsys.2.2.2.2 (g₁.1 * g₂.1) ((GalLab f ℓ).mul_mem g₁.2 g₂.2))
            (hsys.2.2.2.2 (g₁.1 * g₂.1)⁻¹ (Subgroup.inv_mem (GalLab f ℓ) ((GalLab f ℓ).mul_mem g₁.2 g₂.2)))
            i (ω₀.trans (g₁.1 * g₂.1).toEmbedding)).2 ⟨ω₀, hω₀, rfl⟩
          have heq : (ω₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding =
              ω₀.trans (g₁.1 * g₂.1).toEmbedding := by ext a; rfl
          rw [heq] at h1
          by_contra hne
          exact hsys.2.2.2.1 _ _ hne _ h12 h1 }
    let act : Perm (Fin f.natDegree) → Fin (f.natDegree * parts.length * parts.length) →
        Fin (f.natDegree * parts.length * parts.length) := fun π k =>
      by
        classical
        exact if hπ : π ∈ GalLab f ℓ then
          tripleIdx (π (idxToTriple f.natDegree parts.length k).1)
            (φ ⟨π, hπ⟩ (idxToTriple f.natDegree parts.length k).2.1)
            (φ ⟨π, hπ⟩ (idxToTriple f.natDegree parts.length k).2.2)
        else k
    Core.Equivariant ℓ act (fun k => (tripleSLP f.natDegree parts c₀ c₁ c k).toMvPolynomial) ∧
      (∀ π ∈ GalLab f ℓ,
        (Finset.univ.val.map fun k => slpVal ℓ ((tripleSLP f.natDegree parts c₀ c₁ c k).relabel π)) =
        Finset.univ.val.map fun k => slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c k)) := by
  classical
  intro φ act
  have hpt : ∀ π (hπ : π ∈ GalLab f ℓ) (k : Fin (f.natDegree * parts.length * parts.length)),
      slpVal ℓ ((tripleSLP f.natDegree parts c₀ c₁ c k).relabel π) =
        slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c (act π k)) := by
    intro π hπ k
    rw [relabel_tripleSLP_eval, slpVal_tripleSLP]
    have hact : idxToTriple f.natDegree parts.length (act π k) =
        (π (idxToTriple f.natDegree parts.length k).1,
         φ ⟨π, hπ⟩ (idxToTriple f.natDegree parts.length k).2.1,
         φ ⟨π, hπ⟩ (idxToTriple f.natDegree parts.length k).2.2) := by
      simp only [act, dif_pos hπ, idxToTriple_tripleIdx]
    have hblk : ∀ j : Fin parts.length,
        slpVal ℓ ((blockSymSLP f.natDegree 3 c₀ c₁ (parts.get j)).relabel π) =
          slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get (φ ⟨π, hπ⟩ j))) := by
      intro j
      rw [slpVal_relabel_blockSymSLP]
      refine slpVal_blockSymSLP_perm_eq ℓ c₀ c₁ ?_ (hsys.2.1 _ (List.get_mem _ _)) fun ω => ?_
      · refine List.Nodup.map (fun ω₁ ω₂ h => ?_) (hsys.2.1 _ (List.get_mem _ _))
        exact Function.Embedding.ext fun a =>
          π.injective (congrArg (fun u : Fin 3 ↪ Fin f.natDegree => u a) h)
      · simp only [List.mem_map]
        change (∃ a ∈ parts.get j, a.trans π.toEmbedding = ω) ↔
          ω ∈ parts.get (permOnTupleBlocks hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ)
            (hsys.2.2.2.2 π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ)) j)
        rw [permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 π (hsys.2.2.2.2 π hπ)
          (hsys.2.2.2.2 π⁻¹ (Subgroup.inv_mem (GalLab f ℓ) hπ)) j ω]
        exact ⟨fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩, fun ⟨ω₀, h1, h2⟩ => ⟨ω₀, h1, h2.symm⟩⟩
    rw [hact, hblk, hblk]
  refine ⟨fun π hπ k => ?_, fun π hπ => ?_⟩
  · rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal]
    exact hpt π hπ k
  · let σ : Perm (Fin (f.natDegree * parts.length * parts.length)) :=
      { toFun := act π
        invFun := act π⁻¹
        left_inv := fun k => by
          have hinv : π⁻¹ ∈ GalLab f ℓ := (GalLab f ℓ).inv_mem hπ
          simp only [act, dif_pos hπ, dif_pos hinv, idxToTriple_tripleIdx]
          have : φ ⟨π⁻¹, hinv⟩ * φ ⟨π, hπ⟩ = 1 := by
            rw [← φ.map_mul]; convert φ.map_one; ext x; simp
          have hf : φ ⟨π⁻¹, hinv⟩ (φ ⟨π, hπ⟩ (idxToTriple f.natDegree parts.length k).2.1) =
              (idxToTriple f.natDegree parts.length k).2.1 := by
            change (φ ⟨π⁻¹, hinv⟩ * φ ⟨π, hπ⟩) _ = _; rw [this]; rfl
          have hs : φ ⟨π⁻¹, hinv⟩ (φ ⟨π, hπ⟩ (idxToTriple f.natDegree parts.length k).2.2) =
              (idxToTriple f.natDegree parts.length k).2.2 := by
            change (φ ⟨π⁻¹, hinv⟩ * φ ⟨π, hπ⟩) _ = _; rw [this]; rfl
          simp [hf, hs, tripleIdx_idxToTriple]
        right_inv := fun k => by
          have hinv : π⁻¹ ∈ GalLab f ℓ := (GalLab f ℓ).inv_mem hπ
          simp only [act, dif_pos hπ, dif_pos hinv, idxToTriple_tripleIdx]
          have : φ ⟨π, hπ⟩ * φ ⟨π⁻¹, hinv⟩ = 1 := by
            rw [← φ.map_mul]; convert φ.map_one; ext x; simp
          have hf : φ ⟨π, hπ⟩ (φ ⟨π⁻¹, hinv⟩ (idxToTriple f.natDegree parts.length k).2.1) =
              (idxToTriple f.natDegree parts.length k).2.1 := by
            change (φ ⟨π, hπ⟩ * φ ⟨π⁻¹, hinv⟩) _ = _; rw [this]; rfl
          have hs : φ ⟨π, hπ⟩ (φ ⟨π⁻¹, hinv⟩ (idxToTriple f.natDegree parts.length k).2.2) =
              (idxToTriple f.natDegree parts.length k).2.2 := by
            change (φ ⟨π, hπ⟩ * φ ⟨π⁻¹, hinv⟩) _ = _; rw [this]; rfl
          simp [hf, hs, tripleIdx_idxToTriple] }
    have hmap : (Finset.univ.val.map fun k => slpVal ℓ ((tripleSLP f.natDegree parts c₀ c₁ c k).relabel π)) =
        Finset.univ.val.map fun k => slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c (σ k)) := by
      congr 1; funext k; exact hpt π hπ k
    rw [hmap]
    have huniv : (Finset.univ : Finset (Fin (f.natDegree * parts.length * parts.length))).val =
        (Finset.univ : Finset (Fin (f.natDegree * parts.length * parts.length))).val.map σ := by
      have := congrArg Finset.val (Finset.map_univ_equiv σ)
      simpa [Finset.map_val] using this.symm
    calc Finset.univ.val.map (fun k => slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c (σ k)))
        = (Finset.univ.val.map σ).map fun k => slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c k) := by
            rw [Multiset.map_map]; rfl
      _ = Finset.univ.val.map fun k => slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c k) := by
            rw [← huniv]

theorem exists_tripleSLP_injective {f : ℤ[X]} (ℓ : Labelling f)
    (parts : List (List (Fin 3 ↪ Fin f.natDegree))) (c₀ : ℕ) (c₁ : ℤ)
    (hv : Function.Injective (fun i : Fin parts.length =>
      slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get i)))) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 2 * (f.natDegree * parts.length * parts.length) *
        (f.natDegree * parts.length * parts.length) + 1 ∧
      Function.Injective fun k : Fin (f.natDegree * parts.length * parts.length) =>
        slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c k) := by
  classical
  set N := f.natDegree * parts.length * parts.length
  let EB : Fin parts.length → ℂ := fun j => slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁ (parts.get j))
  let pairs := (List.finRange N).flatMap fun k₁ =>
    ((List.finRange N).filter fun k₂ => decide (k₁ ≠ k₂)).map fun k₂ => (k₁, k₂)
  let polyDiff : Fin N × Fin N → ℂ[X] := fun p =>
    let t₁ := idxToTriple f.natDegree parts.length p.1
    let t₂ := idxToTriple f.natDegree parts.length p.2
    C ((ℓ t₁.1 : ℂ) - (ℓ t₂.1 : ℂ)) +
      C (EB t₁.2.1 - EB t₂.2.1) * X +
      C (EB t₁.2.2 - EB t₂.2.2) * X ^ 2
  have hne0 : ∀ p ∈ pairs, polyDiff p ≠ 0 := by
    intro p hp hzero
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq] at hp
    obtain ⟨k₁, k₂, hne, rfl⟩ := hp
    have h0 : (ℓ (idxToTriple f.natDegree parts.length k₁).1 : ℂ) -
        (ℓ (idxToTriple f.natDegree parts.length k₂).1 : ℂ) = 0 := by
      have hc := congrArg (fun P : ℂ[X] => P.coeff 0) hzero
      simp only [polyDiff, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
      simpa using hc
    have h1 : EB (idxToTriple f.natDegree parts.length k₁).2.1 -
        EB (idxToTriple f.natDegree parts.length k₂).2.1 = 0 := by
      have hc := congrArg (fun P : ℂ[X] => P.coeff 1) hzero
      simp only [polyDiff, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
      simpa using hc
    have h2 : EB (idxToTriple f.natDegree parts.length k₁).2.2 -
        EB (idxToTriple f.natDegree parts.length k₂).2.2 = 0 := by
      have hc := congrArg (fun P : ℂ[X] => P.coeff 2) hzero
      simp only [polyDiff, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
      simpa using hc
    have hr : (idxToTriple f.natDegree parts.length k₁).1 =
        (idxToTriple f.natDegree parts.length k₂).1 :=
      ℓ.injective (Subtype.ext (sub_eq_zero.1 h0))
    have ha : (idxToTriple f.natDegree parts.length k₁).2.1 =
        (idxToTriple f.natDegree parts.length k₂).2.1 :=
      hv (sub_eq_zero.1 h1)
    have hb : (idxToTriple f.natDegree parts.length k₁).2.2 =
        (idxToTriple f.natDegree parts.length k₂).2.2 :=
      hv (sub_eq_zero.1 h2)
    have htrip : idxToTriple f.natDegree parts.length k₁ = idxToTriple f.natDegree parts.length k₂ :=
      Prod.ext hr (Prod.ext ha hb)
    have hkeq := congrArg (fun t => tripleIdx t.1 t.2.1 t.2.2) htrip
    rw [tripleIdx_idxToTriple, tripleIdx_idxToTriple] at hkeq
    exact hne hkeq
  have hdeg : ∀ p ∈ pairs, (polyDiff p).natDegree ≤ 2 := by
    intro p _
    dsimp only [polyDiff]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le
        ((Polynomial.natDegree_C _).le.trans (by decide))
        (((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans (by decide))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le 2)))
  let bad : Finset ℂ := pairs.toFinset.biUnion fun p => (polyDiff p).roots.toFinset
  have hpairs_len : pairs.length ≤ N * N := by
    dsimp only [pairs]
    rw [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ N fun x hx => ?_).trans (by simp [N])
    obtain ⟨k₁, -, rfl⟩ := List.mem_map.1 hx
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans (List.length_finRange).le
  have hbad_card : bad.card ≤ 2 * N * N := by
    calc bad.card ≤ ∑ p ∈ pairs.toFinset, ((polyDiff p).roots.toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ pairs.toFinset, 2 := Finset.sum_le_sum fun p hp => by
          have hp' : p ∈ pairs := List.mem_toFinset.1 hp
          exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' (polyDiff p)).trans (hdeg p hp'))
      _ = pairs.toFinset.card * 2 := by simp
      _ ≤ pairs.length * 2 := Nat.mul_le_mul_right 2 (List.toFinset_card_le _)
      _ ≤ (N * N) * 2 := Nat.mul_le_mul_right 2 hpairs_len
      _ = 2 * N * N := by ring
  let cands := (List.range (2 * N * N + 1)).map (· + 1)
  let candsC : Finset ℂ := (cands.map fun c : ℕ => (c : ℂ)).toFinset
  have hcands_card : candsC.card = 2 * N * N + 1 := by
    have hnd : (cands.map fun c : ℕ => (c : ℂ)).Nodup :=
      List.Nodup.map (fun a b h => Nat.cast_injective h)
        (List.Nodup.map (fun a b h => by omega) List.nodup_range)
    rw [List.toFinset_card_of_nodup hnd, List.length_map, List.length_map, List.length_range]
  obtain ⟨z, hzC, hzbad⟩ : ∃ z ∈ candsC, z ∉ bad := by
    by_contra hnone; push Not at hnone
    have := Finset.card_le_card hnone; omega
  simp only [candsC, cands, List.mem_toFinset, List.mem_map, List.mem_range] at hzC
  obtain ⟨c, ⟨k, hk, hceq⟩, hzeq⟩ := hzC
  subst hzeq; subst hceq
  have hk_le : k + 1 ≤ 2 * (f.natDegree * parts.length * parts.length) *
      (f.natDegree * parts.length * parts.length) + 1 := Nat.succ_le_of_lt hk
  refine ⟨k + 1, by omega, hk_le, fun k₁ k₂ heq => ?_⟩
  by_contra hne
  have hmem : (k₁, k₂) ∈ pairs := by
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
      true_and, decide_eq_true_eq]
    exact ⟨k₁, k₂, hne, rfl⟩
  have hroot : ((k + 1 : ℕ) : ℂ) ∈ (polyDiff (k₁, k₂)).roots := by
    rw [Polynomial.mem_roots (hne0 _ hmem), Polynomial.IsRoot]
    simp only [polyDiff, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_pow, EB]
    have heq' : slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ (k + 1) k₁) =
        slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ (k + 1) k₂) := heq
    rw [slpVal_tripleSLP, slpVal_tripleSLP] at heq'
    have hdiff : ((ℓ (idxToTriple f.natDegree parts.length k₁).1 : ℂ) +
        ((k + 1 : ℕ) : ℂ) * slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁
          (parts.get (idxToTriple f.natDegree parts.length k₁).2.1)) +
        (((k + 1) * (k + 1) : ℕ) : ℂ) * slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁
          (parts.get (idxToTriple f.natDegree parts.length k₁).2.2))) -
        ((ℓ (idxToTriple f.natDegree parts.length k₂).1 : ℂ) +
        ((k + 1 : ℕ) : ℂ) * slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁
          (parts.get (idxToTriple f.natDegree parts.length k₂).2.1)) +
        (((k + 1) * (k + 1) : ℕ) : ℂ) * slpVal ℓ (blockSymSLP f.natDegree 3 c₀ c₁
          (parts.get (idxToTriple f.natDegree parts.length k₂).2.2))) = 0 := sub_eq_zero.2 heq'
    push_cast at hdiff ⊢
    linear_combination hdiff
  exact hzbad (Finset.mem_biUnion.2 ⟨(k₁, k₂), List.mem_toFinset.2 hmem, Multiset.mem_toFinset.2 hroot⟩)
theorem tryF1GraphP_sound {O : GOracle} (hO : Level0Spec O) (hSix : SixTransitiveGiant)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)}
    (hnd : O_orb.Nodup)
    (hclosed : ∀ ω ∈ O_orb, ∀ π ∈ GalLab f ℓ, ω.trans π.toEmbedding ∈ O_orb)
    {Γ : GraphData}
    (hΓ : Γ ∈ (tupleOrbitalGraphsP f a 3 (by decide) O_orb).run O)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (tryF1GraphP f a O_orb Γ).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have hinv_orb := (tupleOrbitalGraphsP_invariant hO hg 3 (by decide) O_orb hnd).1 Γ hΓ
  obtain ⟨hN, -, -, hΓ_inv, -⟩ := hinv_orb
  let comps := (graphComponentsP Γ).run O
  let parts := liftComps O_orb comps
  have hcomps : comps = graphComponents Γ := by
    simp only [comps, run_graphComponentsP]
  have hclosedFin : ∀ π ∈ GalLab f ℓ, ∀ u : Fin O_orb.length, (O_orb.get u).trans π.toEmbedding ∈ O_orb :=
    fun π hπ u => hclosed _ (List.get_mem _ _) π hπ
  let toPermΓ : GalLab f ℓ →* Perm (Fin Γ.N) :=
    { toFun := fun g =>
        Equiv.permCongr (finCongr hN.symm)
          (permOnTupleList O_orb hnd g.1 (hclosedFin g.1 g.2) (hclosedFin g.1⁻¹ ((GalLab f ℓ).inv_mem g.2)))
      map_one' := by
        apply Equiv.ext; intro v
        simp only [Equiv.permCongr_apply, Equiv.coe_trans, Function.comp_apply, Perm.coe_one, id_eq]
        conv_rhs => rw [← (finCongr hN.symm).apply_symm_apply v]
        congr 1
        apply Fin.ext
        have happ : O_orb.get (permOnTupleList O_orb hnd (1 : GalLab f ℓ).1
            (hclosedFin _ (GalLab f ℓ).one_mem) (hclosedFin _ ((GalLab f ℓ).inv_mem (GalLab f ℓ).one_mem))
            ((finCongr hN.symm).symm v)) =
            O_orb.get ((finCongr hN.symm).symm v) :=
          (permOnTupleList_apply O_orb hnd (1 : GalLab f ℓ).1 _ _ _).trans (by ext i; rfl)
        exact Fin.val_eq_of_eq (hnd.get_inj_iff.1 happ)
      map_mul' := fun g₁ g₂ => by
        apply Equiv.ext; intro v
        simp only [Perm.mul_apply, Equiv.permCongr_apply, Equiv.coe_trans, Function.comp_apply]
        congr 1
        apply Fin.ext
        have happ : O_orb.get (permOnTupleList O_orb hnd (g₁.1 * g₂.1)
            (hclosedFin _ ((GalLab f ℓ).mul_mem g₁.2 g₂.2))
            (hclosedFin _ ((GalLab f ℓ).inv_mem ((GalLab f ℓ).mul_mem g₁.2 g₂.2)))
            ((finCongr hN.symm).symm v)) =
          O_orb.get (permOnTupleList O_orb hnd g₁.1 (hclosedFin g₁.1 g₁.2)
            (hclosedFin g₁.1⁻¹ ((GalLab f ℓ).inv_mem g₁.2))
            ((finCongr hN.symm).symm (finCongr hN.symm
              (permOnTupleList O_orb hnd g₂.1 (hclosedFin g₂.1 g₂.2)
                (hclosedFin g₂.1⁻¹ ((GalLab f ℓ).inv_mem g₂.2)) ((finCongr hN.symm).symm v))))) := by
          rw [Equiv.symm_apply_apply, permOnTupleList_apply, permOnTupleList_apply, permOnTupleList_apply]
          ext i; rfl
        exact Fin.val_eq_of_eq (hnd.get_inj_iff.1 happ) }
  have hΓ_G : ∀ σ ∈ toPermΓ.range, ∀ u v : Fin Γ.N,
      Γ.toGraph.Adj (σ u) (σ v) ↔ Γ.toGraph.Adj u v := by
    rintro σ ⟨g, rfl⟩ u v
    have h0 := hΓ_inv g.1 g.2 (hclosedFin g.1 g.2) (hclosedFin g.1⁻¹ ((GalLab f ℓ).inv_mem g.2))
      ((finCongr hN.symm).symm u) ((finCongr hN.symm).symm v)
    simpa [toPermΓ, Equiv.permCongr_apply] using h0
  have hcomp_inv := graphComponents_invariant (Γ := Γ) (G := toPermΓ.range) hΓ_G
  have hparts_inv : ∀ π ∈ GalLab f ℓ, ∀ B ∈ parts, ∃ B' ∈ parts,
      ∀ ω, ω ∈ B' ↔ ∃ ω₀ ∈ B, ω = ω₀.trans π.toEmbedding := by
    intro π hπ B hB
    obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hB
    obtain ⟨blk', hblk', hblk_eq⟩ := hcomp_inv (toPermΓ ⟨π, hπ⟩) ⟨⟨π, hπ⟩, rfl⟩ blk
      (by rwa [← hcomps])
    refine ⟨blk'.filterMap (fun idx =>
        if h : idx.1 < O_orb.length then some (O_orb.get ⟨idx.1, h⟩) else none),
      List.mem_map.2 ⟨blk', by rw [hcomps]; exact hblk', rfl⟩, fun ω => ?_⟩
    simp only [List.mem_filterMap, Option.some.injEq]
    constructor
    · rintro ⟨v, hv, hflt⟩
      split_ifs at hflt with hvlt
      · obtain ⟨rfl⟩ := Option.some.inj hflt
        have hv_inv : (toPermΓ ⟨π, hπ⟩)⁻¹ v ∈ blk := (hblk_eq v).1 hv
        let u := (toPermΓ ⟨π, hπ⟩)⁻¹ v
        have hult : u.1 < O_orb.length := hN ▸ u.2
        refine ⟨O_orb.get ⟨u.1, hult⟩, ⟨u, hv_inv, by simp [hult]⟩, ?_⟩
        have hu_eq : (toPermΓ ⟨π, hπ⟩) u = v := by simp [u]
        have h_app := permOnTupleList_apply O_orb hnd π (hclosedFin π hπ)
          (hclosedFin π⁻¹ ((GalLab f ℓ).inv_mem hπ)) ⟨u.1, hult⟩
        have hv_idx : (⟨v.1, hvlt⟩ : Fin O_orb.length) =
            permOnTupleList O_orb hnd π (hclosedFin π hπ)
              (hclosedFin π⁻¹ ((GalLab f ℓ).inv_mem hπ)) ⟨u.1, hult⟩ := by
          have hu_cast : (finCongr hN.symm).symm u = ⟨u.1, hult⟩ := Fin.ext rfl
          have hval := congrArg Fin.val hu_eq
          simp only [toPermΓ, MonoidHom.coe_mk, Equiv.permCongr_apply, Equiv.coe_trans,
            Function.comp_apply, hu_cast, finCongr_apply, Fin.val_cast] at hval
          exact Fin.ext hval.symm
        rw [hv_idx, h_app]
    · rintro ⟨ω₀, ⟨u, hu, hflt⟩, rfl⟩
      split_ifs at hflt with hult
      obtain ⟨rfl⟩ := Option.some.inj hflt
      let v := toPermΓ ⟨π, hπ⟩ u
      have hvlt : v.1 < O_orb.length := hN ▸ v.2
      refine ⟨v, (hblk_eq v).2 (by simpa [v] using hu), ?_⟩
      rw [dite_eq_left hvlt]
      congr 1
      have h_app := permOnTupleList_apply O_orb hnd π (hclosedFin π hπ)
        (hclosedFin π⁻¹ ((GalLab f ℓ).inv_mem hπ)) ⟨u.1, hult⟩
      have hv_idx : (⟨v.1, hvlt⟩ : Fin O_orb.length) =
          permOnTupleList O_orb hnd π (hclosedFin π hπ)
            (hclosedFin π⁻¹ ((GalLab f ℓ).inv_mem hπ)) ⟨u.1, hult⟩ := by
        apply Fin.ext
        dsimp [v, toPermΓ]
        congr 2
      rw [hv_idx, h_app]
  simp only [tryF1GraphP, Prog.run_bind] at hrun
  by_cases hv : validBlockPartsB O_orb parts = true
  · change Prog.run O (if !validBlockPartsB O_orb parts then pure none else _) = some gens at hrun
    rw [hv] at hrun
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
    obtain ⟨hsys, -, hm8, hmn⟩ := validBlockPartsB_spec hv hparts_inv
    set m := parts.length
    rcases hresB : (lemmaBResolventsP f a 3 O_orb parts).run O with _ | ⟨c₀, c₁, hPi, bPi⟩
    · rw [hresB] at hrun; simp at hrun
    · rw [hresB] at hrun
      dsimp only at hrun
      rw [Prog.run_bind] at hrun
      have hfac_eq : (Core.factorQP hPi).run O = ansFactorQ O hPi := by simp
      rw [hfac_eq] at hrun
      by_cases hfl : (ansFactorQ O hPi).length = 1
      · simp only [hfl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
        obtain ⟨hvPi, hHPi, hHmPi, hHsPi, hHdegPi, hLabPi, hgalPi⟩ :=
          lemmaBResolventsP_galois_eq hO hg hsys hresB
        have hHirr : Irreducible hPi := by
          obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 hfl
          obtain ⟨hF1, hF2⟩ := hO.lll hPi hHmPi
          have hq_mem : q ∈ ansFactorQ O hPi := by rw [hq]; simp
          have hq_irr : Irreducible q := (hF1 q hq_mem).2
          have hq_eq : q = hPi := by rw [← hF2, hq]; simp
          exact hq_eq ▸ hq_irr
        have hGoodPi : GoodInput hPi bPi (labelOfProd hvPi hHPi) := ⟨hHmPi, hHirr, hLabPi⟩
        have hgt := Core.giant_spec hO hSix hGoodPi (by omega)
        set gt := (Core.giantP hPi bPi).run O
        by_cases hgt1 : gt.1 = true
        · simp only [hgt1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
          rcases hres3 : (tripleLoopP f a parts c₀ c₁ (2 * (f.natDegree * m * m) *
              (f.natDegree * m * m) + 1)).run O with _ | ⟨H₃, b₃⟩
          · rw [hres3] at hrun; simp at hrun
          · rw [hres3] at hrun
            dsimp only at hrun
            rw [Prog.run_bind] at hrun
            obtain ⟨c, -, -, hc_res⟩ := tripleLoopP_run_some f a parts c₀ c₁ _ H₃ b₃ hres3
            obtain ⟨heq3, hstab3⟩ := tripleSLP_equivariant ℓ hsys c₀ c₁ c
            have hspec3 := Core.labRes_spec hO hg (f.natDegree * m * m)
              (tripleSLP f.natDegree parts c₀ c₁ c) hstab3
            have hinj3 : Function.Injective fun k =>
                slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c k) := by
              by_contra hnot
              have := hspec3.1.2 hnot
              rw [this] at hc_res; cases hc_res
            obtain ⟨hH3, hb3_len, hb3⟩ := hspec3.2 H₃ b₃ hc_res
            have horb3 := factorOrbitsP_spec hO (tripleSLP f.natDegree parts c₀ c₁ c)
              _ heq3 hinj3 hH3 ⟨hb3_len, hb3⟩
            rw [Prog.run_bind, Prog.run_pure'] at hrun
            set orbs3 := (factorOrbitsOfP (f.natDegree * m * m) H₃ b₃).run O
            set offDiag := orbs3.filter fun blk =>
              blk.any fun idx =>
                let t := idxToTriple f.natDegree m idx
                t.1.1 == 0 && t.2.1 != t.2.2
            have hfind : ∀ (l : List (List (Fin (f.natDegree * m * m))))
                (fn : List (Fin (f.natDegree * m * m)) → Option (List (Perm (Fin f.natDegree))))
                (y : List (Perm (Fin f.natDegree))),
                l.findSome? fn = some y → ∃ x ∈ l, fn x = some y := by
              intro l fn y hl
              induction l with
              | nil => cases hl
              | cons hd tl ih =>
                simp only [List.findSome?_cons] at hl
                cases hhd : fn hd with
                | none => rw [hhd] at hl; obtain ⟨x, hx, hfx⟩ := ih hl; exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩
                | some z => rw [hhd] at hl; cases hl; exact ⟨hd, List.mem_cons_self, hhd⟩
            obtain ⟨O₁, hO₁_mem, hO₁_ver⟩ := hfind _ _ _ hrun
            let φ : GalLab f ℓ →* Perm (Fin m) :=
              { toFun := fun g => permOnTupleBlocks hsys.1 hsys.2.2.2.1 g.1 (hsys.2.2.2.2 g.1 g.2)
                  (hsys.2.2.2.2 g.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g.2))
                map_one' := by
                  apply Equiv.ext; intro i
                  obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
                  have hmem := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 1
                    (hsys.2.2.2.2 1 (GalLab f ℓ).one_mem)
                    (hsys.2.2.2.2 1⁻¹ (GalLab f ℓ).one_mem) i ω₀).2 ⟨ω₀, hω₀, by ext; rfl⟩
                  by_contra hne
                  exact hsys.2.2.2.1 _ i hne ω₀ hmem hω₀
                map_mul' := fun g₁ g₂ => by
                  apply Equiv.ext; intro i
                  obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
                  have h2 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₂.1 (hsys.2.2.2.2 g₂.1 g₂.2)
                    (hsys.2.2.2.2 g₂.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₂.2)) i
                    (ω₀.trans g₂.1.toEmbedding)).2 ⟨ω₀, hω₀, rfl⟩
                  have h1 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₁.1 (hsys.2.2.2.2 g₁.1 g₁.2)
                    (hsys.2.2.2.2 g₁.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₁.2)) _
                    ((ω₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding)).2 ⟨_, h2, rfl⟩
                  have h12 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 (g₁.1 * g₂.1)
                    (hsys.2.2.2.2 (g₁.1 * g₂.1) ((GalLab f ℓ).mul_mem g₁.2 g₂.2))
                    (hsys.2.2.2.2 (g₁.1 * g₂.1)⁻¹ (Subgroup.inv_mem (GalLab f ℓ) ((GalLab f ℓ).mul_mem g₁.2 g₂.2)))
                    i (ω₀.trans (g₁.1 * g₂.1).toEmbedding)).2 ⟨ω₀, hω₀, rfl⟩
                  have heq : (ω₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding =
                      ω₀.trans (g₁.1 * g₂.1).toEmbedding := by ext a; rfl
                  rw [heq] at h1
                  by_contra hne
                  exact hsys.2.2.2.1 _ _ hne _ h12 h1 }
            have hrange_giant : IsGiant φ.range := by
              have hgi : IsGiant (GalLab hPi (labelOfProd hvPi hHPi)) := hgt.1.1 hgt1
              intro σ hσA
              let eH : Fin hPi.natDegree ≃ Fin m := (finCongr hHdegPi).symm.symm
              let σ' : Perm (Fin hPi.natDegree) := Equiv.permCongr (finCongr hHdegPi).symm σ
              have hσ'A : σ' ∈ alternatingGroup (Fin hPi.natDegree) := by
                rw [Perm.mem_alternatingGroup] at hσA ⊢
                simpa [σ'] using hσA
              obtain ⟨π, hπ, hπeq⟩ := (hgalPi σ').1 (hgi hσ'A)
              refine ⟨⟨π, hπ⟩, ?_⟩
              apply Equiv.ext; intro i
              have := congrArg (fun τ : Perm (Fin hPi.natDegree) =>
                ((finCongr hHdegPi).symm).symm (τ ((finCongr hHdegPi).symm i))) hπeq
              simpa [σ', Equiv.permCongr_apply, φ] using this.symm
            have htop_iff : gt.2 = true ↔ φ.range = ⊤ := by
              rw [hgt.2]
              constructor
              · intro htop
                ext σ
                simp only [Subgroup.mem_top, iff_true]
                let σ' : Perm (Fin hPi.natDegree) := Equiv.permCongr (finCongr hHdegPi).symm σ
                obtain ⟨π, hπ, hπeq⟩ := (hgalPi σ').1 (by rw [htop]; trivial)
                refine ⟨⟨π, hπ⟩, ?_⟩
                apply Equiv.ext; intro i
                have := congrArg (fun τ : Perm (Fin hPi.natDegree) =>
                  ((finCongr hHdegPi).symm).symm (τ ((finCongr hHdegPi).symm i))) hπeq
                simpa [σ', Equiv.permCongr_apply, φ] using this.symm
              · intro htop
                ext σ'
                simp only [Subgroup.mem_top, iff_true]
                let σ : Perm (Fin m) := Equiv.permCongr (finCongr hHdegPi) σ'
                have hmem : σ ∈ φ.range := by rw [htop]; trivial
                obtain ⟨⟨π, hπ⟩, hπeq⟩ := hmem
                apply (hgalPi σ').2
                refine ⟨π, hπ, ?_⟩
                apply Equiv.ext; intro i
                have := congrArg (fun τ : Perm (Fin m) => (finCongr hHdegPi).symm (τ (finCongr hHdegPi i))) hπeq
                simpa [σ, Equiv.permCongr_apply, φ] using this.symm
            have hgen_φ : genGroup (giantGens m gt.2) = φ.range :=
              genGroup_giantGens (by omega) φ.range hrange_giant gt.2 htop_iff
            have hφ_surj : ∀ g ∈ giantGens m gt.2, ∃ π : GalLab f ℓ, φ π = g := by
              intro g hg_mem
              have : g ∈ genGroup (giantGens m gt.2) := Subgroup.subset_closure hg_mem
              rw [hgen_φ] at this
              exact this
            have hO₁_closed : ∀ x ∈ O₁, ∀ π : GalLab f ℓ,
                tripleIdx (π.1 (idxToTriple f.natDegree m x).1)
                  (φ π (idxToTriple f.natDegree m x).2.1)
                  (φ π (idxToTriple f.natDegree m x).2.2) ∈ O₁ := by
              intro x hx π
              have hmem_orbs : O₁ ∈ orbs3 := (List.mem_filter.1 hO₁_mem).1
              have hc := horb3.2.2 O₁ hmem_orbs x hx π.1 π.2
              simpa [φ, dif_pos π.2] using hc
            exact verifyF1Orbit_sound φ hφ_surj hgen_φ hO₁_closed hO₁_ver
        · simp only [hgt1, Bool.not_false, ↓reduceIte] at hrun; simp at hrun
      · have hfl' : ((ansFactorQ O hPi).length != 1) = true := by simp [hfl]
        simp only [hfl', ↓reduceIte] at hrun; simp at hrun
  · change Prog.run O (if !validBlockPartsB O_orb parts then pure none else _) = some gens at hrun
    rw [Bool.eq_false_iff.2 hv] at hrun
    simp only [Bool.not_false, ↓reduceIte, Prog.run_pure'] at hrun
    cases hrun

theorem tryF1OrbitP_sound {O : GOracle} (hO : Level0Spec O) (hSix : SixTransitiveGiant)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {O_orb : List (Fin 3 ↪ Fin f.natDegree)} (hnd : O_orb.Nodup)
    (hclosed : ∀ ω ∈ O_orb, ∀ π ∈ GalLab f ℓ, ω.trans π.toEmbedding ∈ O_orb)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (tryF1OrbitP f a O_orb).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  simp only [tryF1OrbitP, Prog.run_bind] at hrun
  obtain ⟨Γ, hΓ, hΓrun⟩ := firstSomeM_eq_some hrun
  exact tryF1GraphP_sound hO hSix hg hnd hclosed hΓ hΓrun

theorem f1BranchP_sound {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {gens : List (Perm (Fin f.natDegree))}
    (hrun : (f1BranchP f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have hn1 : 1 ≤ f.natDegree := by
    have hirr := irreducible_map_rat hg.1.isPrimitive hg.2.1
    have hpos := hirr.natDegree_pos
    have hdeg : (fQ f).natDegree = f.natDegree := hg.1.natDegree_map (Int.castRingHom ℚ)
    rw [hdeg] at hpos; exact hpos
  have hb8 : 1 ≤ f.natDegree ^ 8 := Nat.one_le_pow _ _ hn1
  have hL := (Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ
  unfold f1BranchP at hrun
  simp only [Prog.run_bind] at hrun
  rcases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with _ | els
  · rw [ho8] at hrun
    dsimp only at hrun
    rw [Prog.run_bind] at hrun
    obtain ⟨O_orb, hO_mem, hO_run⟩ := firstSomeM_eq_some hrun
    have hflt := List.mem_filter.1 hO_mem
    have hnd : O_orb.Nodup := by
      have h1 := (Bool.and_eq_true _ _ ▸ hflt.2).1
      exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ h1).1
    have hclosed : ∀ ω ∈ O_orb, ∀ π ∈ GalLab f ℓ, ω.trans π.toEmbedding ∈ O_orb :=
      mem_tupleOrbP_closed hO hg 3 O_orb hflt.1
    exact tryF1OrbitP_sound hO hLit.sixTransitive hg hnd hclosed hO_run
  · rw [ho8, Prog.run_pure'] at hrun
    obtain ⟨rfl⟩ := Option.some.inj hrun
    have hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 := by
      by_contra hlt
      have hnone := (hL (f.natDegree ^ 8) hg hb8).2 (Nat.lt_of_not_ge hlt)
      rw [ho8] at hnone
      cases hnone
    obtain ⟨els', hels', hgen⟩ := (hL (f.natDegree ^ 8) hg hb8).1 hle
    rw [hels', Option.some.injEq] at ho8
    exact ho8 ▸ hgen
theorem f1BranchP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (f1BranchP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨KL, hKL⟩ := (Core.landauLabP_isLandauLabAlg O hO).2 hA
  obtain ⟨Kt3, hKt3⟩ := Core.tupleOrb_cost hO hA 3
  obtain ⟨Ks3, hKs3⟩ := Core.tupleOrb_size hO hA 3
  obtain ⟨Kto, hKto⟩ := tupleOrbitalGraphsP_cost hO hA 3 (by decide)
  obtain ⟨Kc, hKc⟩ := graphComponentsP_cost hO
  obtain ⟨Kb, hKb⟩ := lemmaBResolventsP_cost hO hA 3
  obtain ⟨Kl, hKl⟩ := labResFastP_cost hO hA
  obtain ⟨Kg, hKg⟩ := Core.giant_cost hO hA
  obtain ⟨K3, hK3⟩ := tripleLoopP_cost_le hO hA
  obtain ⟨Kf, hKf⟩ := factorOrbitsOfP_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  -- Polynomial bounds as functions of X = inSize f a
  let BX3 : ℕ → ℕ := fun X => X * X * X
  let BX4 : ℕ → ℕ := fun X => X * BX3 X
  let B_c0 : ℕ → ℕ := fun X => 3 * (BX3 X * BX3 X) + 1
  let B_c1 : ℕ → ℕ := fun X => X * X * BX3 X + 1
  let B_measB : ℕ → ℕ := fun X => BX3 X * (3 * (3 * B_c0 X + 13) + B_c1 X + 16) + 4
  let B_Pi : ℕ → ℕ := fun X => Kl * (X + X + X + X * B_measB X + 2) ^ Kl
  let B_fac : ℕ → ℕ := fun X => K₀ * (B_Pi X + 2) ^ K₀
  let B_gt : ℕ → ℕ := fun X => Kg * (B_Pi X + B_Pi X + 2) ^ Kg
  let B_3arg : ℕ → ℕ := fun X =>
    X + X + X + BX4 X + B_c0 X + B_c1 X + (2 * (BX3 X * BX3 X) + 1)
  let B_H3 : ℕ → ℕ := fun X => K3 * (B_3arg X + 2) ^ K3
  let B_orbf : ℕ → ℕ := fun X => Kf * (B_H3 X + 2) ^ Kf
  let B_off : ℕ → ℕ := fun X => KA * (B_H3 X + 2) ^ KA
  let B_st : ℕ → ℕ := fun X => (B_off X * (X * X * BX3 X + 1) + 1) * (K₀ * 3 ^ K₀)
  let B_gr : ℕ → ℕ := fun X =>
    Kc * (BX3 X + 2) ^ Kc + Kb * (X + X + BX3 X + X + BX4 X + 5) ^ Kb +
      B_fac X + B_gt X + B_H3 X + B_orbf X + B_st X
  let B_orb : ℕ → ℕ := fun X =>
    Kto * (X ^ 6 + BX3 X + X + 2) ^ Kto + (BX3 X * BX3 X) * B_gr X
  let B_tot : ℕ → ℕ := fun X =>
    KL * (X ^ 8 + X + 2) ^ KL + Kt3 * (X ^ 3 + X + 2) ^ Kt3 +
      Ks3 * (X ^ 3 + X + 2) ^ Ks3 * B_orb X
  have p3 : PolyB BX3 := polyB_mul (polyB_mul polyB_id polyB_id) polyB_id
  have p4 : PolyB BX4 := polyB_mul polyB_id p3
  have p_c0 : PolyB B_c0 := polyB_add (polyB_mul (polyB_const 3) (polyB_mul p3 p3)) (polyB_const 1)
  have p_c1 : PolyB B_c1 := polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) p3) (polyB_const 1)
  have p_mB : PolyB B_measB := polyB_add (polyB_mul p3 (polyB_add (polyB_add (polyB_mul (polyB_const 3)
    (polyB_add (polyB_mul (polyB_const 3) p_c0) (polyB_const 13))) p_c1) (polyB_const 16))) (polyB_const 4)
  have p_Pi : PolyB B_Pi := polyB_mul (polyB_const Kl) (polyB_pow (polyB_add (polyB_add (polyB_add
    (polyB_add polyB_id polyB_id) polyB_id) (polyB_mul polyB_id p_mB)) (polyB_const 2)) Kl)
  have p_fac : PolyB B_fac := polyB_mul (polyB_const K₀) (polyB_pow (polyB_add p_Pi (polyB_const 2)) K₀)
  have p_gt : PolyB B_gt := polyB_mul (polyB_const Kg) (polyB_pow (polyB_add (polyB_add p_Pi p_Pi) (polyB_const 2)) Kg)
  have p_3a : PolyB B_3arg := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
    polyB_id polyB_id) polyB_id) p4) p_c0) p_c1) (polyB_add (polyB_mul (polyB_const 2) (polyB_mul p3 p3)) (polyB_const 1))
  have p_H3 : PolyB B_H3 := polyB_mul (polyB_const K3) (polyB_pow (polyB_add p_3a (polyB_const 2)) K3)
  have p_orbf : PolyB B_orbf := polyB_mul (polyB_const Kf) (polyB_pow (polyB_add p_H3 (polyB_const 2)) Kf)
  have p_off : PolyB B_off := polyB_mul (polyB_const KA) (polyB_pow (polyB_add p_H3 (polyB_const 2)) KA)
  have p_st : PolyB B_st := polyB_mul (polyB_add (polyB_mul p_off (polyB_add (polyB_mul (polyB_mul
    polyB_id polyB_id) p3) (polyB_const 1))) (polyB_const 1)) (polyB_const (K₀ * 3 ^ K₀))
  have p_gr : PolyB B_gr := polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
    (polyB_mul (polyB_const Kc) (polyB_pow (polyB_add p3 (polyB_const 2)) Kc))
    (polyB_mul (polyB_const Kb) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      polyB_id polyB_id) p3) polyB_id) p4) (polyB_const 5)) Kb))) p_fac) p_gt) p_H3) p_orbf) p_st
  have p_orb : PolyB B_orb := polyB_add
    (polyB_mul (polyB_const Kto) (polyB_pow (polyB_add (polyB_add (polyB_add (polyB_pow polyB_id 6) p3) polyB_id) (polyB_const 2)) Kto))
    (polyB_mul (polyB_mul p3 p3) p_gr)
  have p_tot : PolyB B_tot := polyB_add (polyB_add
    (polyB_mul (polyB_const KL) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 8) polyB_id) (polyB_const 2)) KL))
    (polyB_mul (polyB_const Kt3) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 3) polyB_id) (polyB_const 2)) Kt3)))
    (polyB_mul (polyB_mul (polyB_const Ks3) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 3) polyB_id) (polyB_const 2)) Ks3)) p_orb)
  obtain ⟨K, hK⟩ := p_tot
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a
  have hnX : f.natDegree ≤ X := (Core.natDegree_le_polySize f).trans (by simp [X, inSize])
  have hcost_gr : ∀ (O_orb : List (Fin 3 ↪ Fin f.natDegree)) (Γ : GraphData),
      O_orb.length ≤ BX3 X → Γ.N = O_orb.length →
      (tryF1GraphP f a O_orb Γ).cost O ≤ B_gr X := by
    intro O_orb Γ hOlen hGN
    let comps := (graphComponentsP Γ).run O
    let parts := liftComps O_orb comps
    have hc1 : (graphComponentsP Γ).cost O ≤ Kc * (BX3 X + 2) ^ Kc :=
      (hKc Γ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    simp only [tryF1GraphP, Prog.cost_bind]
    by_cases hv : validBlockPartsB O_orb parts = true
    · change (graphComponentsP Γ).cost O +
        Prog.cost O (if !validBlockPartsB O_orb parts then pure none else _) ≤ B_gr X
      rw [hv]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
      have hvb := hv
      simp only [validBlockPartsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.isEmpty_iff, Bool.not_eq_false'] at hvb
      have hm_le : parts.length ≤ f.natDegree := hvb.1.1.1.2
      have hparts_sum : (parts.map List.length).sum ≤ BX4 X := by
        have hB_le : ∀ B ∈ parts, B.length ≤ O_orb.length := fun B hB => by
          have hndB : B.Nodup := (hvb.1.1.2 B hB).1.2
          have hsubB : ∀ ω ∈ B, ω ∈ O_orb := (hvb.1.1.2 B hB).2
          rw [← List.toFinset_card_of_nodup hndB]
          calc B.toFinset.card ≤ O_orb.toFinset.card :=
                Finset.card_le_card fun ω hω => List.mem_toFinset.2 (hsubB ω (List.mem_toFinset.1 hω))
            _ ≤ O_orb.length := List.toFinset_card_le _
        have hsum_le := List.sum_le_length_nsmul (parts.map List.length) O_orb.length fun l hl => by
          obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hl
          exact hB_le B hB
        rw [List.length_map, smul_eq_mul] at hsum_le
        exact hsum_le.trans (Nat.mul_le_mul (hm_le.trans hnX) hOlen)
      have hc2 : (lemmaBResolventsP f a 3 O_orb parts).cost O ≤
          Kb * (X + X + BX3 X + X + BX4 X + 5) ^ Kb :=
        (hKb f a O_orb parts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      rcases hresB : (lemmaBResolventsP f a 3 O_orb parts).run O with _ | ⟨c₀, c₁, hPi, bPi⟩
      · simp only [Prog.cost_pure', add_zero]
        change (graphComponentsP Γ).cost O + ((lemmaBResolventsP f a 3 O_orb parts).cost O + 0) ≤ B_gr X
        simp only [B_gr]; omega
      · -- Bound (c₀, c₁) from membership in lemmaBResolventsP candidate list
        have hcB_mem : (c₀, c₁, hPi, bPi) = (c₀, c₁, hPi, bPi) := rfl
        have hrun_lb := hresB
        unfold lemmaBResolventsP at hrun_lb
        obtain ⟨p, hp_mem, hp_run⟩ := firstSomeM_eq_some hrun_lb
        rw [Prog.run_bind, Prog.run_pure'] at hp_run
        rcases hlr : (labResFastP f a parts.length (fun i =>
            blockSymSLP f.natDegree 3 p.1 p.2 (parts.get i))).run O with _ | hb
        · rw [hlr] at hp_run; simp at hp_run
        · rw [hlr] at hp_run
          obtain ⟨rfl⟩ := Option.some.inj hp_run
          have hp_c : p.1 ∈ (List.range (O_orb.length ^ 2 * 3 + 1)).map (· + 1) ∧
              p.2 ∈ (List.range (parts.length ^ 2 * O_orb.length + 1)).map fun k => ((k + 1 : ℕ) : ℤ) := by
            obtain ⟨c0, hc0, hp2⟩ := List.mem_flatMap.1 hp_mem
            obtain ⟨c1, hc1, rfl⟩ := List.mem_map.1 hp2
            exact ⟨hc0, hc1⟩
          have hc0_le : p.1 ≤ B_c0 X := by
            obtain ⟨k, hk, hkeq⟩ := List.mem_map.1 hp_c.1
            have hk_lt : k < O_orb.length ^ 2 * 3 + 1 := List.mem_range.1 hk
            have ho_sq : O_orb.length ^ 2 ≤ BX3 X * BX3 X := by
              rw [sq]; exact Nat.mul_le_mul hOlen hOlen
            simp only [B_c0]; omega
          have hc1_le : p.2.natAbs ≤ B_c1 X := by
            obtain ⟨k, hk, hkeq⟩ := List.mem_map.1 hp_c.2
            have hk_lt : k < parts.length ^ 2 * O_orb.length + 1 := List.mem_range.1 hk
            have hp_sq : parts.length ^ 2 * O_orb.length ≤ X * X * BX3 X := by
              rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul (hm_le.trans hnX) (hm_le.trans hnX)) hOlen
            rw [← hkeq]
            simp only [Int.natAbs_natCast, B_c1]; omega
          have hE_sum : (∑ i : Fin parts.length,
              slpMeasure (blockSymSLP f.natDegree 3 p.1 p.2 (parts.get i))) ≤ X * B_measB X := by
            calc ∑ i : Fin parts.length, slpMeasure (blockSymSLP f.natDegree 3 p.1 p.2 (parts.get i))
                ≤ ∑ _ : Fin parts.length, B_measB X := Finset.sum_le_sum fun i _ => by
                  refine (slpMeasure_blockSymSLP_le (n := f.natDegree) (t := 3) p.1 p.2 (parts.get i)).trans ?_
                  have hlen_i : (parts.get i).length ≤ BX3 X := by
                    have hndB : (parts.get i).Nodup := (hvb.1.1.2 _ (List.get_mem _ _)).1.2
                    have hsubB : ∀ ω ∈ parts.get i, ω ∈ O_orb := (hvb.1.1.2 _ (List.get_mem _ _)).2
                    rw [← List.toFinset_card_of_nodup hndB]
                    calc (parts.get i).toFinset.card ≤ O_orb.toFinset.card :=
                          Finset.card_le_card fun ω hω => List.mem_toFinset.2 (hsubB ω (List.mem_toFinset.1 hω))
                      _ ≤ O_orb.length := List.toFinset_card_le _
                      _ ≤ BX3 X := hOlen
                  have h1 : 3 * (3 * p.1 + 13) + p.2.natAbs + 16 ≤
                      3 * (3 * B_c0 X + 13) + B_c1 X + 16 := by omega
                  have h2 := Nat.mul_le_mul hlen_i h1
                  change (parts.get i).length * _ + 4 ≤ B_measB X
                  simp only [B_measB]; omega
              _ = parts.length * B_measB X := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              _ ≤ X * B_measB X := Nat.mul_le_mul_right _ (hm_le.trans hnX)
          have hPi_sz : polySize hb.1 + approxListSize hb.2 ≤ B_Pi X := by
            have hlab := (hKl f a parts.length (fun i => blockSymSLP f.natDegree 3 p.1 p.2 (parts.get i))).1
              hb.1 hb.2 hlr
            refine hlab.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
            omega
          have hfac_cost : (Core.factorQP hb.1).cost O ≤ B_fac X := by
            change O.cost (.factorQ hb.1) ≤ B_fac X
            exact (hK₀ (.factorQ hb.1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
              show polySize hb.1 + 2 ≤ B_Pi X + 2; omega) _))
          have hgt_cost : (Core.giantP hb.1 hb.2).cost O ≤ B_gt X := by
            have hdeg_hb : hb.1.natDegree ≤ polySize hb.1 := Core.natDegree_le_polySize hb.1
            have hin_hb : inSize hb.1 hb.2 = polySize hb.1 + approxListSize hb.2 := rfl
            exact (hKg hb.1 hb.2).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          dsimp only
          rw [Prog.cost_bind]
          by_cases hfl : ((Core.factorQP hb.1).run O).length = 1
          · have hfl' : (((Core.factorQP hb.1).run O).length != 1) = false := by
              simp only [hfl, bne_self_eq_false]
            rw [hfl']
            simp only [Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
            by_cases hgt1 : ((Core.giantP hb.1 hb.2).run O).1 = true
            · have hgt1' : (!((Core.giantP hb.1 hb.2).run O).1) = false := by
                simp only [hgt1, Bool.not_true]
              rw [hgt1']
              simp only [Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
              set m := parts.length
              set N := f.natDegree * m * m
              have hN_le : N ≤ BX3 X := Nat.mul_le_mul (Nat.mul_le_mul hnX (hm_le.trans hnX)) (hm_le.trans hnX)
              have hbnd_le : 2 * N * N + 1 ≤ 2 * (BX3 X * BX3 X) + 1 := by
                have hNN := Nat.mul_le_mul hN_le hN_le
                rw [mul_assoc]; omega
              have h3t := hK3 f a parts p.1 p.2 (2 * N * N + 1)
              have h3_cost : (tripleLoopP f a parts p.1 p.2 (2 * N * N + 1)).cost O ≤ B_H3 X :=
                h3t.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
                  change f.natDegree + inSize f a + parts.length + (parts.map List.length).sum +
                    p.1 + p.2.natAbs + (2 * N * N + 1) + 2 ≤ B_3arg X + 2
                  simp only [B_3arg]; omega) _))
              have hp_fold : liftComps O_orb (Prog.run O (graphComponentsP Γ)) = parts := rfl
              have hm_fold : (liftComps O_orb (Prog.run O (graphComponentsP Γ))).length = m := rfl
              have hN_fold : f.natDegree * m * m = N := rfl
              rcases hres3 : (tripleLoopP f a parts p.1 p.2 (2 * N * N + 1)).run O with _ | ⟨H₃, b₃⟩
              · simp only [Prog.cost_pure', add_zero, hp_fold, hm_fold, hN_fold]
                change (graphComponentsP Γ).cost O + ((lemmaBResolventsP f a 3 O_orb parts).cost O +
                  ((Core.factorQP hb.1).cost O + ((Core.giantP hb.1 hb.2).cost O +
                    ((tripleLoopP f a parts p.1 p.2 (2 * N * N + 1)).cost O + 0)))) ≤ B_gr X
                simp only [B_gr]; omega
              · have hH3_sz : polySize H₃ + approxListSize b₃ ≤ B_H3 X :=
                  (h3t.1 H₃ b₃ hres3).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
                    simp only [B_3arg]; omega) _))
                have horb_cost : (factorOrbitsOfP N H₃ b₃).cost O ≤ B_orbf X :=
                  (hKf N H₃ b₃).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                have hoff_len : (((factorOrbitsOfP N H₃ b₃).run O).filter fun blk =>
                    blk.any fun idx =>
                      let t := idxToTriple f.natDegree m idx
                      t.1.1 == 0 && t.2.1 != t.2.2).length ≤ B_off X := by
                  refine (List.length_filter_le _ _).trans ?_
                  simp only [factorOrbitsOfP, factorOrbitsP, Prog.run_bind, Prog.run_mapM,
                    Core.run_factorQP, Prog.run_pure', List.length_map]
                  have hFsz := hKA (.factorQ H₃)
                  change ((ansFactorQ O H₃).map polySize).sum + 1 ≤ KA * (polySize H₃ + 2) ^ KA at hFsz
                  have hFlen := List.length_le_sum_of_one_le ((ansFactorQ O H₃).map polySize) fun s hs => by
                    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hs; exact one_le_polySize h
                  rw [List.length_map] at hFlen
                  exact (by omega : (ansFactorQ O H₃).length ≤ KA * (polySize H₃ + 2) ^ KA).trans
                    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
                have hst_cost : (stepsP ((((factorOrbitsOfP N H₃ b₃).run O).filter fun blk =>
                    blk.any fun idx =>
                      let t := idxToTriple f.natDegree m idx
                      t.1.1 == 0 && t.2.1 != t.2.2).length * (f.natDegree ^ 2 * m ^ 3 + 1) + 1)).cost O ≤
                    B_st X := by
                  refine (cost_stepsP hK₀ _).trans ?_
                  have hmul1 : f.natDegree ^ 2 * m ^ 3 ≤ X * X * BX3 X := by
                    have hfn2 : f.natDegree ^ 2 ≤ X * X := by rw [sq]; exact Nat.mul_le_mul hnX hnX
                    have hm3 : m ^ 3 ≤ BX3 X := by
                      rw [show m ^ 3 = m * m * m by ring]
                      exact Nat.mul_le_mul (Nat.mul_le_mul (hm_le.trans hnX) (hm_le.trans hnX)) (hm_le.trans hnX)
                    exact Nat.mul_le_mul hfn2 hm3
                  have hmul2 := Nat.mul_le_mul hoff_len (by omega : f.natDegree ^ 2 * m ^ 3 + 1 ≤ X * X * BX3 X + 1)
                  dsimp only [B_st]
                  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hmul2 1)
                simp only [Prog.cost_bind, Prog.cost_pure', add_zero, hp_fold, hm_fold, hN_fold]
                have horb_cost' : (factorOrbitsOfP (f.natDegree * m * m) H₃ b₃).cost O ≤ B_orbf X :=
                  horb_cost
                have hst_cost' : (stepsP (((List.filter (fun blk => blk.any fun idx =>
                    (idxToTriple f.natDegree m idx).1.1 == 0 &&
                      (idxToTriple f.natDegree m idx).2.1 != (idxToTriple f.natDegree m idx).2.2)
                    (Prog.run O (factorOrbitsOfP (f.natDegree * m * m) H₃ b₃))).length *
                    (f.natDegree ^ 2 * m ^ 3 + 1) + 1))).cost O ≤ B_st X := hst_cost
                simp only [B_gr]; omega
            · have hgt1' : (!((Core.giantP hb.1 hb.2).run O).1) = true := by
                simp only [Bool.not_eq_true', Bool.eq_false_iff.2 hgt1]
              rw [hgt1']
              simp only [↓reduceIte, Prog.cost_pure', add_zero]
              have hp_fold : liftComps O_orb (Prog.run O (graphComponentsP Γ)) = parts := rfl
              simp only [hp_fold, B_gr]; omega
          · have hfl' : (((Core.factorQP hb.1).run O).length != 1) = true := by
              rw [bne_iff_ne]; exact hfl
            rw [hfl']
            simp only [↓reduceIte, Prog.cost_pure', add_zero]
            have hp_fold : liftComps O_orb (Prog.run O (graphComponentsP Γ)) = parts := rfl
            simp only [hp_fold, B_gr]; omega
    · change (graphComponentsP Γ).cost O +
        Prog.cost O (if !validBlockPartsB O_orb parts then pure none else _) ≤ B_gr X
      rw [Bool.eq_false_iff.2 hv]
      simp only [Bool.not_false, ↓reduceIte, Prog.cost_pure', add_zero]
      simp only [B_gr]; omega
  have hcost_orb : ∀ O_orb : List (Fin 3 ↪ Fin f.natDegree),
      O_orb.length ≤ BX3 X → (tryF1OrbitP f a O_orb).cost O ≤ B_orb X := by
    intro O_orb hOlen
    simp only [tryF1OrbitP, Prog.cost_bind]
    have hc1 : (tupleOrbitalGraphsP f a 3 (by decide) O_orb).cost O ≤
        Kto * (X ^ 6 + BX3 X + X + 2) ^ Kto := by
      refine (hKto f a O_orb).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have hfn6 : f.natDegree ^ 6 ≤ X ^ 6 := Nat.pow_le_pow_left hnX 6
      omega
    set Gs := (tupleOrbitalGraphsP f a 3 (by decide) O_orb).run O
    have hGs_len : Gs.length ≤ BX3 X * BX3 X := by
      have hlen : Gs.length = O_orb.length * O_orb.length := by
        simp only [Gs, tupleOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.length_map,
          List.length_flatMap]
        have hsum : (O_orb.map fun _ => O_orb.length).sum =
            O_orb.length * O_orb.length := by
          rw [List.map_const', List.sum_replicate, smul_eq_mul]
        exact hsum
      rw [hlen]
      exact Nat.mul_le_mul hOlen hOlen
    have hGs_N : ∀ Γ ∈ Gs, Γ.N = O_orb.length := by
      intro Γ hΓ
      simp only [Gs, tupleOrbitalGraphsP, Prog.run_bind, Prog.run_pure', List.mem_map,
        List.mem_flatMap] at hΓ
      obtain ⟨p, -, rfl⟩ := hΓ
      rfl
    have hc2 : (firstSomeM (tryF1GraphP f a O_orb) Gs).cost O ≤ (BX3 X * BX3 X) * B_gr X :=
      (cost_firstSomeM_le O _ Gs (c := B_gr X) fun Γ hΓ =>
        hcost_gr O_orb Γ hOlen (hGs_N Γ hΓ)).trans (Nat.mul_le_mul_right _ hGs_len)
    exact (Nat.add_le_add hc1 hc2).trans (by simp [B_orb])
  -- Bound f1BranchP
  simp only [f1BranchP, Prog.cost_bind]
  have hco8 : (Core.landauLabP f a (f.natDegree ^ 8)).cost O ≤ KL * (X ^ 8 + X + 2) ^ KL := by
    refine (hKL f a (f.natDegree ^ 8)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have : f.natDegree ^ 8 ≤ X ^ 8 := Nat.pow_le_pow_left hnX 8
    omega
  rcases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with _ | els
  · rw [Prog.cost_bind]
    have hct3 : (Core.tupleOrbP f a 3).cost O ≤ Kt3 * (X ^ 3 + X + 2) ^ Kt3 := by
      refine (hKt3 f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have : f.natDegree ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hnX 3
      omega
    let orbs3 := (Core.tupleOrbP f a 3).run O
    let cands := orbs3.filter fun O_orb =>
      O_orb.Nodup && decide (8 ≤ O_orb.length) && decide (O_orb.length ≤ f.natDegree ^ 3)
    have hcands_len : cands.length ≤ Ks3 * (X ^ 3 + X + 2) ^ Ks3 := by
      have h1 : cands.length ≤ (cands.map List.length).sum := by
        have hlen := List.length_le_sum_of_one_le (cands.map List.length) fun s hs => by
          obtain ⟨O_orb, hO_mem, rfl⟩ := List.mem_map.1 hs
          have hflt := (List.mem_filter.1 hO_mem).2
          have h8 : 8 ≤ O_orb.length := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hflt; exact hflt.1.2
          omega
        rwa [List.length_map] at hlen
      have h2 : (cands.map List.length).sum ≤ (orbs3.map List.length).sum :=
        List.Sublist.sum_le_sum (List.filter_sublist.map List.length) (fun _ _ => Nat.zero_le _)
      have h3 : (orbs3.map List.length).sum ≤ Ks3 * (X ^ 3 + X + 2) ^ Ks3 := by
        refine (hKs3 f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        have : f.natDegree ^ 3 ≤ X ^ 3 := Nat.pow_le_pow_left hnX 3
        omega
      exact h1.trans (h2.trans h3)
    have hcands_elt : ∀ O_orb ∈ cands, O_orb.length ≤ BX3 X := by
      intro O_orb hO_mem
      have hflt := (List.mem_filter.1 hO_mem).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hflt
      have : f.natDegree ^ 3 ≤ BX3 X := by
        rw [show f.natDegree ^ 3 = f.natDegree * f.natDegree * f.natDegree by ring]
        exact Nat.mul_le_mul (Nat.mul_le_mul hnX hnX) hnX
      omega
    have hc_fs : (firstSomeM (tryF1OrbitP f a) cands).cost O ≤
        Ks3 * (X ^ 3 + X + 2) ^ Ks3 * B_orb X :=
      (cost_firstSomeM_le O _ cands (c := B_orb X) fun O_orb hO_mem =>
        hcost_orb O_orb (hcands_elt O_orb hO_mem)).trans (Nat.mul_le_mul_right _ hcands_len)
    have hle : KL * (X ^ 8 + X + 2) ^ KL +
        (Kt3 * (X ^ 3 + X + 2) ^ Kt3 + Ks3 * (X ^ 3 + X + 2) ^ Ks3 * B_orb X) ≤ B_tot X := by
      dsimp [B_tot]; omega
    exact (Nat.add_le_add hco8 (Nat.add_le_add hct3 hc_fs)).trans (hle.trans (hK X))
  · simp only [Prog.cost_pure', add_zero]
    exact hco8.trans (by
      have h1 : KL * (X ^ 8 + X + 2) ^ KL ≤ B_tot X := by simp [B_tot]; omega
      exact h1.trans (hK X))
/-! ## 4. Completeness of f1BranchP and Spec.lean contract -/

theorem partAct_swap_mem_iff {a b m : ℕ} (P : Equipartition a b m) (σ : Perm (Fin m))
    (B : Finset (Fin m)) :
    B ∈ (partAct σ P).1 ↔ ∃ B₀ ∈ P.1, B = B₀.map σ.toEmbedding := by
  simp only [partAct, Finset.mem_image, eq_comm]

private def baseEquipartition (a b m : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m = a * b) :
    Equipartition a b m :=
  ⟨(Finset.univ : Finset (Fin b)).image fun j =>
      (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = j.1, by
    have hinjB : Function.Injective fun j : Fin b =>
        (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = j.1 := by
      intro j₁ j₂ hj
      have ha0 : 0 < a := by omega
      let x₁ : Fin m := ⟨j₁.1 * a, by rw [hm]; nlinarith [j₁.2]⟩
      have hx1 : x₁ ∈ (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = j₁.1 := by
        simp [x₁, Nat.mul_div_left _ ha0]
      have hx2 := congrArg (x₁ ∈ ·) hj
      dsimp only at hx2
      rw [hx2] at hx1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₁, Nat.mul_div_left _ ha0] at hx1
      exact Fin.ext hx1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinjB, Finset.card_fin]
    · intro B hB
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB
      let f : Fin a ↪ Fin m :=
        ⟨fun t => ⟨j.1 * a + t.1, by rw [hm]; nlinarith [j.2, t.2]⟩, fun t₁ t₂ h => by
          have := congrArg Fin.val h
          dsimp only at this
          exact Fin.ext (Nat.add_left_cancel this)⟩
      have himg : (Finset.univ : Finset (Fin m)).filter (fun i => i.1 / a = j.1) =
          Finset.univ.map f := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.ext_iff, f]
        constructor
        · intro hdiv
          refine ⟨⟨i.1 % a, Nat.mod_lt _ (by omega)⟩, ?_⟩
          have := Nat.div_add_mod i.1 a
          rw [hdiv, Nat.mul_comm] at this; exact this
        · rintro ⟨t, hteq⟩
          have ha0 : 0 < a := by omega
          change j.1 * a + t.1 = i.1 at hteq
          rw [← hteq, Nat.add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt t.2, zero_add]
      rw [himg, Finset.card_map, Finset.card_fin]
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_image.1 hB₁
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_image.1 hB₂
      refine Finset.disjoint_left.2 fun i hi1 hi2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
      apply hne
      have hj12 : j₁ = j₂ := Fin.ext (hi1.symm.trans hi2)
      rw [hj12]
    · ext i
      simp only [Finset.mem_sup, id_eq, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_filter, iff_true]
      have hlt : i.1 / a < b := Nat.div_lt_of_lt_mul (by rw [← hm]; exact i.2)
      exact ⟨(Finset.univ : Finset (Fin m)).filter (fun t => t.1 / a = (⟨i.1 / a, hlt⟩ : Fin b).1),
        ⟨⟨i.1 / a, hlt⟩, rfl⟩, by simp⟩⟩

theorem partActHom_injective {a b m : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hm : m = a * b) :
    Function.Injective (partActHom a b m) := by
  rw [injective_iff_map_eq_one]
  intro σ hσ
  apply Equiv.ext
  intro x
  by_contra hx
  have hx' : σ x ≠ x := hx
  let P₀ := baseEquipartition a b m (by omega) (by omega) hm
  have ha0 : 0 < a := by omega
  let x₀ : Fin m := ⟨0, by rw [hm]; nlinarith⟩
  let w₀ : Fin m := ⟨a, by rw [hm]; nlinarith⟩
  let B₀ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = 0
  let B₁ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = 1
  have hB0_mem : B₀ ∈ P₀.1 := Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hB1_mem : B₁ ∈ P₀.1 := Finset.mem_image.2 ⟨⟨1, hb⟩, Finset.mem_univ _, rfl⟩
  have hB1_card : B₁.card = a := P₀.2.2.1 B₁ hB1_mem
  have hx0 : x₀ ∈ B₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_div a⟩
  have hw0 : w₀ ∈ B₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.div_self ha0⟩
  have hx0_ne_w0 : x₀ ≠ w₀ := fun h => by have := congrArg Fin.val h; simp [x₀, w₀] at this; omega
  obtain ⟨w₁, hw1, hw1_ne⟩ : ∃ w₁ ∈ B₁, w₁ ≠ w₀ := by
    have : 1 < B₁.card := by omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 this
    by_cases huw : u = w₀
    · exact ⟨v, hv, fun h => huv (huw.trans h.symm)⟩
    · exact ⟨u, hu, huw⟩
  let τ₁ : Perm (Fin m) := Equiv.swap x₀ x
  let τ₂ : Perm (Fin m) := Equiv.swap (τ₁ w₀) (σ x)
  let τ : Perm (Fin m) := τ₂ * τ₁
  have hτ_x0 : τ x₀ = x := by
    simp only [τ, τ₁, τ₂, Perm.mul_apply, Equiv.swap_apply_left]
    have hne1 : Equiv.swap x₀ x w₀ ≠ x := fun h =>
      hx0_ne_w0 (((Equiv.swap x₀ x).injective (h.trans (Equiv.swap_apply_left x₀ x).symm)).symm)
    exact Equiv.swap_apply_of_ne_of_ne hne1.symm (Ne.symm hx')
  have hτ_w0 : τ w₀ = σ x := by simp only [τ, Perm.mul_apply, τ₂, Equiv.swap_apply_left]
  let P := partAct τ P₀
  have hP_fix : partAct σ P = P := by
    have h1 := congrArg (fun φ => φ P) hσ; simpa [partActHom] using h1
  let A₀ := B₀.map τ.toEmbedding
  let A₁ := B₁.map τ.toEmbedding
  have hA0_mem : A₀ ∈ P.1 := Finset.mem_image.2 ⟨B₀, hB0_mem, rfl⟩
  have hA1_mem : A₁ ∈ P.1 := Finset.mem_image.2 ⟨B₁, hB1_mem, rfl⟩
  have hA0_disj_A1 : Disjoint A₀ A₁ := P.2.2.2.1 _ hA0_mem _ hA1_mem (fun h => by
    have := Finset.map_injective τ.toEmbedding h
    have : x₀ ∈ B₁ := this ▸ hx0
    simp [B₁, x₀] at this)
  have hx_A0 : x ∈ A₀ := Finset.mem_map.2 ⟨x₀, hx0, hτ_x0⟩
  have hσx_A1 : σ x ∈ A₁ := Finset.mem_map.2 ⟨w₀, hw0, hτ_w0⟩
  have hσA0_mem : A₀.map σ.toEmbedding ∈ P.1 := by
    rw [← hP_fix]; exact (partAct_swap_mem_iff P σ _).2 ⟨A₀, hA0_mem, rfl⟩
  have hσA0_eq_A1 : A₀.map σ.toEmbedding = A₁ := by
    by_contra hne
    exact Finset.disjoint_left.1 (P.2.2.2.1 _ hσA0_mem _ hA1_mem hne)
      (Finset.mem_map.2 ⟨x, hx_A0, rfl⟩) hσx_A1
  let w' := τ w₁
  have hw'_A1 : w' ∈ A₁ := Finset.mem_map.2 ⟨w₁, hw1, rfl⟩
  have hw'_ne_σx : w' ≠ σ x := fun h => hw1_ne (τ.injective (h.trans hτ_w0.symm))
  let P' := partAct (Equiv.swap x w') P
  have hP'_fix : partAct σ P' = P' := by
    have h1 := congrArg (fun φ => φ P') hσ; simpa [partActHom] using h1
  let A₀' := A₀.map (Equiv.swap x w').toEmbedding
  have hA0'_mem : A₀' ∈ P'.1 := (partAct_swap_mem_iff P (Equiv.swap x w') _).2 ⟨A₀, hA0_mem, rfl⟩
  have hσA0'_mem : A₀'.map σ.toEmbedding ∈ P'.1 := by
    rw [← hP'_fix]; exact (partAct_swap_mem_iff P' σ _).2 ⟨A₀', hA0'_mem, rfl⟩
  have hw'_in_A0' : w' ∈ A₀' := Finset.mem_map.2 ⟨x, hx_A0, Equiv.swap_apply_left _ _⟩
  have hw'_in_σA0' : w' ∈ A₀'.map σ.toEmbedding := by
    have hmem_A1 : w' ∈ A₁ := hw'_A1
    rw [← hσA0_eq_A1] at hmem_A1
    obtain ⟨u, huA0, hu_eq⟩ := Finset.mem_map.1 hmem_A1
    have hux : u ≠ x := fun h => hw'_ne_σx (hu_eq.symm.trans (by simp [h]))
    have huw' : u ≠ w' := fun h => Finset.disjoint_left.1 hA0_disj_A1 huA0 (h ▸ hw'_A1)
    have hu_A0' : u ∈ A₀' := Finset.mem_map.2 ⟨u, huA0, Equiv.swap_apply_of_ne_of_ne hux huw'⟩
    exact Finset.mem_map.2 ⟨u, hu_A0', hu_eq⟩
  have hσA0'_eq_A0' : A₀'.map σ.toEmbedding = A₀' := by
    by_contra hne
    exact Finset.disjoint_left.1 (P'.2.2.2.1 _ hσA0'_mem _ hA0'_mem hne) hw'_in_σA0' hw'_in_A0'
  have hsub : A₁.erase (σ x) ⊆ ({w'} : Finset (Fin m)) := by
    intro y hy
    obtain ⟨hyne, hyA1⟩ := Finset.mem_erase.1 hy
    have hy_σA0 : y ∈ A₀.map σ.toEmbedding := hσA0_eq_A1.symm ▸ hyA1
    obtain ⟨u, huA0, rfl⟩ := Finset.mem_map.1 hy_σA0
    have hux : u ≠ x := fun h => hyne (by simp [h])
    have huw' : u ≠ w' := fun h => Finset.disjoint_left.1 hA0_disj_A1 huA0 (h ▸ hw'_A1)
    have hu_A0' : u ∈ A₀' := Finset.mem_map.2 ⟨u, huA0, Equiv.swap_apply_of_ne_of_ne hux huw'⟩
    have hσu_A0' : σ u ∈ A₀' := hσA0'_eq_A0' ▸ (Finset.mem_map.2 ⟨u, hu_A0', rfl⟩)
    obtain ⟨v, hvA0, hv_eq⟩ := Finset.mem_map.1 hσu_A0'
    dsimp only [Equiv.coe_toEmbedding] at hv_eq
    by_cases hvx : v = x
    · rw [hvx, Equiv.swap_apply_left] at hv_eq; simp [hv_eq]
    · have hvw' : v ≠ w' := fun h => Finset.disjoint_left.1 hA0_disj_A1 hvA0 (h ▸ hw'_A1)
      rw [Equiv.swap_apply_of_ne_of_ne hvx hvw'] at hv_eq
      exact absurd hvA0 (hv_eq ▸ fun hvA0' => Finset.disjoint_left.1 hA0_disj_A1 hvA0' hyA1)
  have hcard := Finset.card_le_card hsub
  have her : (A₁.erase (σ x)).card = a - 1 := by
    rw [Finset.card_erase_of_mem hσx_A1, Finset.card_map, hB1_card]
  have hw1_card : ({w'} : Finset (Fin m)).card = 1 := Finset.card_singleton w'
  omega

open Classical in
theorem card_le_equipartition {a b m : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hm : m = a * b) :
    m ≤ Fintype.card (Equipartition a b m) := by
  let P₀ := baseEquipartition a b m (by omega) (by omega) hm
  have ha0 : 0 < a := by omega
  let x₀ : Fin m := ⟨0, by rw [hm]; nlinarith⟩
  let w₀ : Fin m := ⟨a, by rw [hm]; nlinarith⟩
  let B₀ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = 0
  let B₁ : Finset (Fin m) := (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = 1
  have hB0_mem : B₀ ∈ P₀.1 := Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
  have hB1_mem : B₁ ∈ P₀.1 := Finset.mem_image.2 ⟨⟨1, hb⟩, Finset.mem_univ _, rfl⟩
  have hB0_card : B₀.card = a := P₀.2.2.1 B₀ hB0_mem
  have hx0 : x₀ ∈ B₀ := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.zero_div a⟩
  have hw0 : w₀ ∈ B₁ := Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.div_self ha0⟩
  have hB0_disj_B1 : Disjoint B₀ B₁ := P₀.2.2.2.1 _ hB0_mem _ hB1_mem (fun h => by
    have : x₀ ∈ B₁ := h ▸ hx0; simp [B₁, x₀] at this)
  let f : Fin m → Equipartition a b m := fun x =>
    if x = x₀ then P₀
    else if x ∈ B₀ then partAct (Equiv.swap x w₀) P₀
    else partAct (Equiv.swap x₀ x) P₀
  let blkOf : Equipartition a b m → Fin m → Finset (Fin m) := fun P z =>
    (P.1.filter fun B => z ∈ B).sup id
  have hblk_spec : ∀ (P : Equipartition a b m) (z : Fin m) (B : Finset (Fin m)),
      B ∈ P.1 → z ∈ B → blkOf P z = B := by
    intro P z B hB hzB
    have heq : P.1.filter (fun B' => z ∈ B') = {B} := by
      ext B'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hB', hzB'⟩
        by_contra hne
        exact Finset.disjoint_left.1 (P.2.2.2.1 _ hB' _ hB hne) hzB' hzB
      · rintro rfl; exact ⟨hB, hzB⟩
    simp [blkOf, heq]
  let S : Equipartition a b m → Finset (Finset (Fin m)) := fun P =>
    P.1.filter fun B => x₀ ∉ B ∧ (B ∩ B₀).card = a - 1
  have hS_eq : ∀ x : Fin m,
      (x ∈ B₀ → S (f x) = ∅) ∧
      (x ∉ B₀ → S (f x) = {B₀.map (Equiv.swap x₀ x).toEmbedding}) := by
    intro x
    refine ⟨fun hxB0 => ?_, fun hxnot => ?_⟩
    · by_cases hxx0 : x = x₀
      · simp only [f, if_pos hxx0, S]
        ext B
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hB hx0n
        have hdisj : Disjoint B B₀ := P₀.2.2.2.1 _ hB _ hB0_mem (fun h => hx0n (h ▸ hx0))
        rw [Finset.disjoint_iff_inter_eq_empty.1 hdisj]; simp; omega
      · have hxw : x ≠ w₀ := fun h => Finset.disjoint_left.1 hB0_disj_B1 hxB0 (h ▸ hw0)
        simp only [f, if_neg hxx0, if_pos hxB0, S]
        ext B
        simp only [Finset.mem_filter, partAct_swap_mem_iff, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨B', hB', rfl⟩ hx0n
        by_cases hB'0 : B' = B₀
        · subst hB'0
          exfalso; apply hx0n
          exact Finset.mem_map.2 ⟨x₀, hx0, Equiv.swap_apply_of_ne_of_ne (Ne.symm hxx0)
            (fun h => Finset.disjoint_left.1 hB0_disj_B1 hx0 (h ▸ hw0))⟩
        · by_cases hB'1 : B' = B₁
          · subst hB'1
            have hinter : B₁.map (Equiv.swap x w₀).toEmbedding ∩ B₀ = {x} := by
              ext y
              simp only [Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_singleton]
              constructor
              · intro hy
                obtain ⟨z, hzB1, rfl⟩ := hy.1
                have hsw := hy.2
                by_cases hzw : z = w₀
                · rw [hzw, Equiv.swap_apply_right]
                · have hzx : z ≠ x := fun h => Finset.disjoint_left.1 hB0_disj_B1 hxB0 (h ▸ hzB1)
                  rw [Equiv.swap_apply_of_ne_of_ne hzx hzw] at hsw
                  exact absurd hsw (Finset.disjoint_left.1 hB0_disj_B1.symm hzB1)
              · rintro rfl; exact ⟨⟨w₀, hw0, Equiv.swap_apply_right _ _⟩, hxB0⟩
            rw [hinter, Finset.card_singleton]; omega
          · have hdisj0 : Disjoint B' B₀ := P₀.2.2.2.1 _ hB' _ hB0_mem hB'0
            have hdisj1 : Disjoint B' B₁ := P₀.2.2.2.1 _ hB' _ hB1_mem hB'1
            have hinter : B'.map (Equiv.swap x w₀).toEmbedding ∩ B₀ = ∅ := by
              rw [Finset.disjoint_iff_inter_eq_empty.1]
              refine Finset.disjoint_left.2 fun y hy1 hy2 => ?_
              obtain ⟨z, hzB', hzeq⟩ := Finset.mem_map.1 hy1
              dsimp only [Equiv.coe_toEmbedding] at hzeq; subst hzeq
              have hzx : z ≠ x := fun h => Finset.disjoint_left.1 hdisj0 hzB' (h ▸ hxB0)
              have hzw : z ≠ w₀ := fun h => Finset.disjoint_left.1 hdisj1 hzB' (h ▸ hw0)
              rw [Equiv.swap_apply_of_ne_of_ne hzx hzw] at hy2
              exact Finset.disjoint_left.1 hdisj0 hzB' hy2
            rw [hinter, Finset.card_empty]; omega
    · have hnx0 : x ≠ x₀ := fun h => hxnot (h ▸ hx0)
      simp only [f, if_neg hnx0, if_neg hxnot, S]
      let A₀ := B₀.map (Equiv.swap x₀ x).toEmbedding
      have hx0_notin_A0 : x₀ ∉ A₀ := by
        simp only [A₀, Finset.mem_map, Equiv.coe_toEmbedding]
        rintro ⟨z, hzB0, hz⟩
        have hzx : z ≠ x := fun h => hxnot (h ▸ hzB0)
        by_cases hzx0 : z = x₀
        · rw [hzx0, Equiv.swap_apply_left] at hz; exact hnx0 hz
        · rw [Equiv.swap_apply_of_ne_of_ne hzx0 hzx] at hz; exact hzx0 hz
      have hinter_A0 : A₀ ∩ B₀ = B₀.erase x₀ := by
        ext y
        simp only [A₀, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase]
        constructor
        · intro hy
          obtain ⟨z, hzB0, rfl⟩ := hy.1
          have hsw := hy.2
          have hzx : z ≠ x := fun h => hxnot (h ▸ hzB0)
          by_cases hzx0 : z = x₀
          · rw [hzx0, Equiv.swap_apply_left] at hsw; exact absurd hsw hxnot
          · rw [Equiv.swap_apply_of_ne_of_ne hzx0 hzx] at hsw ⊢; exact ⟨hzx0, hsw⟩
        · rintro ⟨hyx0, hyB0⟩
          have hyx : y ≠ x := fun h => hxnot (h ▸ hyB0)
          exact ⟨⟨y, hyB0, Equiv.swap_apply_of_ne_of_ne hyx0 hyx⟩, hyB0⟩
      ext B
      simp only [Finset.mem_filter, partAct_swap_mem_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨B', hB', rfl⟩, hx0n, hcard⟩
        by_cases hB'0 : B' = B₀
        · subst hB'0; rfl
        · exfalso
          have hdisj : Disjoint B' B₀ := P₀.2.2.2.1 _ hB' _ hB0_mem hB'0
          have hinter_sub : B'.map (Equiv.swap x₀ x).toEmbedding ∩ B₀ ⊆ {x₀} := by
            intro y hy
            obtain ⟨hy1, hyB0⟩ := Finset.mem_inter.1 hy
            obtain ⟨z, hzB', hzeq⟩ := Finset.mem_map.1 hy1
            dsimp only [Equiv.coe_toEmbedding] at hzeq; subst hzeq
            have hzx0 : z ≠ x₀ := fun h => Finset.disjoint_left.1 hdisj hzB' (h ▸ hx0)
            by_cases hzx : z = x
            · rw [hzx, Equiv.swap_apply_right]; simp
            · rw [Equiv.swap_apply_of_ne_of_ne hzx0 hzx] at hyB0
              exact absurd hyB0 (Finset.disjoint_left.1 hdisj hzB')
          have hle := Finset.card_le_card hinter_sub
          simp only [Finset.card_singleton] at hle
          omega
      · rintro rfl
        refine ⟨⟨B₀, hB0_mem, rfl⟩, hx0_notin_A0, ?_⟩
        rw [hinter_A0, Finset.card_erase_of_mem hx0, hB0_card]
  have hinter_x : ∀ x ∈ B₀, x ≠ x₀ → blkOf (f x) x₀ ∩ B₀ = B₀.erase x := by
    intro x hxB0 hnx
    simp only [f, if_neg hnx, if_pos hxB0]
    let Ax := B₀.map (Equiv.swap x w₀).toEmbedding
    have hAx_mem : Ax ∈ (partAct (Equiv.swap x w₀) P₀).1 :=
      (partAct_swap_mem_iff P₀ (Equiv.swap x w₀) _).2 ⟨B₀, hB0_mem, rfl⟩
    have hx0_Ax : x₀ ∈ Ax := Finset.mem_map.2 ⟨x₀, hx0, Equiv.swap_apply_of_ne_of_ne (Ne.symm hnx)
      (fun h => Finset.disjoint_left.1 hB0_disj_B1 hx0 (h ▸ hw0))⟩
    rw [hblk_spec _ x₀ Ax hAx_mem hx0_Ax]
    ext y; simp only [Ax, Finset.mem_inter, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase]
    constructor
    · intro hy
      obtain ⟨z, hzB0, rfl⟩ := hy.1
      have hsw := hy.2
      have hzx : z ≠ x := fun h => by
        rw [h, Equiv.swap_apply_left] at hsw
        exact Finset.disjoint_left.1 hB0_disj_B1 hsw hw0
      have hzw : z ≠ w₀ := fun h => Finset.disjoint_left.1 hB0_disj_B1 hzB0 (h ▸ hw0)
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzw] at hsw ⊢; exact ⟨hzx, hsw⟩
    · rintro ⟨hyx, hyB0⟩
      have hyw : y ≠ w₀ := fun h => Finset.disjoint_left.1 hB0_disj_B1 hyB0 (h ▸ hw0)
      exact ⟨⟨y, hyB0, Equiv.swap_apply_of_ne_of_ne hyx hyw⟩, hyB0⟩
  have hf_inj : Function.Injective f := by
    intro x₁ x₂ heq
    by_cases hx1B : x₁ ∈ B₀ <;> by_cases hx2B : x₂ ∈ B₀
    · have hblk_eq : blkOf (f x₁) x₀ ∩ B₀ = blkOf (f x₂) x₀ ∩ B₀ := by rw [heq]
      by_cases h1 : x₁ = x₀ <;> by_cases h2 : x₂ = x₀
      · exact h1.trans h2.symm
      · exfalso
        have hw1 : (blkOf (f x₁) x₀ ∩ B₀).card = a := by
          simp only [f, if_pos h1]; rw [hblk_spec P₀ x₀ B₀ hB0_mem hx0, Finset.inter_self, hB0_card]
        have hw2 : (blkOf (f x₂) x₀ ∩ B₀).card = a - 1 := by
          rw [hinter_x x₂ hx2B h2, Finset.card_erase_of_mem hx2B, hB0_card]
        rw [hblk_eq] at hw1; omega
      · exfalso
        have hw2 : (blkOf (f x₂) x₀ ∩ B₀).card = a := by
          simp only [f, if_pos h2]; rw [hblk_spec P₀ x₀ B₀ hB0_mem hx0, Finset.inter_self, hB0_card]
        have hw1 : (blkOf (f x₁) x₀ ∩ B₀).card = a - 1 := by
          rw [hinter_x x₁ hx1B h1, Finset.card_erase_of_mem hx1B, hB0_card]
        rw [hblk_eq] at hw1; omega
      · rw [hinter_x x₁ hx1B h1, hinter_x x₂ hx2B h2] at hblk_eq
        by_contra hne
        have hx2_in : x₂ ∈ B₀.erase x₁ := Finset.mem_erase.2 ⟨Ne.symm hne, hx2B⟩
        rw [hblk_eq] at hx2_in
        exact (Finset.mem_erase.1 hx2_in).1 rfl
    · exfalso
      have hs1 := (hS_eq x₁).1 hx1B
      have hs2 := (hS_eq x₂).2 hx2B
      rw [heq, hs2] at hs1
      simp at hs1
    · exfalso
      have hs1 := (hS_eq x₁).2 hx1B
      have hs2 := (hS_eq x₂).1 hx2B
      rw [heq, hs2] at hs1
      simp at hs1
    · have hs_eq : S (f x₁) = S (f x₂) := by rw [heq]
      rw [(hS_eq x₁).2 hx1B, (hS_eq x₂).2 hx2B, Finset.singleton_inj] at hs_eq
      have hx1_in : x₁ ∈ B₀.map (Equiv.swap x₀ x₁).toEmbedding :=
        Finset.mem_map.2 ⟨x₀, hx0, Equiv.swap_apply_left _ _⟩
      rw [hs_eq] at hx1_in
      obtain ⟨z, hzB0, hz⟩ := Finset.mem_map.1 hx1_in
      dsimp only [Equiv.coe_toEmbedding] at hz
      have hzx2 : z ≠ x₂ := fun h => hx2B (h ▸ hzB0)
      by_cases hzx0 : z = x₀
      · rw [hzx0, Equiv.swap_apply_left] at hz; exact hz.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hzx0 hzx2] at hz
        exact absurd (hz ▸ hzB0) hx1B
  simpa using Fintype.card_le_of_injective f hf_inj
private def c3 {α : Type*} [DecidableEq α] (a b c : α) : Perm α :=
  Equiv.swap a c * Equiv.swap a b

private theorem c3_inv {α : Type*} [DecidableEq α] (a b c : α) : (c3 a b c)⁻¹ = c3 a c b := by
  simp [c3, mul_inv_rev]

private theorem c3_mem_alternating {α : Type*} [DecidableEq α] [Fintype α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) : c3 a b c ∈ alternatingGroup α :=
  Perm.mul_mem_alternatingGroup_of_isSwap ⟨a, c, hac, rfl⟩ ⟨a, b, hab, rfl⟩

private theorem finRotate_bit1_mem_alternatingGroup {r : ℕ} :
    finRotate (2 * r + 1) ∈ alternatingGroup (Fin (2 * r + 1)) := by
  rw [Perm.mem_alternatingGroup]
  simp [pow_mul]

private theorem finRotate_apply_lt {k t : ℕ} (hk : 2 ≤ k) (ht : t + 1 < k) :
    (finRotate k ⟨t, by omega⟩).1 = t + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hlt := finRotate_of_lt (n := n) (k := t) (Nat.lt_of_succ_lt_succ ht)
  exact congrArg Fin.val hlt

private theorem swap_conj {α : Type*} [DecidableEq α] (σ : Perm α) (a b : α) :
    σ * Equiv.swap a b * σ⁻¹ = Equiv.swap (σ a) (σ b) := by
  ext z
  rw [← σ.apply_symm_apply z]
  simp only [Perm.mul_apply, Equiv.swap_apply_def]
  split_ifs with h1 h2 h3 h4 <;> simp_all

private theorem c3_conj {α : Type*} [DecidableEq α] (σ : Perm α) (a b c : α) :
    σ * c3 a b c * σ⁻¹ = c3 (σ a) (σ b) (σ c) := by
  calc σ * (Equiv.swap a c * Equiv.swap a b) * σ⁻¹
      = (σ * Equiv.swap a c * σ⁻¹) * (σ * Equiv.swap a b * σ⁻¹) := by group
    _ = Equiv.swap (σ a) (σ c) * Equiv.swap (σ a) (σ b) := by rw [swap_conj, swap_conj]
    _ = c3 (σ a) (σ b) (σ c) := rfl

private theorem c3_cycle {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : c3 a b c = c3 b c a := by
  ext z
  by_cases ha : z = a <;> by_cases hb : z = b <;> by_cases hc : z = c <;>
    simp_all [c3, Equiv.swap_apply_def, eq_comm]

private theorem c3_conj_star {α : Type*} [DecidableEq α] {u₀ u₁ x y : α}
    (h01 : u₀ ≠ u₁) (h0x : u₀ ≠ x) (h0y : u₀ ≠ y) (h1x : u₁ ≠ x) (h1y : u₁ ≠ y) (hxy : x ≠ y) :
    c3 u₀ u₁ x * (c3 u₀ x u₁ * c3 u₀ u₁ y) * (c3 u₀ u₁ x)⁻¹ = c3 u₀ x y := by
  ext z
  by_cases h0 : z = u₀ <;> by_cases h1 : z = u₁ <;> by_cases hx : z = x <;> by_cases hy : z = y <;>
    simp [c3, Perm.mul_apply, mul_inv_rev, Equiv.swap_inv, Equiv.swap_apply_def, h0, h1, hx, hy,
      h01, h0x, h0y, h1x, h1y, hxy, h01.symm, h0x.symm, h0y.symm, h1x.symm, h1y.symm, hxy.symm]

private theorem c3_from_star {α : Type*} [DecidableEq α] {u₀ x y z : α}
    (h0x : u₀ ≠ x) (h0y : u₀ ≠ y) (h0z : u₀ ≠ z) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    c3 u₀ z x * c3 u₀ x y = c3 x y z := by
  ext w
  by_cases h0 : w = u₀ <;> by_cases hx : w = x <;> by_cases hy : w = y <;> by_cases hz : w = z <;>
    simp [c3, Perm.mul_apply, Equiv.swap_apply_def, h0, hx, hy, hz,
      h0x, h0y, h0z, hxy, hyz, hxz, h0x.symm, h0y.symm, h0z.symm, hxy.symm, hyz.symm, hxz.symm]

private theorem three_cycles_gen_alternating_of_star {k : ℕ}
    (H : Subgroup (Perm (Fin k))) (u₀ u₁ : Fin k) (h01 : u₀ ≠ u₁)
    (hstar : ∀ j : Fin k, j ≠ u₀ → j ≠ u₁ → c3 u₀ u₁ j ∈ H) :
    alternatingGroup (Fin k) ≤ H := by
  have h0xy : ∀ x y : Fin k, x ≠ u₀ → y ≠ u₀ → x ≠ y → c3 u₀ x y ∈ H := by
    intro x y hx0 hy0 hxy
    by_cases hx1 : x = u₁
    · subst hx1; exact hstar y hy0 hxy.symm
    · by_cases hy1 : y = u₁
      · subst hy1; rw [← c3_inv]; exact H.inv_mem (hstar x hx0 hxy)
      · rw [← c3_conj_star h01 hx0.symm hy0.symm (Ne.symm hx1) (Ne.symm hy1) hxy]
        have hx := hstar x hx0 hx1
        have hxi := H.inv_mem hx
        rw [c3_inv] at hxi
        exact H.mul_mem (H.mul_mem hx (H.mul_mem hxi (hstar y hy0 hy1))) (H.inv_mem hx)
  have hall_c3 : ∀ x y z : Fin k, x ≠ y → y ≠ z → x ≠ z → c3 x y z ∈ H := by
    intro x y z hxy hyz hxz
    by_cases hx0 : x = u₀
    · subst hx0; exact h0xy y z hxy.symm hxz.symm hyz
    · by_cases hy0 : y = u₀
      · subst hy0; rw [c3_cycle hxy hyz hxz]; exact h0xy z x hyz.symm hxy hxz.symm
      · by_cases hz0 : z = u₀
        · subst hz0; rw [← c3_cycle hxz.symm hxy hyz.symm]; exact h0xy x y hx0 hy0 hxy
        · rw [← c3_from_star (Ne.symm hx0) (Ne.symm hy0) (Ne.symm hz0) hxy hyz hxz]
          exact H.mul_mem (h0xy z x hz0 hx0 hxz.symm) (h0xy x y hx0 hy0 hxy)
  rw [← closure_dswapGens, Subgroup.closure_le]
  rintro g hg
  obtain ⟨a, b, c, d, hab, hcd, rfl⟩ := (mem_dswapGens (n := k)).1 hg
  by_cases hac : a = c
  · subst hac
    by_cases hbd : b = d
    · subst hbd; simp [H.one_mem]
    · exact hall_c3 a d b hcd (Ne.symm hbd) hab
  · by_cases had : a = d
    · subst had
      by_cases hbc : b = c
      · subst hbc; simp [Equiv.swap_comm, H.one_mem]
      · rw [show Equiv.swap a b * Equiv.swap c a = c3 a c b by rw [Equiv.swap_comm c a]; rfl]
        exact hall_c3 a c b (Ne.symm hcd) (Ne.symm hbc) hab
    · by_cases hbc : b = c
      · subst hbc
        rw [show Equiv.swap a b * Equiv.swap b d = c3 b d a by rw [Equiv.swap_comm a b]; rfl]
        exact hall_c3 b d a hcd (Ne.symm had) (Ne.symm hab)
      · by_cases hbd : b = d
        · subst hbd
          rw [show Equiv.swap a b * Equiv.swap c b = c3 b c a by
            rw [Equiv.swap_comm a b, Equiv.swap_comm c b]; rfl]
          exact hall_c3 b c a (Ne.symm hcd) (Ne.symm hac) (Ne.symm hab)
        · have heq2 : Equiv.swap a c * Equiv.swap c d = c3 a c d := by
            ext w; simp only [c3, Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> simp_all
          rw [show Equiv.swap a b * Equiv.swap c d =
              (Equiv.swap a b * Equiv.swap a c) * (Equiv.swap a c * Equiv.swap c d) by
                rw [mul_assoc, ← mul_assoc (Equiv.swap a c), Equiv.swap_mul_self, one_mul]]
          rw [show Equiv.swap a b * Equiv.swap a c = c3 a c b from rfl, heq2]
          exact H.mul_mem (hall_c3 a c b hac (Ne.symm hbc) hab) (hall_c3 a c d hac hcd had)

private theorem c3_mem_of_full_cycle {k : ℕ} (hk : 5 ≤ k) (H : Subgroup (Perm (Fin k)))
    (hc3 : c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ∈ H)
    (hconj_rot : ∀ y ∈ H, finRotate k * y * (finRotate k)⁻¹ ∈ H) :
    alternatingGroup (Fin k) ≤ H := by
  have hpow : ∀ (j t : ℕ) (hjt : t + j < k),
      ((finRotate k) ^ j) ⟨t, by omega⟩ = ⟨t + j, hjt⟩ := by
    intro j
    induction j with
    | zero => intro t hjt; simp
    | succ j ih =>
      intro t hjt
      rw [pow_succ', Perm.mul_apply, ih t (by omega)]
      exact Fin.ext (finRotate_apply_lt (by omega) hjt)
  have hpow_conj : ∀ j : ℕ, ∀ y ∈ H, (finRotate k) ^ j * y * ((finRotate k) ^ j)⁻¹ ∈ H := by
    intro j y hy
    induction j generalizing y with
    | zero => simpa using hy
    | succ j ih =>
      have h1 := hconj_rot _ (ih y hy)
      have h2 : (finRotate k) ^ (j + 1) * y * ((finRotate k) ^ (j + 1))⁻¹ =
          finRotate k * ((finRotate k) ^ j * y * ((finRotate k) ^ j)⁻¹) * (finRotate k)⁻¹ := by
        rw [pow_succ', mul_inv_rev]; group
      rwa [h2]
  have hconsec : ∀ (j : ℕ) (hj : j + 2 < k),
      c3 ⟨j, by omega⟩ ⟨j + 1, by omega⟩ ⟨j + 2, hj⟩ ∈ H := by
    intro j hj
    have hconj := hpow_conj j _ hc3
    rw [c3_conj, hpow j 0 (by omega), hpow j 1 (by omega), hpow j 2 (by omega)] at hconj
    simpa only [Nat.zero_add, Nat.add_comm 1 j, Nat.add_comm 2 j] using hconj
  have hall : ∀ j : ℕ, 2 ≤ j → ∀ (hj : j < k),
      c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j, hj⟩ ∈ H := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj2 hj
      by_cases hj2' : j = 2
      · subst hj2'; exact hc3
      · by_cases hj3 : j = 3
        · subst hj3
          have h123 := hconsec 1 (by omega)
          have h021 : c3 (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩ ⟨1, by omega⟩ ∈ H := by
            rw [← c3_inv]; exact H.inv_mem hc3
          have h013 : c3 (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨3, hj⟩ ∈ H := by
            have hid : c3 (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩ ⟨1, by omega⟩ *
                c3 ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ ⟨1 + 2, hj⟩ *
                (c3 ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩)⁻¹ =
                c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, hj⟩ := by
              rw [c3_conj]
              have s1 : c3 (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
                rw [c3, Perm.mul_apply,
                  show Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ from
                    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
                  Equiv.swap_apply_right]
              have s2 : c3 (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨1 + 1, by omega⟩ = ⟨1, by omega⟩ := by
                rw [c3, Perm.mul_apply,
                  show (⟨1 + 1, by omega⟩ : Fin k) = ⟨2, by omega⟩ from rfl,
                  Equiv.swap_apply_right, Equiv.swap_apply_left]
              have s3 : c3 (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩ ⟨1, by omega⟩ ⟨1 + 2, hj⟩ = ⟨3, hj⟩ := by
                rw [c3, Perm.mul_apply,
                  show Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩ ⟨1 + 2, hj⟩ = ⟨3, hj⟩ from
                    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
                  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])]
              rw [s1, s2, s3]
            rw [← hid]
            exact H.mul_mem (H.mul_mem h021 h123) (H.inv_mem h021)
          exact h013
        · have hj4 : 4 ≤ j := by omega
          have hjm2 := ih (j - 2) (by omega) (by omega) (by omega)
          have hjm1 := ih (j - 1) (by omega) (by omega) (by omega)
          have hcon := hconsec (j - 2) (by omega)
          have hcon' : c3 (⟨j - 2, by omega⟩ : Fin k) ⟨j - 1, by omega⟩ ⟨j, hj⟩ ∈ H := by
            convert hcon using 2 <;> (apply Fin.ext; dsimp; omega)
          have hstep1 : c3 (⟨1, by omega⟩ : Fin k) ⟨j - 1, by omega⟩ ⟨j, hj⟩ ∈ H := by
            have hid : (c3 (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨j - 2, by omega⟩)⁻¹ *
                c3 ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ ⟨j, hj⟩ *
                ((c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j - 2, by omega⟩)⁻¹)⁻¹ =
                c3 ⟨1, by omega⟩ ⟨j - 1, by omega⟩ ⟨j, hj⟩ := by
              rw [c3_conj, c3_inv]
              have s1 : c3 (⟨0, by omega⟩ : Fin k) ⟨j - 2, by omega⟩ ⟨1, by omega⟩ ⟨j - 2, by omega⟩ = ⟨1, by omega⟩ := by
                rw [c3, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
              have s2 : c3 (⟨0, by omega⟩ : Fin k) ⟨j - 2, by omega⟩ ⟨1, by omega⟩ ⟨j - 1, by omega⟩ = ⟨j - 1, by omega⟩ := by
                rw [c3, Perm.mul_apply,
                  show Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨j - 2, by omega⟩ ⟨j - 1, by omega⟩ = ⟨j - 1, by omega⟩ from
                    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
                  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
              have s3 : c3 (⟨0, by omega⟩ : Fin k) ⟨j - 2, by omega⟩ ⟨1, by omega⟩ ⟨j, hj⟩ = ⟨j, hj⟩ := by
                rw [c3, Perm.mul_apply,
                  show Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨j - 2, by omega⟩ ⟨j, hj⟩ = ⟨j, hj⟩ from
                    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
                  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
              rw [s1, s2, s3]
            rw [← hid]
            exact H.mul_mem (H.mul_mem (H.inv_mem hjm2) hcon') (H.inv_mem (H.inv_mem hjm2))
          have hstep2 : c3 (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨j, hj⟩ ∈ H := by
            have hid : (c3 (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨j - 1, by omega⟩)⁻¹ *
                c3 ⟨1, by omega⟩ ⟨j - 1, by omega⟩ ⟨j, hj⟩ *
                ((c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j - 1, by omega⟩)⁻¹)⁻¹ =
                c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j, hj⟩ := by
              rw [c3_conj, c3_inv]
              have s1 : c3 (⟨0, by omega⟩ : Fin k) ⟨j - 1, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
                rw [c3, Perm.mul_apply,
                  show Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨j - 1, by omega⟩ ⟨1, by omega⟩ = ⟨1, by omega⟩ from
                    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega),
                  Equiv.swap_apply_right]
              have s2 : c3 (⟨0, by omega⟩ : Fin k) ⟨j - 1, by omega⟩ ⟨1, by omega⟩ ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ := by
                rw [c3, Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
              have s3 : c3 (⟨0, by omega⟩ : Fin k) ⟨j - 1, by omega⟩ ⟨1, by omega⟩ ⟨j, hj⟩ = ⟨j, hj⟩ := by
                rw [c3, Perm.mul_apply,
                  show Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨j - 1, by omega⟩ ⟨j, hj⟩ = ⟨j, hj⟩ from
                    Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega),
                  Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
              rw [s1, s2, s3]
            rw [← hid]
            exact H.mul_mem (H.mul_mem (H.inv_mem hjm1) hstep1) (H.inv_mem (H.inv_mem hjm1))
          exact hstep2
  refine three_cycles_gen_alternating_of_star H ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) ?_
  intro j hj0 hj1
  have hj2 : 2 ≤ j.1 := by
    have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
    have : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
    omega
  exact hall j.1 hj2 j.2

private theorem c3_mem_of_cycle_even_aux {k : ℕ} (hk : 5 ≤ k) (H : Subgroup (Perm (Fin k)))
    (hc3 : c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ∈ H)
    (hconsec : ∀ j : Fin k, 1 ≤ j.1 → (hlt : j.1 + 1 < k) →
      c3 ⟨0, by omega⟩ ⟨j.1, j.2⟩ ⟨j.1 + 1, hlt⟩ ∈ H) :
    alternatingGroup (Fin k) ≤ H := by
  have hall : ∀ j : ℕ, 2 ≤ j → ∀ hj : j < k, c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j, hj⟩ ∈ H := by
    intro j
    induction j with
    | zero => intro h2; omega
    | succ j ih =>
      intro hj2 hjlt
      by_cases hj1 : j = 1
      · subst hj1; exact hc3
      · have hj_ge2 : 2 ≤ j := by omega
        have hprev := ih hj_ge2 (by omega)
        have hstep := hconsec ⟨j, by omega⟩ (Nat.le_trans (by decide : 1 ≤ 2) hj_ge2) hjlt
        have hid : c3 (⟨0, by omega⟩ : Fin k) ⟨j, by omega⟩ ⟨j + 1, hjlt⟩ *
            c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j, by omega⟩ =
            c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j + 1, hjlt⟩ := by
          ext z
          simp only [c3, Perm.mul_apply, Equiv.swap_apply_def]
          split_ifs <;> simp_all [Fin.ext_iff] <;> omega
        rw [← hid]
        exact H.mul_mem hstep hprev
  refine three_cycles_gen_alternating_of_star H ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp [Fin.ext_iff]) ?_
  intro j hj0 hj1
  have hj2 : 2 ≤ j.1 := by
    have : j.1 ≠ 0 := fun h => hj0 (Fin.ext h)
    have : j.1 ≠ 1 := fun h => hj1 (Fin.ext h)
    omega
  exact hall j.1 hj2 j.2

private def extendEmbHom {r k : ℕ} (w : Fin r ↪ Fin k) : Perm (Fin r) →* Perm (Fin k) where
  toFun σ := Equiv.Perm.ofSubtype (Equiv.permCongr w.toEquivRange σ)
  map_one' := by
    ext x
    by_cases hx : x ∈ Set.range w
    · obtain ⟨i, rfl⟩ := hx; rw [Equiv.Perm.ofSubtype_apply_of_mem _ ⟨i, rfl⟩]; simp
    · simp [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
  map_mul' σ τ := by simp [map_mul]

private theorem extendEmbHom_mem_alternating {r k : ℕ} (w : Fin r ↪ Fin k)
    (σ : Perm (Fin r)) (hσ : σ ∈ alternatingGroup (Fin r)) :
    extendEmbHom w σ ∈ alternatingGroup (Fin k) := by
  rw [Perm.mem_alternatingGroup] at hσ ⊢
  change Perm.sign (Equiv.Perm.ofSubtype (Equiv.permCongr w.toEquivRange σ)) = 1
  rw [Equiv.Perm.sign_ofSubtype]
  simpa using hσ

private theorem extendEmbHom_apply {r k : ℕ} (w : Fin r ↪ Fin k) (σ : Perm (Fin r)) (i : Fin r) :
    extendEmbHom w σ (w i) = w (σ i) := by
  dsimp [extendEmbHom]
  have hi : w i ∈ Set.range w := ⟨i, rfl⟩
  rw [Equiv.Perm.ofSubtype_apply_of_mem _ hi]
  simp

private theorem extendEmbHom_apply_not_mem {r k : ℕ} (w : Fin r ↪ Fin k) (σ : Perm (Fin r))
    {x : Fin k} (hx : x ∉ Set.range w) : extendEmbHom w σ x = x := by
  dsimp [extendEmbHom]
  exact Equiv.Perm.ofSubtype_apply_of_not_mem _ hx

private theorem extendEmbHom_c3 {r k : ℕ} (w : Fin r ↪ Fin k) (a b c : Fin r) :
    extendEmbHom w (c3 a b c) = c3 (w a) (w b) (w c) := by
  ext z
  by_cases hz : z ∈ Set.range w
  · obtain ⟨i, rfl⟩ := hz
    rw [extendEmbHom_apply]
    by_cases h1 : i = a <;> by_cases h2 : i = b <;> by_cases h3 : i = c <;>
      (simp [c3, Perm.mul_apply, Equiv.swap_apply_def, apply_ite w, h1, h2, h3, w.injective.eq_iff];
       try (split_ifs <;> simp_all [w.injective.eq_iff, eq_comm]))
  · rw [extendEmbHom_apply_not_mem w _ hz]
    have ha : z ≠ w a := fun h => hz ⟨a, h.symm⟩
    have hb : z ≠ w b := fun h => hz ⟨b, h.symm⟩
    have hc : z ≠ w c := fun h => hz ⟨c, h.symm⟩
    simp [c3, Equiv.swap_apply_of_ne_of_ne, ha, hb, hc]

private theorem exists_equiv_fin_of_three {m : ℕ} (x₀ x₁ x₂ x₃ : Fin m)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ v : Fin (m - 1) ≃ {x : Fin m // x ≠ x₀},
      ∀ h0 : 0 < m - 1, ∀ h1 : 1 < m - 1, ∀ h2 : 2 < m - 1,
        (v ⟨0, h0⟩).1 = x₁ ∧ (v ⟨1, h1⟩).1 = x₂ ∧ (v ⟨2, h2⟩).1 = x₃ := by
  classical
  have hc : Fintype.card {x : Fin m // x ≠ x₀} = m - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  let e0 : {x : Fin m // x ≠ x₀} ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hc
  let y₁ : {x : Fin m // x ≠ x₀} := ⟨x₁, h01.symm⟩
  let y₂ : {x : Fin m // x ≠ x₀} := ⟨x₂, h02.symm⟩
  let y₃ : {x : Fin m // x ≠ x₀} := ⟨x₃, h03.symm⟩
  let e1 := e0.symm
  -- Move y₁, y₂, y₃ to 0, 1, 2 via three swaps in {x // x ≠ x₀}
  have hlt : 2 < m - 1 := by
    have : 4 ≤ Fintype.card (Fin m) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ {x₀, x₁, x₂, x₃}) |>.trans_eq' (by
        have h4 : ({x₀, x₁, x₂, x₃} : Finset (Fin m)).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_singleton] <;> simp [h01, h02, h03, h12, h13, h23]
        exact h4)
    rw [Fintype.card_fin] at this; omega
  let i₀ : Fin (m - 1) := ⟨0, by omega⟩
  let i₁ : Fin (m - 1) := ⟨1, by omega⟩
  let i₂ : Fin (m - 1) := ⟨2, by omega⟩
  let s₁ := Equiv.swap (e1 i₀) y₁
  let v₁ := e1.trans s₁
  let s₂ := Equiv.swap (v₁ i₁) y₂
  let v₂ := v₁.trans s₂
  let s₃ := Equiv.swap (v₂ i₂) y₃
  let v := v₂.trans s₃
  have hv0 : v i₀ = y₁ := by
    have hv1_0 : v₁ i₀ = y₁ := by simp [v₁, s₁]
    have hv2_0 : v₂ i₀ = y₁ := by
      have hne1 : v₁ i₁ ≠ y₁ := fun h => (by simp [i₀, i₁] : i₁ ≠ i₀) (v₁.injective (h.trans hv1_0.symm))
      have hne2 : y₂ ≠ y₁ := fun h => h12 (congrArg Subtype.val h).symm
      simp [v₂, s₂, hv1_0, Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]
    have hne1 : v₂ i₂ ≠ y₁ := fun h => (by simp [i₀, i₂] : i₂ ≠ i₀) (v₂.injective (h.trans hv2_0.symm))
    have hne2 : y₃ ≠ y₁ := fun h => h13 (congrArg Subtype.val h).symm
    simp [v, s₃, hv2_0, Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]
  have hv1 : v i₁ = y₂ := by
    have hv2_1 : v₂ i₁ = y₂ := by simp [v₂, s₂]
    have hne1 : v₂ i₂ ≠ y₂ := fun h => (by simp [i₁, i₂] : i₂ ≠ i₁) (v₂.injective (h.trans hv2_1.symm))
    have hne2 : y₃ ≠ y₂ := fun h => h23 (congrArg Subtype.val h).symm
    simp [v, s₃, hv2_1, Equiv.swap_apply_of_ne_of_ne hne1.symm hne2.symm]
  have hv2 : v i₂ = y₃ := by simp [v, s₃]
  refine ⟨v, fun h0 h1 h2 => ⟨congrArg Subtype.val hv0, congrArg Subtype.val hv1, congrArg Subtype.val hv2⟩⟩

private theorem exists_equiv_fin_of_four {m : ℕ} (x₀ x₁ x₂ z₀ z₁ : Fin m)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ z₀) (h04 : x₀ ≠ z₁)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ z₀) (h14 : x₁ ≠ z₁)
    (h23 : x₂ ≠ z₀) (h24 : x₂ ≠ z₁) (h34 : z₀ ≠ z₁) :
    ∃ v : Fin (m - 1) ≃ {x : Fin m // x ≠ x₀},
      ∀ h0 : 0 < m - 1, ∀ h1 : 1 < m - 1, ∀ h2 : 2 < m - 1, ∀ h3 : 3 < m - 1,
        (v ⟨0, h0⟩).1 = x₁ ∧ (v ⟨1, h1⟩).1 = x₂ ∧ (v ⟨2, h2⟩).1 = z₀ ∧ (v ⟨3, h3⟩).1 = z₁ := by
  classical
  obtain ⟨v₃, hv₃⟩ := exists_equiv_fin_of_three x₀ x₁ x₂ z₀ h01 h02 h03 h12 h13 h23
  have hm4 : 4 < m := by
    have : 5 ≤ Fintype.card (Fin m) := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ {x₀, x₁, x₂, z₀, z₁}) |>.trans_eq' (by
        have h5 : ({x₀, x₁, x₂, z₀, z₁} : Finset (Fin m)).card = 5 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton] <;>
            simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
        exact h5)
    rw [Fintype.card_fin] at this; omega
  let i₀ : Fin (m - 1) := ⟨0, by omega⟩
  let i₁ : Fin (m - 1) := ⟨1, by omega⟩
  let i₂ : Fin (m - 1) := ⟨2, by omega⟩
  let i₃ : Fin (m - 1) := ⟨3, by omega⟩
  let y₄ : {x : Fin m // x ≠ x₀} := ⟨z₁, h04.symm⟩
  let s := Equiv.swap (v₃ i₃) y₄
  let v := v₃.trans s
  have hv03 := hv₃ (by omega) (by omega) (by omega)
  refine ⟨v, fun h0 h1 h2 h3 => ?_⟩
  have hn0 : v₃ i₃ ≠ v₃ i₀ := fun h => by
    have := congrArg Fin.val (v₃.injective h); simp [i₀, i₃] at this
  have hn1 : v₃ i₃ ≠ v₃ i₁ := fun h => by
    have := congrArg Fin.val (v₃.injective h); simp [i₁, i₃] at this
  have hn2 : v₃ i₃ ≠ v₃ i₂ := fun h => by
    have := congrArg Fin.val (v₃.injective h); simp [i₂, i₃] at this
  have hy0 : y₄ ≠ v₃ i₀ := fun h => h14 ((congrArg Subtype.val h).trans hv03.1).symm
  have hy1 : y₄ ≠ v₃ i₁ := fun h => h24 ((congrArg Subtype.val h).trans hv03.2.1).symm
  have hy2 : y₄ ≠ v₃ i₂ := fun h => h34 ((congrArg Subtype.val h).trans hv03.2.2).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [v, s, i₀, Equiv.swap_apply_of_ne_of_ne hn0.symm hy0.symm] using hv03.1
  · simpa [v, s, i₁, Equiv.swap_apply_of_ne_of_ne hn1.symm hy1.symm] using hv03.2.1
  · simpa [v, s, i₂, Equiv.swap_apply_of_ne_of_ne hn2.symm hy2.symm] using hv03.2.2
  · simp [v, s, i₃, y₄]

private theorem exists_alt_gen_of_c3 {m : ℕ} (hm : 8 ≤ m) (x₀ x₁ x₂ x₃ : Fin m)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) :
    ∃ h ∈ alternatingGroup (Fin m), h x₀ = x₀ ∧ h ≠ 1 ∧
      ∀ g ∈ alternatingGroup (Fin m), g x₀ = x₀ →
        g ∈ Subgroup.closure ({c3 x₁ x₂ x₃, h} : Set (Perm (Fin m))) := by
  obtain ⟨v, hv⟩ := exists_equiv_fin_of_three x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23
  let k := m - 1
  have hk7 : 7 ≤ k := by omega
  let w : Fin k ↪ Fin m := ⟨fun i => (v i).1, fun a b h => v.injective (Subtype.ext h)⟩
  have hrange_w : ∀ x : Fin m, x ∈ Set.range w ↔ x ≠ x₀ := fun x => by
    constructor
    · rintro ⟨i, rfl⟩; exact (v i).2
    · intro hne; exact ⟨v.symm ⟨x, hne⟩, by change (v (v.symm ⟨x, hne⟩)).1 = x; simp⟩
  have hv012 := hv (by omega) (by omega) (by omega)
  have hc3_eq : extendEmbHom w (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) = c3 x₁ x₂ x₃ := by
    rw [extendEmbHom_c3]
    change c3 (v ⟨0, _⟩).1 (v ⟨1, _⟩).1 (v ⟨2, _⟩).1 = c3 x₁ x₂ x₃
    rw [hv012.1, hv012.2.1, hv012.2.2]
  by_cases hodd : k % 2 = 1
  · let r := k / 2
    have hkr : k = 2 * r + 1 := by omega
    let h_fin : Perm (Fin k) := finRotate k
    have hh_fin : h_fin ∈ alternatingGroup (Fin k) := by
      rw [Perm.mem_alternatingGroup]
      change Perm.sign (finRotate k) = 1
      simp [show k - 1 = 2 * r from by omega, pow_mul]
    let h := extendEmbHom w h_fin
    refine ⟨h, extendEmbHom_mem_alternating w h_fin hh_fin,
      extendEmbHom_apply_not_mem w h_fin (by simp [hrange_w]), ?_, fun g hg hx0 => ?_⟩
    · intro h1
      have := congrArg (· x₁) h1
      rw [← hv012.1] at this
      have h0 := extendEmbHom_apply w h_fin ⟨0, by omega⟩
      have hne : h_fin ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
        intro he
        have hlt := finRotate_apply_lt (k := k) (t := 0) (by omega) (by omega)
        have he' := congrArg Fin.val he
        rw [show h_fin = finRotate k from rfl, hlt] at he'
        simp at he'
      exact hne (w.injective (h0.symm.trans this))
    · have hc3_sub : alternatingGroup (Fin k) ≤
          Subgroup.closure ({c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩, h_fin} : Set (Perm (Fin k))) :=
        c3_mem_of_full_cycle (by omega) _ (Subgroup.subset_closure (by simp)) fun y hy => by
          have hr : h_fin ∈ Subgroup.closure
              ({c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩, h_fin} : Set (Perm (Fin k))) :=
            Subgroup.subset_closure (by simp)
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ hr hy) (Subgroup.inv_mem _ hr)
      let g_sub : Perm {x : Fin m // x ≠ x₀} :=
        { toFun := fun y => ⟨g y.1, fun h => y.2 (g.injective (h.trans hx0.symm))⟩
          invFun := fun y => ⟨g⁻¹ y.1, fun h => y.2 (g⁻¹.injective (h.trans (g.injective (by simp [hx0])).symm))⟩
          left_inv := fun y => Subtype.ext (by simp)
          right_inv := fun y => Subtype.ext (by simp) }
      let g_fin : Perm (Fin k) := Equiv.permCongr v.symm g_sub
      have hg_eq : extendEmbHom w g_fin = g := by
        ext x
        by_cases hx : x = x₀
        · subst hx; rw [extendEmbHom_apply_not_mem w g_fin (by simp [hrange_w]), hx0]
        · have hx' : x ∈ Set.range w := (hrange_w x).2 hx
          obtain ⟨i, rfl⟩ := hx'
          rw [extendEmbHom_apply]
          change (v (v.symm (g_sub (v i)))).1.1 = (g (v i).1).1
          rw [v.apply_symm_apply]; rfl
      have hg_alt : g_fin ∈ alternatingGroup (Fin k) := by
        rw [Perm.mem_alternatingGroup] at hg ⊢
        have := Equiv.Perm.sign_ofSubtype (Equiv.permCongr w.toEquivRange g_fin)
        have h_eq' : Equiv.Perm.ofSubtype (Equiv.permCongr w.toEquivRange g_fin) = g := hg_eq
        rw [h_eq', hg] at this
        simpa using this.symm
      have hg_cl := hc3_sub hg_alt
      have hmap : Subgroup.map (extendEmbHom w)
          (Subgroup.closure ({c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩, h_fin} : Set (Perm (Fin k)))) ≤
          Subgroup.closure ({c3 x₁ x₂ x₃, h} : Set (Perm (Fin m))) := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨s, rfl | rfl, rfl⟩
        · exact Subgroup.subset_closure (by simp [hc3_eq])
        · exact Subgroup.subset_closure (by simp [h])
      rw [← hg_eq]
      exact hmap ⟨g_fin, hg_cl, rfl⟩
  · -- Even k ≥ 8: h_fin fixes 0 and cycles 1 .. k-1 (k - 1 odd)
    have heven : k % 2 = 0 := by omega
    let k1 := k - 1
    have hk1_odd : k1 = 2 * (k1 / 2) + 1 := by omega
    let w1 : Fin k1 ↪ Fin k := ⟨fun i => ⟨i.1 + 1, by omega⟩, fun a b h =>
      Fin.ext (Nat.succ.inj (congrArg Fin.val h))⟩
    let h_fin : Perm (Fin k) := extendEmbHom w1 (finRotate k1)
    have hh_fin : h_fin ∈ alternatingGroup (Fin k) := by
      refine extendEmbHom_mem_alternating w1 (finRotate k1) ?_
      rw [Perm.mem_alternatingGroup]
      simp [show k1 - 1 = 2 * (k1 / 2) from by omega, pow_mul]
    let h := extendEmbHom w h_fin
    refine ⟨h, extendEmbHom_mem_alternating w h_fin hh_fin,
      extendEmbHom_apply_not_mem w h_fin (by simp [hrange_w]), ?_, fun g hg hx0 => ?_⟩
    · intro h1
      have := congrArg (· x₂) h1
      rw [← hv012.2.1] at this
      have h0 := extendEmbHom_apply w h_fin ⟨1, by omega⟩
      have hne : h_fin ⟨1, by omega⟩ ≠ ⟨1, by omega⟩ := by
        have hw1 : (⟨1, by omega⟩ : Fin k) = w1 ⟨0, by omega⟩ := rfl
        rw [hw1, extendEmbHom_apply]
        intro he
        have hlt := finRotate_apply_lt (k := k1) (t := 0) (by omega) (by omega)
        have hval := congrArg Fin.val (w1.injective he)
        rw [hlt] at hval; simp at hval
      exact hne (w.injective (h0.symm.trans this))
    · let H_fin := Subgroup.closure ({c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩, h_fin} : Set (Perm (Fin k)))
      have hpow : ∀ (j t : ℕ) (hjt : t + j < k1),
          (h_fin ^ j) (w1 ⟨t, by omega⟩) = w1 ⟨t + j, hjt⟩ := by
        intro j
        induction j with
        | zero => intro t hjt; simp
        | succ j ih =>
          intro t hjt
          rw [pow_succ', Perm.mul_apply, ih t (by omega), extendEmbHom_apply]
          congr 1
          exact Fin.ext ((finRotate_apply_lt (k := k1) (t := t + j) (by omega) hjt).trans (Nat.add_assoc t j 1))
      have hfix0 : h_fin ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
        extendEmbHom_apply_not_mem w1 (finRotate k1) (by
          rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp [w1] at this)
      have hfix0_pow : ∀ j : ℕ, (h_fin ^ j) ⟨0, by omega⟩ = ⟨0, by omega⟩ := fun j => by
        induction j with
        | zero => simp
        | succ j ih => rw [pow_succ', Perm.mul_apply, ih, hfix0]
      have hconsec : ∀ (j : Fin k), 1 ≤ j.1 → (hjlt : j.1 + 1 < k) →
          c3 ⟨0, by omega⟩ ⟨j.1, j.2⟩ ⟨j.1 + 1, hjlt⟩ ∈ H_fin := by
        intro j hj1 hjlt
        let d := j.1 - 1
        have hconj := H_fin.mul_mem
          (H_fin.mul_mem (H_fin.pow_mem (Subgroup.subset_closure (by simp) : h_fin ∈ H_fin) d)
            (Subgroup.subset_closure (by simp) : c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ∈ H_fin))
          (H_fin.inv_mem (H_fin.pow_mem (Subgroup.subset_closure (by simp) : h_fin ∈ H_fin) d))
        rw [c3_conj, hfix0_pow d] at hconj
        have s1 : (h_fin ^ d) ⟨1, by omega⟩ = ⟨j.1, j.2⟩ := by
          rw [show (⟨1, by omega⟩ : Fin k) = w1 ⟨0, by omega⟩ from rfl, hpow d 0 (by omega)]
          exact Fin.ext (show ((0 + d) + 1 : ℕ) = j.1 by dsimp [d]; omega)
        have s2 : (h_fin ^ d) ⟨2, by omega⟩ = ⟨j.1 + 1, hjlt⟩ := by
          rw [show (⟨2, by omega⟩ : Fin k) = w1 ⟨1, by omega⟩ from rfl, hpow d 1 (by omega)]
          exact Fin.ext (show ((1 + d) + 1 : ℕ) = j.1 + 1 by dsimp [d]; omega)
        rwa [s1, s2] at hconj
      have hc3_sub : alternatingGroup (Fin k) ≤ H_fin :=
        c3_mem_of_cycle_even_aux (by omega) H_fin (Subgroup.subset_closure (by simp)) hconsec
      let g_sub : Perm {x : Fin m // x ≠ x₀} :=
        { toFun := fun y => ⟨g y.1, fun h => y.2 (g.injective (h.trans hx0.symm))⟩
          invFun := fun y => ⟨g⁻¹ y.1, fun h => y.2 (g⁻¹.injective (h.trans (g.injective (by simp [hx0])).symm))⟩
          left_inv := fun y => Subtype.ext (by simp)
          right_inv := fun y => Subtype.ext (by simp) }
      let g_fin : Perm (Fin k) := Equiv.permCongr v.symm g_sub
      have hg_eq : extendEmbHom w g_fin = g := by
        ext x
        by_cases hx : x = x₀
        · subst hx; rw [extendEmbHom_apply_not_mem w g_fin (by simp [hrange_w]), hx0]
        · obtain ⟨i, rfl⟩ := (hrange_w x).2 hx
          rw [extendEmbHom_apply]
          change (v (v.symm (g_sub (v i)))).1.1 = (g (v i).1).1
          rw [v.apply_symm_apply]; rfl
      have hg_alt : g_fin ∈ alternatingGroup (Fin k) := by
        rw [Perm.mem_alternatingGroup] at hg ⊢
        have := Equiv.Perm.sign_ofSubtype (Equiv.permCongr w.toEquivRange g_fin)
        have h_eq' : Equiv.Perm.ofSubtype (Equiv.permCongr w.toEquivRange g_fin) = g := hg_eq
        rw [h_eq', hg] at this
        simpa using this.symm
      have hmap : Subgroup.map (extendEmbHom w) H_fin ≤
          Subgroup.closure ({c3 x₁ x₂ x₃, h} : Set (Perm (Fin m))) := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨s, rfl | rfl, rfl⟩
        · exact Subgroup.subset_closure (by simp [hc3_eq])
        · exact Subgroup.subset_closure (by simp [h])
      rw [← hg_eq]
      exact hmap ⟨g_fin, hc3_sub hg_alt, rfl⟩
private theorem exists_alt_gen_of_dswap {m : ℕ} (hm : 9 ≤ m) (x₀ x₁ x₂ z₀ z₁ : Fin m)
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ z₀) (h04 : x₀ ≠ z₁)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ z₀) (h14 : x₁ ≠ z₁)
    (h23 : x₂ ≠ z₀) (h24 : x₂ ≠ z₁) (h34 : z₀ ≠ z₁) :
    ∃ h ∈ alternatingGroup (Fin m), h x₀ = x₀ ∧ h ≠ 1 ∧
      ∀ g ∈ alternatingGroup (Fin m), g x₀ = x₀ →
        g ∈ Subgroup.closure ({Equiv.swap x₁ x₂ * Equiv.swap z₀ z₁, h} : Set (Perm (Fin m))) := by
  obtain ⟨v, hv⟩ := exists_equiv_fin_of_four x₀ x₁ x₂ z₀ z₁ h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
  let k := m - 1
  have hk8 : 8 ≤ k := by omega
  let w : Fin k ↪ Fin m := ⟨fun i => (v i).1, fun a b h => v.injective (Subtype.ext h)⟩
  have hrange_w : ∀ x : Fin m, x ∈ Set.range w ↔ x ≠ x₀ := fun x => by
    constructor
    · rintro ⟨i, rfl⟩; exact (v i).2
    · intro hne; exact ⟨v.symm ⟨x, hne⟩, by change (v (v.symm ⟨x, hne⟩)).1 = x; simp⟩
  have hv03 := hv (by omega) (by omega) (by omega) (by omega)
  let σ₀ := Equiv.swap x₁ x₂ * Equiv.swap z₀ z₁
  let σ_fin : Perm (Fin k) :=
    Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩
  have hσ_eq : extendEmbHom w σ_fin = σ₀ := by
    have hs : ∀ (a b : Fin k), extendEmbHom w (Equiv.swap a b) = Equiv.swap (w a) (w b) := by
      intro a b; ext y
      by_cases hy : y ∈ Set.range w
      · obtain ⟨j, rfl⟩ := hy; rw [extendEmbHom_apply]
        simp only [Equiv.swap_apply_def, apply_ite w, w.injective.eq_iff]
      · rw [extendEmbHom_apply_not_mem w _ hy]
        have ha : y ≠ w a := fun h => hy ⟨a, h.symm⟩
        have hb : y ≠ w b := fun h => hy ⟨b, h.symm⟩
        simp [Equiv.swap_apply_of_ne_of_ne ha hb]
    rw [show σ_fin = Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩ from rfl,
      map_mul, hs, hs]
    change Equiv.swap (v ⟨0, _⟩).1 (v ⟨1, _⟩).1 * Equiv.swap (v ⟨2, _⟩).1 (v ⟨3, _⟩).1 = σ₀
    rw [hv03.1, hv03.2.1, hv03.2.2.1, hv03.2.2.2]
  by_cases hodd : k % 2 = 1
  · let r := k / 2
    have hkr : k = 2 * r + 1 := by omega
    let π : Perm (Fin k) :=
      (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨4, by omega⟩ *
        Equiv.swap ⟨4, by omega⟩ ⟨5, by omega⟩) * Equiv.swap ⟨1, by omega⟩ ⟨3, by omega⟩
    let h_fin : Perm (Fin k) := Equiv.permCongr π (finRotate k)
    have hh_fin : h_fin ∈ alternatingGroup (Fin k) := by
      rw [Perm.mem_alternatingGroup]
      have hr : Perm.sign (finRotate k) = 1 := by
        simp [show k - 1 = 2 * r from by omega, pow_mul]
      simpa [h_fin, hr, mul_comm, Int.units_sq]
    let h := extendEmbHom w h_fin
    refine ⟨h, extendEmbHom_mem_alternating w h_fin hh_fin,
      extendEmbHom_apply_not_mem w h_fin (by simp [hrange_w]), ?_, fun g hg hx0 => ?_⟩
    · intro h1
      have := congrArg (· (w ⟨2, by omega⟩)) h1
      rw [extendEmbHom_apply] at this
      have hπ0 : π ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
        simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
      have hπ1 : π ⟨1, by omega⟩ = ⟨3, by omega⟩ := by
        simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
      have hrot0 : finRotate k ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
        Fin.ext (finRotate_apply_lt (k := k) (t := 0) (by omega) (by omega))
      have hval : h_fin ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
        dsimp only [h_fin, Equiv.permCongr_apply]
        rw [show (⟨2, by omega⟩ : Fin k) = π ⟨0, by omega⟩ from hπ0.symm, Equiv.symm_apply_apply,
          hrot0, hπ1]
      exact (by simp [Fin.ext_iff] : (⟨3, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩)
        (hval.symm.trans (w.injective this))
    · let H_fin := Subgroup.closure ({σ_fin, h_fin} : Set (Perm (Fin k)))
      have hc3_243 : c3 (⟨2, by omega⟩ : Fin k) ⟨4, by omega⟩ ⟨3, by omega⟩ ∈ H_fin := by
        have hτ : σ_fin * (h_fin * σ_fin * h_fin⁻¹) ∈ H_fin :=
          H_fin.mul_mem (Subgroup.subset_closure (by simp))
            (H_fin.mul_mem (H_fin.mul_mem (Subgroup.subset_closure (by simp))
              (Subgroup.subset_closure (by simp))) (H_fin.inv_mem (Subgroup.subset_closure (by simp))))
        have hsq : (σ_fin * (h_fin * σ_fin * h_fin⁻¹)) ^ 2 =
            c3 (⟨2, by omega⟩ : Fin k) ⟨4, by omega⟩ ⟨3, by omega⟩ := by
          have hπ0 : π ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
            simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ1 : π ⟨1, by omega⟩ = ⟨3, by omega⟩ := by
            simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ2 : π ⟨2, by omega⟩ = ⟨4, by omega⟩ := by
            simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ3 : π ⟨3, by omega⟩ = ⟨1, by omega⟩ := by
            simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ4 : π ⟨4, by omega⟩ = ⟨5, by omega⟩ := by
            simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ5 : π ⟨5, by omega⟩ = ⟨0, by omega⟩ := by
            simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ6 : π ⟨6, by omega⟩ = ⟨6, by omega⟩ := by
            simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hrot : ∀ (t : ℕ) (ht : t + 1 < k), finRotate k ⟨t, by omega⟩ = ⟨t + 1, ht⟩ :=
            fun t ht => Fin.ext (finRotate_apply_lt (k := k) (t := t) (by omega) ht)
          have hf0 : h_fin ⟨0, by omega⟩ = ⟨6, by omega⟩ := by
            dsimp [h_fin]; rw [← hπ5, Equiv.symm_apply_apply, hrot 5 (by omega), hπ6]
          have hf1 : h_fin ⟨1, by omega⟩ = ⟨5, by omega⟩ := by
            dsimp [h_fin]; rw [← hπ3, Equiv.symm_apply_apply, hrot 3 (by omega), hπ4]
          have hf2 : h_fin ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
            dsimp [h_fin]; rw [← hπ0, Equiv.symm_apply_apply, hrot 0 (by omega), hπ1]
          have hf3 : h_fin ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
            dsimp [h_fin]; rw [← hπ1, Equiv.symm_apply_apply, hrot 1 (by omega), hπ2]
          have hconj_s : h_fin * σ_fin * h_fin⁻¹ =
              Equiv.swap ⟨6, by omega⟩ ⟨5, by omega⟩ * Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩ := by
            dsimp [σ_fin]
            rw [show h_fin * (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ *
                  Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩) * h_fin⁻¹ =
                (h_fin * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * h_fin⁻¹) *
                  (h_fin * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩ * h_fin⁻¹) from by group,
              swap_conj, swap_conj, hf0, hf1, hf2, hf3]
          rw [hconj_s, sq]
          ext z
          by_cases hz : z.1 < 7
          · have hcases : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3 ∨ z.1 = 4 ∨ z.1 = 5 ∨ z.1 = 6 := by omega
            rcases hcases with h | h | h | h | h | h | h <;>
              simp [σ_fin, c3, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, h]
          · have h0 : z ≠ ⟨0, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h1 : z ≠ ⟨1, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h2 : z ≠ ⟨2, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h3 : z ≠ ⟨3, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h4 : z ≠ ⟨4, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h5 : z ≠ ⟨5, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h6 : z ≠ ⟨6, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            simp [σ_fin, c3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2, h3, h4, h5, h6]
        rw [← hsq]; exact H_fin.pow_mem hτ 2
      have hpc : ∀ (g x : Perm (Fin k)), permCongrHom g x = g * x * g⁻¹ := fun g x => by
        ext z; simp [Perm.mul_apply, Equiv.permCongr_apply]
      let H_rot := H_fin.map (permCongrHom π⁻¹).toMonoidHom
      have hc3_012 : c3 (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨2, by omega⟩ ∈ H_rot := by
        have hinv : c3 (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ ⟨2, by omega⟩ =
            (permCongrHom π⁻¹ (c3 (⟨2, by omega⟩ : Fin k) ⟨4, by omega⟩ ⟨3, by omega⟩))⁻¹ := by
          have hπ0 : π⁻¹ ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
            change π.symm ⟨2, by omega⟩ = ⟨0, by omega⟩
            rw [Equiv.symm_apply_eq]; simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ1 : π⁻¹ ⟨3, by omega⟩ = ⟨1, by omega⟩ := by
            change π.symm ⟨3, by omega⟩ = ⟨1, by omega⟩
            rw [Equiv.symm_apply_eq]; simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          have hπ2 : π⁻¹ ⟨4, by omega⟩ = ⟨2, by omega⟩ := by
            change π.symm ⟨4, by omega⟩ = ⟨2, by omega⟩
            rw [Equiv.symm_apply_eq]; simp [π, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff]
          rw [hpc, c3_conj, hπ0, hπ1, hπ2, c3_inv]
        rw [hinv]; exact H_rot.inv_mem ⟨_, hc3_243, rfl⟩
      have hconj_rot : ∀ y ∈ H_rot, finRotate k * y * (finRotate k)⁻¹ ∈ H_rot := by
        rintro y ⟨x, hx, rfl⟩
        refine ⟨h_fin * x * h_fin⁻¹, H_fin.mul_mem (H_fin.mul_mem (Subgroup.subset_closure (by simp)) hx)
          (H_fin.inv_mem (Subgroup.subset_closure (by simp))), ?_⟩
        have hp : permCongrHom π⁻¹ h_fin = finRotate k := by
          rw [show h_fin = permCongrHom π (finRotate k) from rfl, hpc, hpc]
          group
        change permCongrHom π⁻¹ (h_fin * x * h_fin⁻¹) = finRotate k * permCongrHom π⁻¹ x * (finRotate k)⁻¹
        rw [map_mul, map_mul, map_inv, hp]
      have halt_rot := c3_mem_of_full_cycle (by omega) H_rot hc3_012 hconj_rot
      have halt_fin : alternatingGroup (Fin k) ≤ H_fin := by
        intro s hs
        have hs' : permCongrHom π⁻¹ s ∈ alternatingGroup (Fin k) := by
          rw [Perm.mem_alternatingGroup] at hs ⊢
          simp [hpc, hs, Int.units_sq]
        obtain ⟨x, hx, hy_eq⟩ := halt_rot hs'
        rwa [← (permCongrHom π⁻¹).injective hy_eq]
      let g_sub : Perm {x : Fin m // x ≠ x₀} :=
        { toFun := fun y => ⟨g y.1, fun h => y.2 (g.injective (h.trans hx0.symm))⟩
          invFun := fun y => ⟨g⁻¹ y.1, fun h => y.2 (g⁻¹.injective (h.trans (g.injective (by simp [hx0])).symm))⟩
          left_inv := fun y => Subtype.ext (by simp)
          right_inv := fun y => Subtype.ext (by simp) }
      let g_fin : Perm (Fin k) := Equiv.permCongr v.symm g_sub
      have hg_eq : extendEmbHom w g_fin = g := by
        ext x
        by_cases hx : x = x₀
        · subst hx; rw [extendEmbHom_apply_not_mem w g_fin (by simp [hrange_w]), hx0]
        · obtain ⟨i, rfl⟩ := (hrange_w x).2 hx
          rw [extendEmbHom_apply]
          change (v (v.symm (g_sub (v i)))).1.1 = (g (v i).1).1
          rw [v.apply_symm_apply]; rfl
      have hg_alt : g_fin ∈ alternatingGroup (Fin k) := by
        rw [Perm.mem_alternatingGroup] at hg ⊢
        have := Equiv.Perm.sign_ofSubtype (Equiv.permCongr w.toEquivRange g_fin)
        have h_eq' : Equiv.Perm.ofSubtype (Equiv.permCongr w.toEquivRange g_fin) = g := hg_eq
        rw [h_eq', hg] at this; simpa using this.symm
      have hmap : Subgroup.map (extendEmbHom w) H_fin ≤ Subgroup.closure ({σ₀, h} : Set (Perm (Fin m))) := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨s, rfl | rfl, rfl⟩
        · exact Subgroup.subset_closure (by simp [hσ_eq])
        · exact Subgroup.subset_closure (by simp [h])
      rw [← hg_eq]; exact hmap ⟨g_fin, halt_fin hg_alt, rfl⟩

  · have heven : k % 2 = 0 := by omega
    let r := k - 3
    have hr5 : 5 ≤ r := by omega
    have hr_odd : r = 2 * (r / 2) + 1 := by omega
    let w₂ : Fin r ↪ Fin k :=
      ⟨fun i =>
        if i.1 = 0 then ⟨2, by omega⟩
        else if i.1 = 1 then ⟨3, by omega⟩
        else if i.1 = 2 then ⟨4, by omega⟩
        else if i.1 = 3 then ⟨1, by omega⟩
        else ⟨i.1 + 3, by omega⟩, by
        intro a b h
        have hv_eq := congrArg Fin.val h
        simp only [apply_ite Fin.val] at hv_eq
        apply Fin.ext
        split_ifs at hv_eq <;> omega⟩
    have hw2_val : ∀ x : Fin r, (w₂ x).1 =
        if x.1 = 0 then 2 else if x.1 = 1 then 3 else if x.1 = 2 then 4 else if x.1 = 3 then 1 else x.1 + 3 := by
      intro x
      change (if x.1 = 0 then (⟨2, by omega⟩ : Fin k) else if x.1 = 1 then ⟨3, by omega⟩
        else if x.1 = 2 then ⟨4, by omega⟩ else if x.1 = 3 then ⟨1, by omega⟩
        else ⟨x.1 + 3, by omega⟩).1 = _
      split_ifs <;> rfl
    have hw2_0 : w₂ ⟨0, by omega⟩ = ⟨2, by omega⟩ := Fin.ext rfl
    have hw2_1 : w₂ ⟨1, by omega⟩ = ⟨3, by omega⟩ := Fin.ext rfl
    have hw2_2 : w₂ ⟨2, by omega⟩ = ⟨4, by omega⟩ := Fin.ext rfl
    have hw2_3 : w₂ ⟨3, by omega⟩ = ⟨1, by omega⟩ := Fin.ext rfl
    have hw2_4 : w₂ ⟨4, by omega⟩ = ⟨7, by omega⟩ := Fin.ext rfl
    let C₁ : Perm (Fin k) := extendEmbHom w₂ (finRotate r)
    let C₂ : Perm (Fin k) := c3 ⟨0, by omega⟩ ⟨6, by omega⟩ ⟨5, by omega⟩
    let h_fin : Perm (Fin k) := C₁ * C₂
    have hC1_alt : C₁ ∈ alternatingGroup (Fin k) := by
      refine extendEmbHom_mem_alternating w₂ (finRotate r) ?_
      rw [Perm.mem_alternatingGroup]
      simp [show r - 1 = 2 * (r / 2) from by omega, pow_mul]
    have hh_fin : h_fin ∈ alternatingGroup (Fin k) :=
      (alternatingGroup (Fin k)).mul_mem hC1_alt
        (c3_mem_alternating (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))
    have hw2_disj : ∀ z : Fin k, z = ⟨0, by omega⟩ ∨ z = ⟨5, by omega⟩ ∨ z = ⟨6, by omega⟩ →
        z ∉ Set.range w₂ := by
      rintro z hz ⟨i, hi⟩
      have hv_eq := congrArg Fin.val hi
      rcases hz with rfl | rfl | rfl <;>
        (rw [hw2_val] at hv_eq
         dsimp at hv_eq
         split_ifs at hv_eq <;> omega)
    have hC2_range : ∀ z ∈ Set.range w₂, C₂ z = z := by
      intro z hz
      have h0 : z ≠ ⟨0, by omega⟩ := fun h => hw2_disj z (Or.inl h) hz
      have h5 : z ≠ ⟨5, by omega⟩ := fun h => hw2_disj z (Or.inr (Or.inl h)) hz
      have h6 : z ≠ ⟨6, by omega⟩ := fun h => hw2_disj z (Or.inr (Or.inr h)) hz
      simp [C₂, c3, Equiv.swap_apply_of_ne_of_ne, h0, h5, h6]
    have hrot_r : ∀ (t : ℕ) (ht : t + 1 < r), finRotate r ⟨t, by omega⟩ = ⟨t + 1, ht⟩ :=
      fun t ht => Fin.ext (finRotate_apply_lt (k := r) (t := t) (by omega) ht)
    have hC1_app : ∀ i : Fin r, C₁ (w₂ i) = w₂ (finRotate r i) := extendEmbHom_apply w₂ _
    have hf0 : h_fin ⟨0, by omega⟩ = ⟨6, by omega⟩ := by
      rw [Perm.mul_apply, show C₂ ⟨0, by omega⟩ = ⟨6, by omega⟩ by
        simp [C₂, c3, Equiv.swap_apply_def, Fin.ext_iff]]
      exact extendEmbHom_apply_not_mem w₂ _ (hw2_disj _ (Or.inr (Or.inr rfl)))
    have hf1 : h_fin ⟨1, by omega⟩ = ⟨7, by omega⟩ := by
      rw [Perm.mul_apply, hC2_range _ ⟨⟨3, by omega⟩, hw2_3⟩, ← hw2_3, hC1_app, hrot_r 3 (by omega)]
      exact hw2_4
    have hf2 : h_fin ⟨2, by omega⟩ = ⟨3, by omega⟩ := by
      rw [Perm.mul_apply, hC2_range _ ⟨⟨0, by omega⟩, hw2_0⟩, ← hw2_0, hC1_app, hrot_r 0 (by omega)]
      exact hw2_1
    have hf3 : h_fin ⟨3, by omega⟩ = ⟨4, by omega⟩ := by
      rw [Perm.mul_apply, hC2_range _ ⟨⟨1, by omega⟩, hw2_1⟩, ← hw2_1, hC1_app, hrot_r 1 (by omega)]
      exact hw2_2
    let h := extendEmbHom w h_fin
    refine ⟨h, extendEmbHom_mem_alternating w h_fin hh_fin,
      extendEmbHom_apply_not_mem w h_fin (by simp [hrange_w]), ?_, fun g hg hx0 => ?_⟩
    · intro h1
      have := congrArg (· (w ⟨2, by omega⟩)) h1
      rw [extendEmbHom_apply, hf2] at this
      exact absurd (w.injective this) (by simp [Fin.ext_iff])
    · let H_fin := Subgroup.closure ({σ_fin, h_fin} : Set (Perm (Fin k)))
      have hc3_243 : c3 (⟨2, by omega⟩ : Fin k) ⟨4, by omega⟩ ⟨3, by omega⟩ ∈ H_fin := by
        have hτ : σ_fin * (h_fin * σ_fin * h_fin⁻¹) ∈ H_fin :=
          H_fin.mul_mem (Subgroup.subset_closure (by simp))
            (H_fin.mul_mem (H_fin.mul_mem (Subgroup.subset_closure (by simp))
              (Subgroup.subset_closure (by simp))) (H_fin.inv_mem (Subgroup.subset_closure (by simp))))
        have hconj_s : h_fin * σ_fin * h_fin⁻¹ =
            Equiv.swap ⟨6, by omega⟩ ⟨7, by omega⟩ * Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩ := by
          dsimp [σ_fin]
          rw [show h_fin * (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨1, by omega⟩ *
                Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩) * h_fin⁻¹ =
              (h_fin * Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * h_fin⁻¹) *
                (h_fin * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩ * h_fin⁻¹) from by group,
            swap_conj, swap_conj, hf0, hf1, hf2, hf3]
        have hsq : (σ_fin * (h_fin * σ_fin * h_fin⁻¹)) ^ 2 =
            c3 (⟨2, by omega⟩ : Fin k) ⟨4, by omega⟩ ⟨3, by omega⟩ := by
          rw [hconj_s, sq]
          ext z
          by_cases hz : z.1 < 8
          · have hcases : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3 ∨
                z.1 = 4 ∨ z.1 = 5 ∨ z.1 = 6 ∨ z.1 = 7 := by omega
            rcases hcases with h | h | h | h | h | h | h | h <;>
              simp [σ_fin, c3, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, h]
          · have h0 : z ≠ ⟨0, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h1 : z ≠ ⟨1, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h2 : z ≠ ⟨2, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h3 : z ≠ ⟨3, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h4 : z ≠ ⟨4, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h6 : z ≠ ⟨6, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h7 : z ≠ ⟨7, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            simp [σ_fin, c3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2, h3, h4, h6, h7]
        rw [← hsq]; exact H_fin.pow_mem hτ 2
      have hcomm_w2 : ∀ y : Perm (Fin r),
          h_fin * extendEmbHom w₂ y * h_fin⁻¹ = C₁ * extendEmbHom w₂ y * C₁⁻¹ := by
        intro y
        have hC2_inv : ∀ x, C₂ (C₂⁻¹ x) = x := fun x => by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
        have hC2_comm : C₂ * extendEmbHom w₂ y * C₂⁻¹ = extendEmbHom w₂ y := by
          ext z
          by_cases hz : z ∈ Set.range w₂
          · obtain ⟨i, rfl⟩ := hz
            have hinv : C₂⁻¹ (w₂ i) = w₂ i :=
              C₂.injective (by rw [hC2_inv, hC2_range _ ⟨i, rfl⟩])
            rw [Perm.mul_apply, Perm.mul_apply, hinv, extendEmbHom_apply, hC2_range _ ⟨y i, rfl⟩]
          · have hnot : C₂⁻¹ z ∉ Set.range w₂ := fun hmem =>
              hz (by rw [← hC2_inv z, hC2_range _ hmem]; exact hmem)
            rw [Perm.mul_apply, Perm.mul_apply, extendEmbHom_apply_not_mem w₂ y hnot,
              hC2_inv, extendEmbHom_apply_not_mem w₂ y hz]
        calc h_fin * extendEmbHom w₂ y * h_fin⁻¹
            = C₁ * (C₂ * extendEmbHom w₂ y * C₂⁻¹) * C₁⁻¹ := by dsimp [h_fin]; group
          _ = C₁ * extendEmbHom w₂ y * C₁⁻¹ := by rw [hC2_comm]
      let H_sub := H_fin.comap (extendEmbHom w₂)
      have hc3_w2 : c3 (⟨0, by omega⟩ : Fin r) ⟨1, by omega⟩ ⟨2, by omega⟩ ∈ H_sub := by
        change extendEmbHom w₂ (c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩) ∈ H_fin
        rw [extendEmbHom_c3, hw2_0, hw2_1, hw2_2, ← c3_inv]
        exact H_fin.inv_mem hc3_243
      have hconj_w2 : ∀ y ∈ H_sub, finRotate r * y * (finRotate r)⁻¹ ∈ H_sub := by
        intro y hy
        change extendEmbHom w₂ (finRotate r * y * (finRotate r)⁻¹) ∈ H_fin
        rw [map_mul, map_mul, map_inv, show extendEmbHom w₂ (finRotate r) = C₁ from rfl, ← hcomm_w2]
        exact H_fin.mul_mem (H_fin.mul_mem (Subgroup.subset_closure (by simp)) hy)
          (H_fin.inv_mem (Subgroup.subset_closure (by simp)))
      have halt_w2 := c3_mem_of_full_cycle hr5 H_sub hc3_w2 hconj_w2
      have hC1_mem : C₁ ∈ H_fin := halt_w2 (by
        rw [Perm.mem_alternatingGroup]
        simp [show r - 1 = 2 * (r / 2) from by omega, pow_mul])
      have hC2_mem : C₂ ∈ H_fin := by
        have : C₂ = C₁⁻¹ * h_fin := by dsimp [h_fin]; group
        rw [this]; exact H_fin.mul_mem (H_fin.inv_mem hC1_mem) (Subgroup.subset_closure (by simp))
      have hw2_c3 : ∀ a b c : Fin r, a ≠ b → a ≠ c → c3 (w₂ a) (w₂ b) (w₂ c) ∈ H_fin :=
        fun a b c hab hac => by
          rw [← extendEmbHom_c3]; exact halt_w2 (c3_mem_alternating hab hac)
      have h17_mem : c3 (⟨1, by omega⟩ : Fin k) ⟨0, by omega⟩ ⟨7, by omega⟩ ∈ H_fin := by
        have hsw_w2 : Equiv.swap (w₂ ⟨0, by omega⟩) (w₂ ⟨1, by omega⟩) *
            Equiv.swap (w₂ ⟨3, by omega⟩) (w₂ ⟨4, by omega⟩) ∈ H_fin := by
          have hs : ∀ a b : Fin r, extendEmbHom w₂ (Equiv.swap a b) = Equiv.swap (w₂ a) (w₂ b) := by
            intro a b; apply Equiv.ext; intro y
            by_cases hy : y ∈ Set.range w₂
            · obtain ⟨j, rfl⟩ := hy; rw [extendEmbHom_apply]
              simp only [Equiv.swap_apply_def, apply_ite w₂, w₂.injective.eq_iff]
            · rw [extendEmbHom_apply_not_mem w₂ _ hy]
              exact (Equiv.swap_apply_of_ne_of_ne
                (fun h => hy ⟨a, h.symm⟩) (fun h => hy ⟨b, h.symm⟩)).symm
          have halt_sw : Equiv.swap (⟨0, by omega⟩ : Fin r) ⟨1, by omega⟩ *
              Equiv.swap ⟨3, by omega⟩ ⟨4, by omega⟩ ∈ alternatingGroup (Fin r) :=
            Perm.mul_mem_alternatingGroup_of_isSwap ⟨_, _, by simp [Fin.ext_iff], rfl⟩
              ⟨_, _, by simp [Fin.ext_iff], rfl⟩
          have hm := halt_w2 halt_sw
          change extendEmbHom w₂ _ ∈ H_fin at hm
          rwa [map_mul, hs, hs] at hm
        rw [hw2_0, hw2_1, hw2_3, hw2_4] at hsw_w2
        have hprod := H_fin.mul_mem hsw_w2 (Subgroup.subset_closure (by simp) : σ_fin ∈ H_fin)
        have heq_c3 : (Equiv.swap (⟨2, by omega⟩ : Fin k) ⟨3, by omega⟩ *
            Equiv.swap ⟨1, by omega⟩ ⟨7, by omega⟩) * σ_fin =
            c3 ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨7, by omega⟩ := by
          ext z
          by_cases hz : z.1 < 8
          · have hcases : z.1 = 0 ∨ z.1 = 1 ∨ z.1 = 2 ∨ z.1 = 3 ∨
                z.1 = 4 ∨ z.1 = 5 ∨ z.1 = 6 ∨ z.1 = 7 := by omega
            rcases hcases with h | h | h | h | h | h | h | h <;>
              simp [σ_fin, c3, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, h]
          · have h0 : z ≠ ⟨0, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h1 : z ≠ ⟨1, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h2 : z ≠ ⟨2, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h3 : z ≠ ⟨3, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            have h7 : z ≠ ⟨7, by omega⟩ := fun e => by simp [Fin.ext_iff] at e; omega
            simp [σ_fin, c3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne, h0, h1, h2, h3, h7]
        rwa [heq_c3] at hprod
      have hc230 : c3 (⟨2, by omega⟩ : Fin k) ⟨3, by omega⟩ ⟨0, by omega⟩ ∈ H_fin := by
        have hconj := H_fin.mul_mem (H_fin.mul_mem h17_mem
          (hw2_c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨3, by omega⟩
            (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))
          (H_fin.inv_mem h17_mem)
        rw [hw2_0, hw2_1, hw2_3, c3_conj] at hconj
        have s2 : c3 (⟨1, by omega⟩ : Fin k) ⟨0, by omega⟩ ⟨7, by omega⟩ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
          simp [c3, Equiv.swap_apply_def, Fin.ext_iff]
        have s3 : c3 (⟨1, by omega⟩ : Fin k) ⟨0, by omega⟩ ⟨7, by omega⟩ ⟨3, by omega⟩ = ⟨3, by omega⟩ := by
          simp [c3, Equiv.swap_apply_def, Fin.ext_iff]
        have s1 : c3 (⟨1, by omega⟩ : Fin k) ⟨0, by omega⟩ ⟨7, by omega⟩ ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
          simp [c3, Equiv.swap_apply_def, Fin.ext_iff]
        rwa [s2, s3, s1] at hconj
      have hc236 : c3 (⟨2, by omega⟩ : Fin k) ⟨3, by omega⟩ ⟨6, by omega⟩ ∈ H_fin := by
        have hconj := H_fin.mul_mem (H_fin.mul_mem hC2_mem hc230) (H_fin.inv_mem hC2_mem)
        rw [c3_conj] at hconj
        have s2 : C₂ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by simp [C₂, c3, Equiv.swap_apply_def, Fin.ext_iff]
        have s3 : C₂ ⟨3, by omega⟩ = ⟨3, by omega⟩ := by simp [C₂, c3, Equiv.swap_apply_def, Fin.ext_iff]
        have s0 : C₂ ⟨0, by omega⟩ = ⟨6, by omega⟩ := by simp [C₂, c3, Equiv.swap_apply_def, Fin.ext_iff]
        rwa [s2, s3, s0] at hconj
      have hc235 : c3 (⟨2, by omega⟩ : Fin k) ⟨3, by omega⟩ ⟨5, by omega⟩ ∈ H_fin := by
        have hconj := H_fin.mul_mem (H_fin.mul_mem hC2_mem hc236) (H_fin.inv_mem hC2_mem)
        rw [c3_conj] at hconj
        have s2 : C₂ ⟨2, by omega⟩ = ⟨2, by omega⟩ := by simp [C₂, c3, Equiv.swap_apply_def, Fin.ext_iff]
        have s3 : C₂ ⟨3, by omega⟩ = ⟨3, by omega⟩ := by simp [C₂, c3, Equiv.swap_apply_def, Fin.ext_iff]
        have s6 : C₂ ⟨6, by omega⟩ = ⟨5, by omega⟩ := by simp [C₂, c3, Equiv.swap_apply_def, Fin.ext_iff]
        rwa [s2, s3, s6] at hconj
      have halt_fin : alternatingGroup (Fin k) ≤ H_fin := by
        refine three_cycles_gen_alternating_of_star H_fin ⟨2, by omega⟩ ⟨3, by omega⟩
          (by simp [Fin.ext_iff]) fun j hj2 hj3 => ?_
        have hj2' : j.1 ≠ 2 := fun h => hj2 (Fin.ext h)
        have hj3' : j.1 ≠ 3 := fun h => hj3 (Fin.ext h)
        by_cases hj0 : j.1 = 0
        · have : j = ⟨0, by omega⟩ := Fin.ext hj0; rwa [this]
        · by_cases hj1 : j.1 = 1
          · have : j = ⟨1, by omega⟩ := Fin.ext hj1
            rw [this, ← hw2_0, ← hw2_1, ← hw2_3]
            exact hw2_c3 _ _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
          · by_cases hj4 : j.1 = 4
            · have : j = ⟨4, by omega⟩ := Fin.ext hj4
              rw [this, ← hw2_0, ← hw2_1, ← hw2_2]
              exact hw2_c3 _ _ _ (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
            · by_cases hj5 : j.1 = 5
              · have : j = ⟨5, by omega⟩ := Fin.ext hj5; rwa [this]
              · by_cases hj6 : j.1 = 6
                · have : j = ⟨6, by omega⟩ := Fin.ext hj6; rwa [this]
                · have hj7 : 7 ≤ j.1 := by omega
                  have : j = w₂ ⟨j.1 - 3, by omega⟩ := by
                    apply Fin.ext
                    rw [hw2_val]
                    dsimp only
                    split_ifs <;> omega
                  rw [this, ← hw2_0, ← hw2_1]
                  exact hw2_c3 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨j.1 - 3, by omega⟩
                    (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]; omega)
      let g_sub : Perm {x : Fin m // x ≠ x₀} :=
        { toFun := fun y => ⟨g y.1, fun h => y.2 (g.injective (h.trans hx0.symm))⟩
          invFun := fun y => ⟨g⁻¹ y.1, fun h => y.2 (g⁻¹.injective (h.trans (g.injective (by simp [hx0])).symm))⟩
          left_inv := fun y => Subtype.ext (by simp)
          right_inv := fun y => Subtype.ext (by simp) }
      let g_fin : Perm (Fin k) := Equiv.permCongr v.symm g_sub
      have hg_eq : extendEmbHom w g_fin = g := by
        ext x
        by_cases hx : x = x₀
        · have hx0_not : x₀ ∉ Set.range w := fun h => ((hrange_w x₀).1 h) rfl
          rw [hx, extendEmbHom_apply_not_mem w g_fin hx0_not, hx0]
        · obtain ⟨i, rfl⟩ := (hrange_w x).2 hx
          rw [extendEmbHom_apply]
          change (v (v.symm (g_sub (v i)))).1.1 = (g (v i).1).1
          rw [v.apply_symm_apply]; rfl
      have hg_alt : g_fin ∈ alternatingGroup (Fin k) := by
        rw [Perm.mem_alternatingGroup] at hg ⊢
        have := Equiv.Perm.sign_ofSubtype (Equiv.permCongr w.toEquivRange g_fin)
        have h_eq' : Equiv.Perm.ofSubtype (Equiv.permCongr w.toEquivRange g_fin) = g := hg_eq
        rw [h_eq', hg] at this; simpa using this.symm
      have hmap : Subgroup.map (extendEmbHom w) H_fin ≤ Subgroup.closure ({σ₀, h} : Set (Perm (Fin m))) := by
        dsimp only [H_fin]
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨s, rfl | rfl, rfl⟩
        · exact Subgroup.subset_closure (by simp [hσ_eq])
        · exact Subgroup.subset_closure (by simp [h])
      rw [← hg_eq]; exact hmap ⟨g_fin, halt_fin hg_alt, rfl⟩

private theorem tupleOrbP_nodup {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (t : ℕ) :
    ∀ B ∈ (Core.tupleOrbP f a t).run O, B.Nodup := by
  set cands := (Core.candsP f a t).run O
  have hcands : cands = (List.range (t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1)).map
      fun k => (k + 1, (Core.injCheckP f a t (k + 1)).run O) := by
    simp only [cands, Core.candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure',
      Core.length_tupleList]
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := Core.exists_tuple_injective ℓ t
  have hsome : (cands.find? (fun p : ℕ × Bool => p.2)).isSome := by
    rw [List.find?_isSome]
    refine ⟨(c₀, true), ?_, rfl⟩
    rw [hcands, List.mem_map]
    exact ⟨c₀ - 1, List.mem_range.2 (by omega), by
      rw [Nat.sub_add_cancel hc₀1, (Core.injCheck_spec hO hg t c₀ hc₀1).2 hc₀]⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  have hrun : (Core.tupleOrbP f a t).run O = (Core.orbitsWithP f a t p.1).run O := by
    simp only [Core.tupleOrbP, Prog.run_bind]
    change (match cands.find? (fun p : ℕ × Bool => p.2) with
      | none => pure []
      | some p => Core.orbitsWithP f a t p.1).run O = _
    rw [hp]
  rw [hrun]
  intro B hB
  simp only [Core.orbitsWithP, Prog.run_bind, Core.run_powQP hO, Core.run_valsS,
    List.map_map, Prog.run_mapM, Core.run_factorQP, Core.length_tupleList] at hB
  obtain ⟨h, _, rfl⟩ := List.mem_map.1 hB
  simp only [Core.blockP, Prog.run_bind, Prog.run_mapM, Prog.run_pure', Core.zip_map_self,
    List.map_map]
  have hmap_filter : ∀ (l : List (Fin t ↪ Fin f.natDegree)) (p : (Fin t ↪ Fin f.natDegree) → Bool),
      ((l.map fun x => (x, p x)).filter (·.2)).map (·.1) = l.filter p := fun l p => by
    induction l with
    | nil => rfl
    | cons y ys ih => simp only [List.map_cons, List.filter_cons]; cases p y <;> simp [ih]
  dsimp only [Function.comp_apply]
  change (((Core.tupleList t f.natDegree).map fun x =>
    (x, (Core.closeP ((1 / 4 : ℚ) ^ Core.tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) p.1)
      (Core.tupVal O f a t p.1 x)
      (ansRoots O h (Core.tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) p.1 + 2))).run O)).filter (·.2)).map (·.1) |>.Nodup
  rw [hmap_filter]
  exact (Core.nodup_tupleList t f.natDegree).filter _

private def sameBlk {a b m : ℕ} (P : Equipartition a b m) (x y : Fin m) : Prop :=
  ∃ B ∈ P.1, x ∈ B ∧ y ∈ B

private instance sameBlk_dec {a b m : ℕ} (P : Equipartition a b m) (x y : Fin m) :
    Decidable (sameBlk P x y) := by
  unfold sameBlk; infer_instance

private theorem sameBlk_baseEquipartition {a b m : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hm : m = a * b)
    (x y : Fin m) :
    sameBlk (baseEquipartition a b m ha hb hm) x y ↔ x.1 / a = y.1 / a := by
  constructor
  · rintro ⟨B, hB, hx, hy⟩
    simp only [baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB
    obtain ⟨j, rfl⟩ := hB
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    exact hx.trans hy.symm
  · intro hdiv
    have hlt : x.1 / a < b := Nat.div_lt_of_lt_mul (by rw [← hm]; exact x.2)
    refine ⟨(Finset.univ : Finset (Fin m)).filter (fun i => i.1 / a = x.1 / a), ?_, ?_, ?_⟩
    · exact Finset.mem_image.2 ⟨⟨x.1 / a, hlt⟩, Finset.mem_univ _, rfl⟩
    · simp
    · simp [hdiv]

private theorem sameBlk_partAct {a b m : ℕ} (σ : Perm (Fin m)) (P : Equipartition a b m)
    (x y : Fin m) :
    sameBlk (partAct σ P) (σ x) (σ y) ↔ sameBlk P x y := by
  constructor
  · rintro ⟨B, hB, hx, hy⟩
    obtain ⟨B₀, hB₀, rfl⟩ := (partAct_swap_mem_iff P σ B).1 hB
    simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    exact ⟨B₀, hB₀, σ.injective hux ▸ hu, σ.injective hvy ▸ hv⟩
  · rintro ⟨B₀, hB₀, hx, hy⟩
    exact ⟨B₀.map σ.toEmbedding, (partAct_swap_mem_iff P σ _).2 ⟨B₀, hB₀, rfl⟩,
      Finset.mem_map.2 ⟨x, hx, rfl⟩, Finset.mem_map.2 ⟨y, hy, rfl⟩⟩

private theorem commonBlkCard_partAct {a b m : ℕ} (σ : Perm (Fin m)) (P Q : Equipartition a b m)
    (hP : partAct σ P = P) (hQ : partAct σ Q = Q) (x : Fin m) :
    ((Finset.univ : Finset (Fin m)).filter fun y => sameBlk P (σ x) y ∧ sameBlk Q (σ x) y).card =
      ((Finset.univ : Finset (Fin m)).filter fun y => sameBlk P x y ∧ sameBlk Q x y).card := by
  refine Finset.card_bij (fun y _ => σ⁻¹ y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    constructor
    · have h1 := (sameBlk_partAct σ P x (σ⁻¹ y)).1
      rw [hP, perm_apply_inv_self] at h1
      exact h1 hy.1
    · have h2 := (sameBlk_partAct σ Q x (σ⁻¹ y)).1
      rw [hQ, perm_apply_inv_self] at h2
      exact h2 hy.2
  · intro y₁ _ y₂ _ h
    exact σ⁻¹.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    refine ⟨σ y, ⟨?_, ?_⟩, σ.symm_apply_apply y⟩
    · have := (sameBlk_partAct σ P x y).2 hy.1
      rwa [hP] at this
    · have := (sameBlk_partAct σ Q x y).2 hy.2
      rwa [hQ] at this

private theorem commonBlkCard_swap_base {a b m : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hm : m = a * b)
    (y₁ : Fin m) (hy₁ : y₁.1 / a = 1) (x : Fin m) :
    let P₀ := baseEquipartition a b m (by omega) (by omega) hm
    let x₀ : Fin m := ⟨0, by rw [hm]; nlinarith⟩
    let P₁ := partAct (Equiv.swap x₀ y₁) P₀
    ((Finset.univ : Finset (Fin m)).filter fun z => sameBlk P₀ x z ∧ sameBlk P₁ x z).card = 1 ↔
      x = x₀ ∨ x = y₁ := by
  intro P₀ x₀ P₁
  have ha0 : 0 < a := by omega
  have hm3 : 3 ≤ m := by rw [hm]; nlinarith
  have hm2a : a + 2 < m := by rw [hm]; nlinarith
  have hx0_div : x₀.1 / a = 0 := by simp [x₀]
  have hx0_ne_y1 : x₀ ≠ y₁ := fun h => by rw [← h, hx0_div] at hy₁; omega
  have hS_eq : ∀ z : Fin m,
      sameBlk P₁ x z ↔ (Equiv.swap x₀ y₁ x).1 / a = (Equiv.swap x₀ y₁ z).1 / a := fun z => by
    have h1 := sameBlk_partAct (Equiv.swap x₀ y₁) P₀ (Equiv.swap x₀ y₁ x) (Equiv.swap x₀ y₁ z)
    simp only [← Perm.mul_apply, Equiv.swap_mul_self, Perm.coe_one, id_eq] at h1
    change sameBlk P₁ x z ↔ sameBlk P₀ (Equiv.swap x₀ y₁ x) (Equiv.swap x₀ y₁ z) at h1
    rw [sameBlk_baseEquipartition] at h1
    exact h1
  let S := (Finset.univ : Finset (Fin m)).filter fun z => sameBlk P₀ x z ∧ sameBlk P₁ x z
  by_cases hxx0 : x = x₀
  · subst hxx0
    have hS1 : S = {x₀} := by
      ext z
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P₀, sameBlk_baseEquipartition,
        hS_eq, Finset.mem_singleton]
      constructor
      · rintro ⟨hz0, hz1⟩
        rw [Equiv.swap_apply_left] at hz1
        rw [hy₁] at hz1
        rw [hx0_div] at hz0
        by_contra hne
        by_cases hzy : z = y₁
        · rw [hzy, hy₁] at hz0; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hne hzy] at hz1
          rw [← hz0] at hz1; omega
      · rintro rfl; exact ⟨rfl, rfl⟩
    change S.card = 1 ↔ x₀ = x₀ ∨ x₀ = y₁
    rw [hS1, Finset.card_singleton]
    simp
  · by_cases hxy1 : x = y₁
    · subst hxy1
      have hS1 : S = {x} := by
        ext z
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P₀, sameBlk_baseEquipartition,
          hS_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨hz0, hz1⟩
          rw [Equiv.swap_apply_right] at hz1
          rw [hx0_div] at hz1
          by_contra hne
          by_cases hzx0 : z = x₀
          · rw [hzx0, hx0_div] at hz0; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hzx0 hne] at hz1
            rw [← hz0] at hz1; omega
        · rintro rfl; exact ⟨rfl, rfl⟩
      change S.card = 1 ↔ x = x₀ ∨ x = x
      rw [hS1, Finset.card_singleton]
      simp
    · have hfalse : ¬ (x = x₀ ∨ x = y₁) := by tauto
      change S.card = 1 ↔ x = x₀ ∨ x = y₁
      rw [iff_false_right hfalse]
      have hsub : ∃ w : Fin m, w ≠ x ∧ w ∈ S := by
        by_cases hx0 : x.1 / a = 0
        · let w : Fin m := ⟨if x.1 = 1 then 2 else 1, by split_ifs <;> omega⟩
          have hwx : w ≠ x := fun h => by
            have := congrArg Fin.val h; simp only [w] at this; split_ifs at this <;> omega
          have hw_div : w.1 / a = 0 := by
            simp only [w]
            split_ifs <;> exact Nat.div_eq_of_lt (by omega)
          have hwx0 : w ≠ x₀ := fun h => by
            have := congrArg Fin.val h; simp only [w, x₀] at this; split_ifs at this <;> omega
          have hwy1 : w ≠ y₁ := fun h => by rw [← h, hw_div] at hy₁; omega
          refine ⟨w, hwx, ?_⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P₀, sameBlk_baseEquipartition,
            hS_eq]
          rw [Equiv.swap_apply_of_ne_of_ne hxx0 hxy1, Equiv.swap_apply_of_ne_of_ne hwx0 hwy1]
          exact ⟨hx0.trans hw_div.symm, hx0.trans hw_div.symm⟩
        · by_cases hx1 : x.1 / a = 1
          · have hwy1 : ∃ w' : Fin m, w' ≠ x ∧ w' ≠ x₀ ∧ w' ≠ y₁ ∧ w'.1 / a = 1 := by
              let t₁ : Fin m := ⟨a, by omega⟩
              let t₂ : Fin m := ⟨a + 1, by omega⟩
              let t₃ : Fin m := ⟨a + 2, by omega⟩
              by_cases h1 : x ≠ t₁ ∧ y₁ ≠ t₁
              · exact ⟨t₁, h1.1.symm, fun h => by
                    have := congrArg Fin.val h; simp [t₁, x₀] at this; omega,
                  h1.2.symm, by simp [t₁, Nat.div_self ha0]⟩
              · by_cases h2 : x ≠ t₂ ∧ y₁ ≠ t₂
                · exact ⟨t₂, h2.1.symm, fun h => by
                      have := congrArg Fin.val h; simp [t₂, x₀] at this,
                    h2.2.symm, by
                      simp only [t₂]
                      rw [Nat.add_comm, Nat.add_div_right _ ha0, Nat.div_eq_of_lt (by omega), zero_add]⟩
                · have ht12 : t₁ ≠ t₂ := fun e => by have := congrArg Fin.val e; simp [t₁, t₂] at this
                  have hxt : x = t₁ ∨ x = t₂ := by
                    by_contra hno; push Not at hno
                    have hy12 : y₁ = t₁ ∧ y₁ = t₂ := ⟨by tauto, by tauto⟩
                    exact ht12 (hy12.1.symm.trans hy12.2)
                  have hyt : y₁ = t₁ ∨ y₁ = t₂ := by
                    by_contra hno; push Not at hno
                    have hx12 : x = t₁ ∧ x = t₂ := ⟨by tauto, by tauto⟩
                    exact ht12 (hx12.1.symm.trans hx12.2)
                  refine ⟨t₃, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
                  · have hv_eq := congrArg Fin.val h
                    rcases hxt with h_eq | h_eq <;> rw [h_eq] at hv_eq <;> simp [t₁, t₂, t₃] at hv_eq
                  · have hv_eq := congrArg Fin.val h; simp [t₃, x₀] at hv_eq
                  · have hv_eq := congrArg Fin.val h
                    rcases hyt with h_eq | h_eq <;> rw [h_eq] at hv_eq <;> simp [t₁, t₂, t₃] at hv_eq
                  · simp only [t₃]
                    rw [Nat.add_comm, Nat.add_div_right _ ha0, Nat.div_eq_of_lt (by omega), zero_add]
            obtain ⟨w', hwx', hwx0', hwy1', hw'_div⟩ := hwy1
            refine ⟨w', hwx', ?_⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P₀, sameBlk_baseEquipartition,
              hS_eq]
            rw [Equiv.swap_apply_of_ne_of_ne hxx0 hxy1, Equiv.swap_apply_of_ne_of_ne hwx0' hwy1']
            exact ⟨hx1.trans hw'_div.symm, hx1.trans hw'_div.symm⟩
          · let j := x.1 / a
            let w : Fin m := ⟨if x.1 % a = 0 then j * a + 1 else j * a, by
              have hjb : j < b := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x.2 hm)
              exact lt_of_lt_of_eq (by split_ifs <;> nlinarith) hm.symm⟩
            have hwx : w ≠ x := fun h => by
              have := congrArg Fin.val h; simp only [w] at this
              have hdm := Nat.div_add_mod x.1 a
              rw [mul_comm a j] at hdm
              split_ifs at this with hm0
              · omega
              · omega
            have hw_div : w.1 / a = j := by
              simp only [w]
              split_ifs
              · rw [add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt (by omega), zero_add]
              · exact Nat.mul_div_left _ ha0
            have hwx0 : w ≠ x₀ := fun h => by rw [h, hx0_div] at hw_div; exact hx0 hw_div.symm
            have hwy1 : w ≠ y₁ := fun h => by rw [h, hy₁] at hw_div; exact hx1 hw_div.symm
            refine ⟨w, hwx, ?_⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P₀, sameBlk_baseEquipartition,
              hS_eq]
            rw [Equiv.swap_apply_of_ne_of_ne hxx0 hxy1, Equiv.swap_apply_of_ne_of_ne hwx0 hwy1]
            exact ⟨hw_div.symm, hw_div.symm⟩
      obtain ⟨w, hwx, hwS⟩ := hsub
      have hxS : x ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, P₀, sameBlk_baseEquipartition, hS_eq]
      have hgt : 1 < S.card := Finset.one_lt_card.2 ⟨w, hwS, x, hxS, hwx⟩
      omega

private theorem equipartition_transitive {a b m : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hm : m = a * b)
    (P : Equipartition a b m) :
    ∃ σ ∈ alternatingGroup (Fin m),
      partAct σ (baseEquipartition a b m (by omega) (by omega) hm) = P := by
  classical
  have ha0 : 0 < a := by omega
  let P₀ := baseEquipartition a b m (by omega) (by omega) hm
  let φB : Fin b ≃ {B : Finset (Fin m) // B ∈ P.1} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, P.2.1])).symm
  let φE : ∀ j : Fin b, Fin a ≃ (φB j).1 := fun j =>
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, P.2.2.1 _ (φB j).2])).symm
  let fP : Fin b × Fin a → Fin m := fun p => (φE p.1 p.2).1
  have hfP_inj : Function.Injective fP := by
    intro p₁ p₂ h
    have h1 : (φE p₁.1 p₁.2).1 ∈ (φB p₁.1).1 := (φE p₁.1 p₁.2).2
    have h2 : (φE p₂.1 p₂.2).1 ∈ (φB p₂.1).1 := (φE p₂.1 p₂.2).2
    have hB : p₁.1 = p₂.1 := by
      by_contra hne
      have hBne : (φB p₁.1).1 ≠ (φB p₂.1).1 := fun heq => hne (φB.injective (Subtype.ext heq))
      have h2' : (φE p₁.1 p₁.2).1 ∈ (φB p₂.1).1 := by
        change fP p₁ ∈ (φB p₂.1).1; rw [h]; exact h2
      exact Finset.disjoint_left.1 (P.2.2.2.1 _ (φB p₁.1).2 _ (φB p₂.1).2 hBne) h1 h2'
    have hp2 : p₁.2 = p₂.2 := by
      rcases p₁ with ⟨b₁, a₁⟩
      rcases p₂ with ⟨b₂, a₂⟩
      dsimp at hB h ⊢
      subst hB
      exact (φE b₁).injective (Subtype.ext h)
    exact Prod.ext hB hp2
  have hfP_bij : Function.Bijective fP :=
    (Fintype.bijective_iff_injective_and_card fP).2
      ⟨hfP_inj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
        mul_comm, hm]⟩
  let eP : Fin b × Fin a ≃ Fin m := Equiv.ofBijective fP hfP_bij
  let e₀ : Fin m ≃ Fin b × Fin a :=
    { toFun := fun i => (⟨i.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 hm)⟩,
        ⟨i.1 % a, Nat.mod_lt _ ha0⟩)
      invFun := fun p => ⟨p.1.1 * a + p.2.1, by rw [hm]; nlinarith [p.1.2, p.2.2]⟩
      left_inv := fun i => Fin.ext (by dsimp only; rw [mul_comm (i.1 / a) a, Nat.div_add_mod])
      right_inv := fun p => Prod.ext
        (Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt p.2.2, zero_add]))
        (Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2])) }
  let σ₀ : Perm (Fin m) := e₀.trans eP
  have hσ₀_act : partAct σ₀ P₀ = P := by
    ext B
    rw [partAct_swap_mem_iff]
    constructor
    · rintro ⟨B₀, hB₀, rfl⟩
      simp only [P₀, baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB₀
      obtain ⟨j, rfl⟩ := hB₀
      have hBeq : ((Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = j.1).map σ₀.toEmbedding =
          (φB j).1 := by
        ext y
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨i, hi, rfl⟩
          have hj : (e₀ i).1 = j := Fin.ext hi
          simp only [σ₀, Equiv.trans_apply, eP, Equiv.ofBijective_apply, fP]
          rw [hj]
          exact (φE j (e₀ i).2).2
        · intro hy
          obtain ⟨t, ht⟩ := (φE j).surjective ⟨y, hy⟩
          refine ⟨e₀.symm (j, t), ?_, ?_⟩
          · simp only [e₀, Equiv.coe_fn_symm_mk]
            rw [add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt t.2, zero_add]
          · simp only [σ₀, Equiv.trans_apply, Equiv.apply_symm_apply, eP, Equiv.ofBijective_apply, fP]
            exact congrArg Subtype.val ht
      rw [hBeq]
      exact (φB j).2
    · intro hB
      obtain ⟨j, hj⟩ := φB.surjective ⟨B, hB⟩
      refine ⟨(Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = j.1,
        Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
      have hBeq : B = (φB j).1 := congrArg Subtype.val hj.symm
      rw [hBeq]
      apply Finset.ext; intro y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding]
      constructor
      · intro hy
        obtain ⟨t, ht⟩ := (φE j).surjective ⟨y, hy⟩
        refine ⟨e₀.symm (j, t), ?_, ?_⟩
        · simp only [e₀, Equiv.coe_fn_symm_mk]
          rw [add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt t.2, zero_add]
        · simp only [σ₀, Equiv.trans_apply, Equiv.apply_symm_apply, eP, Equiv.ofBijective_apply, fP]
          exact congrArg Subtype.val ht
      · rintro ⟨i, hi, rfl⟩
        have hj' : (e₀ i).1 = j := Fin.ext hi
        simp only [σ₀, Equiv.trans_apply, eP, Equiv.ofBijective_apply, fP]
        rw [hj']
        exact (φE j (e₀ i).2).2
  let x₀ : Fin m := ⟨0, by rw [hm]; nlinarith⟩
  let x₁ : Fin m := ⟨1, by rw [hm]; nlinarith⟩
  have h01 : x₀ ≠ x₁ := fun h => by have := congrArg Fin.val h; simp [x₀, x₁] at this
  have hsw_fix : partAct (Equiv.swap x₀ x₁) P₀ = P₀ := by
    ext B
    rw [partAct_swap_mem_iff]
    have hmap : ∀ B₀ ∈ P₀.1, B₀.map (Equiv.swap x₀ x₁).toEmbedding = B₀ := by
      intro B₀ hB₀
      simp only [P₀, baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB₀
      obtain ⟨j, rfl⟩ := hB₀
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiv0 : x₀.1 / a = 0 := by simp [x₀]
      have hdiv1 : x₁.1 / a = 0 := by rw [show x₁.1 = 1 from rfl]; exact Nat.div_eq_of_lt (by omega)
      constructor
      · rintro ⟨u, hu, rfl⟩
        by_cases h0 : u = x₀
        · rw [h0, Equiv.swap_apply_left, hdiv1, ← hdiv0, ← h0]; exact hu
        · by_cases h1 : u = x₁
          · rw [h1, Equiv.swap_apply_right, hdiv0, ← hdiv1, ← h1]; exact hu
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hu
      · intro hz
        refine ⟨Equiv.swap x₀ x₁ z, ?_, Equiv.swap_apply_self _ _ _⟩
        by_cases h0 : z = x₀
        · rw [h0, Equiv.swap_apply_left, hdiv1, ← hdiv0, ← h0]; exact hz
        · by_cases h1 : z = x₁
          · rw [h1, Equiv.swap_apply_right, hdiv0, ← hdiv1, ← h1]; exact hz
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hz
    constructor
    · rintro ⟨B₀, hB₀, rfl⟩; rwa [hmap B₀ hB₀]
    · intro hB; exact ⟨B, hB, (hmap B hB).symm⟩
  by_cases hs : σ₀ ∈ alternatingGroup (Fin m)
  · exact ⟨σ₀, hs, hσ₀_act⟩
  · refine ⟨σ₀ * Equiv.swap x₀ x₁, ?_, ?_⟩
    · rw [Perm.mem_alternatingGroup] at hs ⊢
      have hsws : Perm.sign (Equiv.swap x₀ x₁) = -1 := Perm.sign_swap h01
      have h1 : Perm.sign σ₀ = -1 := by
        rcases Int.units_eq_one_or (Perm.sign σ₀) with h | h
        · exact absurd h hs
        · exact h
      rw [map_mul, h1, hsws]; rfl
    · have hmul : partAct (σ₀ * Equiv.swap x₀ x₁) P₀ = partAct σ₀ (partAct (Equiv.swap x₀ x₁) P₀) := by
        have := congrArg (· P₀) ((partActHom a b m).map_mul σ₀ (Equiv.swap x₀ x₁))
        exact this
      rw [hmul, hsw_fix, hσ₀_act]

private theorem stab_baseEquipartition_two_trans {a b m : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hm : m = a * b)
    {x₁ y₁ x₂ y₂ : Fin m} (h1 : x₁ ≠ y₁) (h2 : x₂ ≠ y₂)
    (hs1 : x₁.1 / a = y₁.1 / a) (hs2 : x₂.1 / a = y₂.1 / a) :
    ∃ σ ∈ alternatingGroup (Fin m),
      partAct σ (baseEquipartition a b m (by omega) (by omega) hm) =
        baseEquipartition a b m (by omega) (by omega) hm ∧
      σ x₁ = x₂ ∧ σ y₁ = y₂ := by
  have ha0 : 0 < a := by omega
  let P₀ := baseEquipartition a b m (by omega) (by omega) hm
  let j₁ : Fin b := ⟨x₁.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x₁.2 hm)⟩
  let j₂ : Fin b := ⟨x₂.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq x₂.2 hm)⟩
  let e₀ : Fin m ≃ Fin b × Fin a :=
    { toFun := fun i => (⟨i.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 hm)⟩,
        ⟨i.1 % a, Nat.mod_lt _ ha0⟩)
      invFun := fun p => ⟨p.1.1 * a + p.2.1, by rw [hm]; nlinarith [p.1.2, p.2.2]⟩
      left_inv := fun i => Fin.ext (by dsimp only; rw [mul_comm (i.1 / a) a, Nat.div_add_mod])
      right_inv := fun p => Prod.ext
        (Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt p.2.2, zero_add]))
        (Fin.ext (by dsimp only; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2])) }
  let β : Perm (Fin b) := Equiv.swap j₁ j₂
  let τ_blk : Perm (Fin m) :=
    e₀.symm.permCongr (Equiv.prodCongr β (Equiv.refl (Fin a)))
  have hτ_div : ∀ i : Fin m, (τ_blk i).1 / a =
      (β ⟨i.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.2 hm)⟩).1 := by
    intro i
    simp only [τ_blk, Equiv.permCongr_apply, Equiv.symm_symm, Equiv.prodCongr_apply,
      Equiv.refl_apply, e₀, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Prod.map_fst, Prod.map_snd]
    rw [add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt (Nat.mod_lt _ ha0), zero_add]
  have hτ_fix : partAct τ_blk P₀ = P₀ := by
    ext B
    rw [partAct_swap_mem_iff]
    have himg : ∀ j : Fin b, ((Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = j.1).map
        τ_blk.toEmbedding = (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = (β j).1 := by
      intro j
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rw [hτ_div]; exact congrArg (fun x : Fin b => (β x).1) (Fin.ext hi)
      · intro hz
        refine ⟨τ_blk⁻¹ z, ?_, τ_blk.apply_symm_apply z⟩
        have h := hτ_div (τ_blk⁻¹ z)
        have hinv : τ_blk (τ_blk⁻¹ z) = z := by
          rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
        rw [hinv, hz] at h
        exact congrArg Fin.val (β.injective (Fin.ext h.symm))
    constructor
    · rintro ⟨B₀, hB₀, rfl⟩
      simp only [P₀, baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB₀
      obtain ⟨j, rfl⟩ := hB₀
      rw [himg j]
      exact Finset.mem_image.2 ⟨β j, Finset.mem_univ _, rfl⟩
    · intro hB
      simp only [P₀, baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB
      obtain ⟨j, rfl⟩ := hB
      refine ⟨(Finset.univ : Finset (Fin m)).filter fun i => i.1 / a = (β⁻¹ j).1,
        Finset.mem_image.2 ⟨β⁻¹ j, Finset.mem_univ _, rfl⟩, ?_⟩
      have hbinv : β (β⁻¹ j) = j := by
        rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
      rw [himg (β⁻¹ j), hbinv]
  let z₁ := τ_blk x₁
  let z₂ := τ_blk y₁
  have hz1_div : z₁.1 / a = j₂.1 := by rw [hτ_div]; simp [β, j₁]
  have hz2_div : z₂.1 / a = j₂.1 := by
    rw [hτ_div]
    have hy1_eq : (⟨y₁.1 / a, Nat.div_lt_of_lt_mul (lt_of_lt_of_eq y₁.2 hm)⟩ : Fin b) = j₁ :=
      Fin.ext hs1.symm
    rw [hy1_eq]; simp [β]
  have hz12 : z₁ ≠ z₂ := fun h => h1 (τ_blk.injective h)
  let s₁ := Equiv.swap z₁ x₂
  let w₂ := s₁ z₂
  have hw2_div : w₂.1 / a = j₂.1 := by
    dsimp [w₂, s₁, Equiv.swap_apply_def]
    split_ifs <;> simp [hz2_div, hz1_div, j₂]
  have hw2_ne_x2 : w₂ ≠ x₂ := fun h => hz12.symm (s₁.injective (h.trans (Equiv.swap_apply_left z₁ x₂).symm))
  let s₂ := Equiv.swap w₂ y₂
  let γ : Perm (Fin m) := s₂ * s₁
  have hswap_fix : ∀ u v : Fin m, u.1 / a = v.1 / a → partAct (Equiv.swap u v) P₀ = P₀ := by
    intro u v huv
    ext B
    rw [partAct_swap_mem_iff]
    have hmap : ∀ B₀ ∈ P₀.1, B₀.map (Equiv.swap u v).toEmbedding = B₀ := by
      intro B₀ hB₀
      simp only [P₀, baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB₀
      obtain ⟨j, rfl⟩ := hB₀
      ext z
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ht, rfl⟩
        by_cases htu : t = u
        · rw [htu, Equiv.swap_apply_left, ← huv, ← htu]; exact ht
        · by_cases htv : t = v
          · rw [htv, Equiv.swap_apply_right, huv, ← htv]; exact ht
          · rw [Equiv.swap_apply_of_ne_of_ne htu htv]; exact ht
      · intro hz
        refine ⟨Equiv.swap u v z, ?_, Equiv.swap_apply_self _ _ _⟩
        by_cases hzu : z = u
        · rw [hzu, Equiv.swap_apply_left, ← huv, ← hzu]; exact hz
        · by_cases hzv : z = v
          · rw [hzv, Equiv.swap_apply_right, huv, ← hzv]; exact hz
          · rw [Equiv.swap_apply_of_ne_of_ne hzu hzv]; exact hz
    constructor
    · rintro ⟨B₀, hB₀, rfl⟩; rwa [hmap B₀ hB₀]
    · intro hB; exact ⟨B, hB, (hmap B hB).symm⟩
  have hs1_fix : partAct s₁ P₀ = P₀ := hswap_fix z₁ x₂ (by simp [hz1_div, j₂])
  have hs2_fix : partAct s₂ P₀ = P₀ := hswap_fix w₂ y₂ (by simp [hw2_div, j₂, hs2])
  let σ₀ := γ * τ_blk
  have hσ₀_fix : partAct σ₀ P₀ = P₀ := by
    have h1 := congrArg (· P₀) ((partActHom a b m).map_mul γ τ_blk)
    have h2 := congrArg (· P₀) ((partActHom a b m).map_mul s₂ s₁)
    change partAct (γ * τ_blk) P₀ = partAct γ (partAct τ_blk P₀) at h1
    change partAct (s₂ * s₁) P₀ = partAct s₂ (partAct s₁ P₀) at h2
    rw [h1, hτ_fix, h2, hs1_fix, hs2_fix]
  have hσ₀_x1 : σ₀ x₁ = x₂ := by
    change s₂ (s₁ (τ_blk x₁)) = x₂
    change s₂ (s₁ z₁) = x₂
    rw [show s₁ z₁ = x₂ from Equiv.swap_apply_left z₁ x₂]
    exact Equiv.swap_apply_of_ne_of_ne hw2_ne_x2.symm h2
  have hσ₀_y1 : σ₀ y₁ = y₂ := by
    change s₂ (s₁ z₂) = y₂
    exact Equiv.swap_apply_left w₂ y₂
  let j₃ : Fin b := if j₂.1 = 0 then ⟨1, hb⟩ else ⟨0, by omega⟩
  have hj3_ne : j₃ ≠ j₂ := fun h => by
    have := congrArg Fin.val h; dsimp [j₃] at this; split_ifs at this <;> dsimp at this <;> omega
  let u₀ : Fin m := ⟨j₃.1 * a, by rw [hm]; nlinarith [j₃.2]⟩
  let v₀ : Fin m := ⟨j₃.1 * a + 1, by rw [hm]; nlinarith [j₃.2]⟩
  have huv : u₀ ≠ v₀ := fun h => by have := congrArg Fin.val h; simp [u₀, v₀] at this
  have hu_div : u₀.1 / a = j₃.1 := by simp [u₀, Nat.mul_div_left _ ha0]
  have hv_div : v₀.1 / a = j₃.1 := by
    simp only [v₀]
    rw [add_comm, Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt (by omega), zero_add]
  have hu_ne_x2 : u₀ ≠ x₂ := fun h => hj3_ne (Fin.ext (by rw [← hu_div, h]))
  have hv_ne_x2 : v₀ ≠ x₂ := fun h => hj3_ne (Fin.ext (by rw [← hv_div, h]))
  have hu_ne_y2 : u₀ ≠ y₂ := fun h => hj3_ne (Fin.ext (by rw [← hu_div, h, ← hs2]))
  have hv_ne_y2 : v₀ ≠ y₂ := fun h => hj3_ne (Fin.ext (by rw [← hv_div, h, ← hs2]))
  by_cases hs : σ₀ ∈ alternatingGroup (Fin m)
  · exact ⟨σ₀, hs, hσ₀_fix, hσ₀_x1, hσ₀_y1⟩
  · refine ⟨Equiv.swap u₀ v₀ * σ₀, ?_, ?_, ?_, ?_⟩
    · rw [Perm.mem_alternatingGroup] at hs ⊢
      have h1 : Perm.sign σ₀ = -1 := by
        rcases Int.units_eq_one_or (Perm.sign σ₀) with h | h
        · exact absurd h hs
        · exact h
      rw [map_mul, Perm.sign_swap huv, h1]; rfl
    · have hmul := congrArg (· P₀) ((partActHom a b m).map_mul (Equiv.swap u₀ v₀) σ₀)
      change partAct (Equiv.swap u₀ v₀ * σ₀) P₀ = partAct (Equiv.swap u₀ v₀) (partAct σ₀ P₀) at hmul
      rw [hmul, hσ₀_fix, hswap_fix u₀ v₀ (hu_div.trans hv_div.symm)]
    · rw [Perm.mul_apply, hσ₀_x1, Equiv.swap_apply_of_ne_of_ne hu_ne_x2.symm hv_ne_x2.symm]
    · rw [Perm.mul_apply, hσ₀_y1, Equiv.swap_apply_of_ne_of_ne hu_ne_y2.symm hv_ne_y2.symm]

private theorem f1_block_stabilizer_gen {a_p b_p m : ℕ}
    (ha_ge : 3 ≤ a_p) (hb_ge : 2 ≤ b_p) (hm : m = a_p * b_p) (hm_ge : 8 ≤ m) :
    let P₀ := baseEquipartition a_p b_p m (by omega) (by omega) hm
    let x₀ : Fin m := ⟨0, by omega⟩
    let y₁ : Fin m := ⟨a_p, by rw [hm]; nlinarith⟩
    let y₂ : Fin m := ⟨a_p + 1, by rw [hm]; nlinarith⟩
    let P₁ := partAct (Equiv.swap x₀ y₁) P₀
    let P₂ := partAct (Equiv.swap x₀ y₂) P₀
    ∃ (σ₀ : Perm (Fin m)) (h_m : Perm (Fin m)),
      σ₀ ∈ alternatingGroup (Fin m) ∧ h_m ∈ alternatingGroup (Fin m) ∧
      h_m x₀ = x₀ ∧ h_m ≠ 1 ∧
      (∀ i : Fin 3, partAct σ₀ (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i) ∧
      (∀ g ∈ alternatingGroup (Fin m), g x₀ = x₀ →
        g ∈ Subgroup.closure ({σ₀, h_m} : Set (Perm (Fin m)))) := by
  intro P₀ x₀ y₁ y₂ P₁ P₂
  have hfix_elem : ∀ σ : Perm (Fin m),
      σ x₀ = x₀ → σ y₁ = y₁ → σ y₂ = y₂ → (∀ x, (σ x).1 / a_p = x.1 / a_p) →
      ∀ i : Fin 3, partAct σ (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i := by
    intro σ hx0 hy1 hy2 hdiv i
    have hp0 : partAct σ P₀ = P₀ := by
      ext B
      rw [partAct_swap_mem_iff]
      have hmB : ∀ B₀ ∈ P₀.1, B₀.map σ.toEmbedding = B₀ := by
        intro B₀ hB₀
        simp only [P₀, baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB₀
        obtain ⟨j, rfl⟩ := hB₀
        ext z
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
          true_and]
        constructor
        · rintro ⟨u, hu, rfl⟩; rw [hdiv]; exact hu
        · intro hz; refine ⟨σ⁻¹ z, ?_, σ.apply_symm_apply z⟩
          have := hdiv (σ⁻¹ z)
          have hinv : σ (σ⁻¹ z) = z := by
            rw [← Perm.mul_apply, mul_inv_cancel, Perm.coe_one, id_eq]
          rw [hinv] at this; rw [← this]; exact hz
      constructor
      · rintro ⟨B₀, hB₀, rfl⟩; rwa [hmB B₀ hB₀]
      · intro hB; exact ⟨B, hB, (hmB B hB).symm⟩
    have hcomm : ∀ y, σ y = y → σ x₀ = x₀ →
        σ * Equiv.swap x₀ y = Equiv.swap x₀ y * σ := by
      intro y hy h0
      ext z
      by_cases hz0 : z = x₀
      · subst hz0; simp [h0, hy]
      · by_cases hzy : z = y
        · subst hzy; simp [hy, h0]
        · have hz0' : σ z ≠ x₀ := fun h => hz0 (σ.injective (h.trans h0.symm))
          have hzy' : σ z ≠ y := fun h => hzy (σ.injective (h.trans hy.symm))
          simp [Equiv.swap_apply_of_ne_of_ne hz0 hzy, Equiv.swap_apply_of_ne_of_ne hz0' hzy']
    fin_cases i
    · exact hp0
    · change partAct σ (partAct (Equiv.swap x₀ y₁) P₀) = partAct (Equiv.swap x₀ y₁) P₀
      have hm1 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul σ (Equiv.swap x₀ y₁))
      have hm2 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul (Equiv.swap x₀ y₁) σ)
      change partAct (σ * Equiv.swap x₀ y₁) P₀ = partAct σ (partAct (Equiv.swap x₀ y₁) P₀) at hm1
      change partAct (Equiv.swap x₀ y₁ * σ) P₀ = partAct (Equiv.swap x₀ y₁) (partAct σ P₀) at hm2
      rw [← hm1, hcomm y₁ hy1 hx0, hm2, hp0]
    · change partAct σ (partAct (Equiv.swap x₀ y₂) P₀) = partAct (Equiv.swap x₀ y₂) P₀
      have hm1 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul σ (Equiv.swap x₀ y₂))
      have hm2 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul (Equiv.swap x₀ y₂) σ)
      change partAct (σ * Equiv.swap x₀ y₂) P₀ = partAct σ (partAct (Equiv.swap x₀ y₂) P₀) at hm1
      change partAct (Equiv.swap x₀ y₂ * σ) P₀ = partAct (Equiv.swap x₀ y₂) (partAct σ P₀) at hm2
      rw [← hm1, hcomm y₂ hy2 hx0, hm2, hp0]
  by_cases ha4 : 4 ≤ a_p
  · let x₁ : Fin m := ⟨1, by omega⟩
    let x₂ : Fin m := ⟨2, by omega⟩
    let x₃ : Fin m := ⟨3, by omega⟩
    have h01 : x₀ ≠ x₁ := fun h => by have := congrArg Fin.val h; simp [x₀, x₁] at this
    have h02 : x₀ ≠ x₂ := fun h => by have := congrArg Fin.val h; simp [x₀, x₂] at this
    have h03 : x₀ ≠ x₃ := fun h => by have := congrArg Fin.val h; simp [x₀, x₃] at this
    have h12 : x₁ ≠ x₂ := fun h => by have := congrArg Fin.val h; simp [x₁, x₂] at this
    have h13 : x₁ ≠ x₃ := fun h => by have := congrArg Fin.val h; simp [x₁, x₃] at this
    have h23 : x₂ ≠ x₃ := fun h => by have := congrArg Fin.val h; simp [x₂, x₃] at this
    obtain ⟨h_m, hh_alt, hh_x0, hh_ne, hh_gen⟩ :=
      exists_alt_gen_of_c3 hm_ge x₀ x₁ x₂ x₃ h01 h02 h03 h12 h13 h23
    let σ₀ := c3 x₁ x₂ x₃
    have hc3_fix : ∀ i : Fin 3, partAct σ₀ (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i := by
      have hy1_1 : y₁ ≠ x₁ := fun h => by have := congrArg Fin.val h; simp [y₁, x₁] at this; omega
      have hy1_2 : y₁ ≠ x₂ := fun h => by have := congrArg Fin.val h; simp [y₁, x₂] at this; omega
      have hy1_3 : y₁ ≠ x₃ := fun h => by have := congrArg Fin.val h; simp [y₁, x₃] at this; omega
      have hy2_1 : y₂ ≠ x₁ := fun h => by have := congrArg Fin.val h; simp [y₂, x₁] at this; omega
      have hy2_2 : y₂ ≠ x₂ := fun h => by have := congrArg Fin.val h; simp [y₂, x₂] at this; omega
      have hy2_3 : y₂ ≠ x₃ := fun h => by have := congrArg Fin.val h; simp [y₂, x₃] at this; omega
      refine hfix_elem σ₀ ?_ ?_ ?_ ?_
      · dsimp only [σ₀]; rw [c3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_of_ne_of_ne h01 h03]
      · dsimp only [σ₀]; rw [c3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy1_1 hy1_2, Equiv.swap_apply_of_ne_of_ne hy1_1 hy1_3]
      · dsimp only [σ₀]; rw [c3, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hy2_1 hy2_2, Equiv.swap_apply_of_ne_of_ne hy2_1 hy2_3]
      · intro z
        by_cases hz1 : z = x₁
        · subst hz1
          simp [σ₀, c3, Equiv.swap_apply_def, x₁, x₂, x₃]
          rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
        · by_cases hz2 : z = x₂
          · subst hz2
            simp [σ₀, c3, Equiv.swap_apply_def, x₁, x₂, x₃]
            rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
          · by_cases hz3 : z = x₃
            · subst hz3
              simp [σ₀, c3, Equiv.swap_apply_def, x₁, x₂, x₃]
              rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
            · simp [σ₀, c3, Equiv.swap_apply_of_ne_of_ne, hz1, hz2, hz3]
    exact ⟨σ₀, h_m, c3_mem_alternating h12 h13, hh_alt, hh_x0, hh_ne, hc3_fix, hh_gen⟩
  · have ha3 : a_p = 3 := by omega
    have hb3 : 3 ≤ b_p := by rw [hm, ha3] at hm_ge; nlinarith
    have hm9 : 9 ≤ m := by rw [hm, ha3]; omega
    let x₁ : Fin m := ⟨1, by omega⟩
    let x₂ : Fin m := ⟨2, by omega⟩
    let z₀ : Fin m := ⟨6, by omega⟩
    let z₁ : Fin m := ⟨7, by omega⟩
    have h01 : x₀ ≠ x₁ := fun h => by have := congrArg Fin.val h; simp [x₀, x₁] at this
    have h02 : x₀ ≠ x₂ := fun h => by have := congrArg Fin.val h; simp [x₀, x₂] at this
    have h03 : x₀ ≠ z₀ := fun h => by have := congrArg Fin.val h; simp [x₀, z₀] at this
    have h04 : x₀ ≠ z₁ := fun h => by have := congrArg Fin.val h; simp [x₀, z₁] at this
    have h12 : x₁ ≠ x₂ := fun h => by have := congrArg Fin.val h; simp [x₁, x₂] at this
    have h13 : x₁ ≠ z₀ := fun h => by have := congrArg Fin.val h; simp [x₁, z₀] at this
    have h14 : x₁ ≠ z₁ := fun h => by have := congrArg Fin.val h; simp [x₁, z₁] at this
    have h23 : x₂ ≠ z₀ := fun h => by have := congrArg Fin.val h; simp [x₂, z₀] at this
    have h24 : x₂ ≠ z₁ := fun h => by have := congrArg Fin.val h; simp [x₂, z₁] at this
    have h34 : z₀ ≠ z₁ := fun h => by have := congrArg Fin.val h; simp [z₀, z₁] at this
    obtain ⟨h_m, hh_alt, hh_x0, hh_ne, hh_gen⟩ :=
      exists_alt_gen_of_dswap hm9 x₀ x₁ x₂ z₀ z₁ h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    let σ₀ := Equiv.swap x₁ x₂ * Equiv.swap z₀ z₁
    have hdsw_fix : ∀ i : Fin 3, partAct σ₀ (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i := by
      refine hfix_elem σ₀ ?_ ?_ ?_ ?_
      · simp [σ₀, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, x₀, x₁, x₂, z₀, z₁]
      · simp [σ₀, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, y₁, ha3, x₁, x₂, z₀, z₁]
      · simp [σ₀, Perm.mul_apply, Equiv.swap_apply_def, Fin.ext_iff, y₂, ha3, x₁, x₂, z₀, z₁]
      · intro z
        by_cases hz1 : z = x₁
        · subst hz1; simp [σ₀, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h13 h14, x₁, x₂, ha3]
        · by_cases hz2 : z = x₂
          · subst hz2; simp [σ₀, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h23 h24, x₁, x₂, ha3]
          · by_cases hz3 : z = z₀
            · subst hz3; simp [σ₀, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h14.symm h24.symm, z₀, z₁, ha3]
            · by_cases hz4 : z = z₁
              · subst hz4; simp [σ₀, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h13.symm h23.symm, z₀, z₁, ha3]
              · simp [σ₀, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz1 hz2,
                  Equiv.swap_apply_of_ne_of_ne hz3 hz4]
    exact ⟨σ₀, h_m, Perm.mul_mem_alternatingGroup_of_isSwap ⟨_, _, h12, rfl⟩ ⟨_, _, h34, rfl⟩,
      hh_alt, hh_x0, hh_ne, hdsw_fix, hh_gen⟩

private theorem f1_resolvent_len_one {O : GOracle} (hO : Level0Spec O)
    {hPi : ℤ[X]} {k : ℕ} {v : Fin k → ℂ}
    (hvPi : Function.Injective v)
    (hHPi : hPi.map (Int.castRingHom ℂ) = ∏ i, (X - C (v i)))
    (hHmPi : hPi.Monic) (hHdegPi : hPi.natDegree = k) (hdeg3 : 3 ≤ hPi.natDegree)
    (hgal_giant : IsGiant (GalLab hPi (labelOfProd hvPi hHPi))) :
    (ansFactorQ O hPi).length = 1 := by
  have hgal_trans : ∀ i₁ i₂ : Fin hPi.natDegree,
      ∃ π ∈ GalLab hPi (labelOfProd hvPi hHPi), π i₁ = i₂ := by
    intro i₁ i₂
    by_cases heq : i₁ = i₂
    · subst heq; exact ⟨1, (GalLab hPi (labelOfProd hvPi hHPi)).one_mem, rfl⟩
    · have h3 : ∃ z : Fin hPi.natDegree, z ≠ i₁ ∧ z ≠ i₂ := by
        have hcard3 : 2 < (Finset.univ : Finset (Fin hPi.natDegree)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        have hlt : ({i₁, i₂} : Finset (Fin hPi.natDegree)).card <
            (Finset.univ : Finset (Fin hPi.natDegree)).card :=
          lt_of_le_of_lt Finset.card_le_two hcard3
        obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
        exact ⟨z, hz.1, hz.2⟩
      obtain ⟨z, hz1, hz2⟩ := h3
      refine ⟨c3 i₁ i₂ z, hgal_giant (c3_mem_alternating heq hz1.symm), ?_⟩
      rw [c3, Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (Ne.symm heq) hz2.symm]
  obtain ⟨hF1, hF2⟩ := hO.lll hPi hHmPi
  have hall_eq : ∀ q ∈ ansFactorQ O hPi, q = hPi := by
    intro q hq
    have hqm : q.Monic := (hF1 q hq).1
    have hqirr : Irreducible q := (hF1 q hq).2
    have hqdvd : q ∣ hPi := hF2 ▸ List.dvd_prod hq
    have hq_pos : 0 < ((fQ q).map (algebraMap ℚ ℂ)).natDegree := by
      rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _),
        hqm.natDegree_map (Int.castRingHom ℚ)]
      by_contra h0
      have h0' : q.natDegree = 0 := by omega
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqm h0'
      exact hqirr.ne_one hq1
    have hq_deg : ((fQ q).map (algebraMap ℚ ℂ)).degree ≠ 0 :=
      (Polynomial.natDegree_pos_iff_degree_pos.1 hq_pos).ne'
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root ((fQ q).map (algebraMap ℚ ℂ)) hq_deg
    have hz₀_H : Polynomial.IsRoot ((fQ hPi).map (algebraMap ℚ ℂ)) z₀ := by
      obtain ⟨k', hk⟩ := hqdvd
      have hkq : fQ hPi = fQ q * fQ k' := by simp [fQ, hk]
      rw [hkq, Polynomial.map_mul, Polynomial.IsRoot.def, Polynomial.eval_mul,
        (Polynomial.IsRoot.def.1 hz₀), zero_mul]
    rw [map_fQ_of_prod hHPi, Polynomial.IsRoot.def, Polynomial.eval_prod] at hz₀_H
    obtain ⟨i₀, -, hi₀⟩ := Finset.prod_eq_zero_iff.1 hz₀_H
    let j₀ : Fin hPi.natDegree := (finCongr hHdegPi).symm i₀
    have hz₀_eq : z₀ = (labelOfProd hvPi hHPi j₀ : ℂ) := by
      rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hi₀
      rw [labelOfProd_apply, Equiv.apply_symm_apply]; exact hi₀
    have hall_roots : ∀ j : Fin hPi.natDegree,
        (labelOfProd hvPi hHPi j : ℂ) ∈ ((fQ q).map (algebraMap ℚ ℂ)).roots := by
      intro j
      obtain ⟨π, hπ, rfl⟩ := hgal_trans j₀ j
      obtain ⟨α, hα⟩ := (mem_galPermGroup_iff_adjoin (fQ hPi) ℂ (labelOfProd hvPi hHPi) π).1 hπ
      have hz_mem := Core.mem_rootField (fQ hPi) ℂ (labelOfProd hvPi hHPi j₀).2
      have haev0 : Polynomial.aeval ((⟨(labelOfProd hvPi hHPi j₀ : ℂ), hz_mem⟩ : rootField (fQ hPi) ℂ))
          (fQ q) = 0 := by
        apply Subtype.ext
        change ((rootField (fQ hPi) ℂ).val
          (Polynomial.aeval ⟨(labelOfProd hvPi hHPi j₀ : ℂ), hz_mem⟩ (fQ q))) = 0
        rw [← Polynomial.aeval_algHom_apply (rootField (fQ hPi) ℂ).val]
        change Polynomial.aeval (labelOfProd hvPi hHPi j₀ : ℂ) (fQ q) = 0
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        simpa [← hz₀_eq] using hz₀
      have haev_j : Polynomial.aeval (α ⟨(labelOfProd hvPi hHPi j₀ : ℂ), hz_mem⟩) (fQ q) = 0 := by
        rw [Polynomial.aeval_algHom_apply, haev0, map_zero]
      have haev_j' : Polynomial.aeval ((α ⟨(labelOfProd hvPi hHPi j₀ : ℂ), hz_mem⟩ : rootField (fQ hPi) ℂ) : ℂ)
          (fQ q) = 0 := by
        change Polynomial.aeval ((rootField (fQ hPi) ℂ).val
          (α ⟨(labelOfProd hvPi hHPi j₀ : ℂ), hz_mem⟩)) (fQ q) = 0
        rw [Polynomial.aeval_algHom_apply]
        exact congrArg Subtype.val haev_j
      have hj_val : (α ⟨(labelOfProd hvPi hHPi j₀ : ℂ), hz_mem⟩ : ℂ) =
          (labelOfProd hvPi hHPi (π j₀) : ℂ) := hα j₀
      rw [Polynomial.mem_roots ((hqm.map _).map _ |>.ne_zero), Polynomial.IsRoot.def,
        ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def, ← hj_val]
      exact haev_j'
    have hdeg_le : hPi.natDegree ≤ q.natDegree := by
      let img : Finset ℂ := Finset.univ.image fun j : Fin hPi.natDegree => (labelOfProd hvPi hHPi j : ℂ)
      have hinjL : Function.Injective (fun j : Fin hPi.natDegree => (labelOfProd hvPi hHPi j : ℂ)) :=
        fun j₁ j₂ h => (labelOfProd hvPi hHPi).injective (Subtype.ext h)
      have hsub : img ⊆ ((fQ q).map (algebraMap ℚ ℂ)).roots.toFinset := by
        intro z hz
        obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
        exact Multiset.mem_toFinset.2 (hall_roots j)
      calc hPi.natDegree = img.card := by rw [Finset.card_image_of_injective _ hinjL, Finset.card_fin]
        _ ≤ ((fQ q).map (algebraMap ℚ ℂ)).roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ ((fQ q).map (algebraMap ℚ ℂ)).roots.card := Multiset.toFinset_card_le _
        _ ≤ ((fQ q).map (algebraMap ℚ ℂ)).natDegree := Polynomial.card_roots' _
        _ = q.natDegree := by
            rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective _),
              hqm.natDegree_map (Int.castRingHom ℚ)]
    have hdeg_ge : q.natDegree ≤ hPi.natDegree :=
      Polynomial.natDegree_le_of_dvd hqdvd hHmPi.ne_zero
    have hdeg_eq : q.natDegree = hPi.natDegree := le_antisymm hdeg_ge hdeg_le
    obtain ⟨k', hk⟩ := hqdvd
    have hk_m : k'.Monic := by
      have hlc : hPi.leadingCoeff = q.leadingCoeff * k'.leadingCoeff := by
        rw [hk, Polynomial.leadingCoeff_mul]
      rw [hHmPi, hqm, one_mul] at hlc
      exact hlc.symm
    have hk_deg : k'.natDegree = 0 := by
      have hadd := Polynomial.natDegree_mul'
        (mul_ne_zero (show q.leadingCoeff ≠ 0 from by rw [hqm]; exact one_ne_zero)
          (show k'.leadingCoeff ≠ 0 from by rw [hk_m]; exact one_ne_zero))
      rw [← hk, hdeg_eq] at hadd
      omega
    have hk1 : k' = 1 := Polynomial.eq_one_of_monic_natDegree_zero hk_m hk_deg
    rw [hk, hk1, mul_one]
  have hsum_deg : ((ansFactorQ O hPi).map Polynomial.natDegree).sum = hPi.natDegree := by
    have hprod_m : ∀ L : List ℤ[X], (∀ p ∈ L, p.Monic) → L.prod.Monic := by
      intro L hL_m
      induction L with
      | nil => exact Polynomial.monic_one
      | cons p tl ih =>
        exact (hL_m p (by simp)).mul (ih fun r hr => hL_m r (by simp [hr]))
    have hprod_deg : ∀ L : List ℤ[X], (∀ p ∈ L, p.Monic) →
        L.prod.natDegree = (L.map Polynomial.natDegree).sum := by
      intro L hL_m
      induction L with
      | nil => simp
      | cons p tl ih =>
        have hp : p.Monic := hL_m p (by simp)
        have htl : ∀ r ∈ tl, r.Monic := fun r hr => hL_m r (by simp [hr])
        have htl_m : tl.prod.Monic := hprod_m tl htl
        simp only [List.prod_cons, List.map_cons, List.sum_cons]
        rw [Polynomial.natDegree_mul'
            (mul_ne_zero (show p.leadingCoeff ≠ 0 from by rw [hp]; exact one_ne_zero)
              (show tl.prod.leadingCoeff ≠ 0 from by rw [htl_m]; exact one_ne_zero)),
          ih htl]
    rw [← hprod_deg _ (fun q hq => (hF1 q hq).1), hF2]
  have hsum_const : ((ansFactorQ O hPi).map Polynomial.natDegree).sum =
      (ansFactorQ O hPi).length * hPi.natDegree := by
    have hmap : (ansFactorQ O hPi).map Polynomial.natDegree =
        List.replicate (ansFactorQ O hPi).length hPi.natDegree := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate]
        rw [hall_eq _ (List.getElem_mem _)]
    rw [hmap, List.sum_replicate, smul_eq_mul]
  rw [hsum_const] at hsum_deg
  have hpos_deg : 0 < hPi.natDegree := by omega
  exact Nat.eq_of_mul_eq_mul_right hpos_deg (hsum_deg.trans (one_mul _).symm)

private theorem nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ n : ℕ, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup
  | 0, [], _ => List.nodup_nil
  | 0, _ :: _, h => by simp at h
  | _ + 1, [], _ => List.nodup_nil
  | n + 1, a :: as, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, nodup_eraseDups n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
    rw [List.mem_eraseDups, List.mem_filter] at ha
    simp at ha

private theorem verifyF1Orbit_complete_aux
    {f : ℤ[X]} {ℓ : Labelling f}
    {a_p b_p m : ℕ} (ha_ge : 3 ≤ a_p) (hb_ge : 2 ≤ b_p) (hm : m = a_p * b_p)
    {e : Fin f.natDegree ≃ Equipartition a_p b_p m}
    {parts : List (List (Fin 3 ↪ Fin f.natDegree))}
    (τ_blk : Fin m ≃ Fin parts.length)
    (hm8 : 8 ≤ parts.length) (hmn : parts.length ≤ f.natDegree) (hparts_len : parts.length = m)
    {isSym : Bool} {φ_blk : GalLab f ℓ →* Perm (Fin parts.length)}
    (hrange_giant : IsGiant φ_blk.range) (htop_iff : isSym = true ↔ φ_blk.range = ⊤)
    {O₁ : List (Fin (f.natDegree * parts.length * parts.length))}
    (hO₁_closed : ∀ x ∈ O₁, ∀ π : GalLab f ℓ,
      tripleIdx (π.1 (idxToTriple f.natDegree parts.length x).1)
        (φ_blk π (idxToTriple f.natDegree parts.length x).2.1)
        (φ_blk π (idxToTriple f.natDegree parts.length x).2.2) ∈ O₁)
    (hrel_iff : ∀ (r : Fin f.natDegree) (j₁ j₂ : Fin parts.length),
      ((j₁ == j₂) || decide (tripleIdx r j₁ j₂ ∈ O₁)) = true ↔
        sameBlk (e r) (τ_blk.symm j₁) (τ_blk.symm j₂)) :
    ∃ gens, verifyF1Orbit f.natDegree parts.length isSym O₁ = some gens := by
  classical
  have hn1 : 1 ≤ f.natDegree := by omega
  unfold verifyF1Orbit
  rw [dif_pos ⟨hm8, hmn⟩]
  dsimp only
  let rel : Fin f.natDegree → Fin parts.length → Fin parts.length → Bool := fun r j₁ j₂ =>
    (j₁ == j₂) || decide (tripleIdx r j₁ j₂ ∈ O₁)
  have hrel_eq : ∀ r : Fin f.natDegree,
      (∀ j, rel r j j = true) ∧
      (∀ j₁ j₂, rel r j₁ j₂ = true → rel r j₂ j₁ = true) ∧
      (∀ j₁ j₂ j₃, rel r j₁ j₂ = true → rel r j₂ j₃ = true → rel r j₁ j₃ = true) := by
    intro r
    refine ⟨fun j => (hrel_iff r j j).2 ?_, fun j₁ j₂ h => (hrel_iff r j₂ j₁).2 ?_,
      fun j₁ j₂ j₃ h12 h23 => (hrel_iff r j₁ j₃).2 ?_⟩
    · have hcov : τ_blk.symm j ∈ (e r).1.sup id := by
        rw [(e r).2.2.2.2]; exact Finset.mem_univ _
      obtain ⟨B, hB, hmem⟩ := Finset.mem_sup.1 hcov
      exact ⟨B, hB, hmem, hmem⟩
    · obtain ⟨B, hB, h1, h2⟩ := (hrel_iff r j₁ j₂).1 h
      exact ⟨B, hB, h2, h1⟩
    · obtain ⟨B₁, hB₁, h1, h2⟩ := (hrel_iff r j₁ j₂).1 h12
      obtain ⟨B₂, hB₂, h2', h3⟩ := (hrel_iff r j₂ j₃).1 h23
      have hBeq : B₁ = B₂ := by
        by_contra hne
        exact Finset.disjoint_left.1 ((e r).2.2.2.1 B₁ hB₁ B₂ hB₂ hne) h2 h2'
      exact ⟨B₁, hB₁, h1, hBeq ▸ h3⟩
  have hcls_props : ∀ r : Fin f.natDegree,
      (canonClasses (rel r)).length = b_p ∧
      ∀ C ∈ canonClasses (rel r), C.length = a_p := by
    intro r
    have hcnd : (canonClasses (rel r)).Nodup := by
      rw [canonClasses, List.nodup_mergeSort]
      exact nodup_eraseDups _ _ (le_refl _)
    have hC_bij : ∀ C ∈ canonClasses (rel r),
        ∃! B ∈ (e r).1, B = (C.map τ_blk.symm).toFinset := by
      intro C hC
      rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hC
      obtain ⟨j, -, rfl⟩ := hC
      have hj_mem : τ_blk.symm j ∈ (e r).1.sup id := by
        rw [(e r).2.2.2.2]; exact Finset.mem_univ _
      obtain ⟨B, hB, hjB⟩ := Finset.mem_sup.1 hj_mem
      refine ⟨B, ⟨hB, ?_⟩, fun B' ⟨hB', hBeq⟩ => by_contra fun hne => ?_⟩
      · ext u
        simp only [List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange, true_and]
        constructor
        · intro hu
          refine ⟨τ_blk u, (hrel_iff r j (τ_blk u)).2 ⟨B, hB, hjB, ?_⟩, Equiv.symm_apply_apply _ _⟩
          simpa using hu
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨B', hB', hjB', hkB'⟩ := (hrel_iff r j k).1 hk
          have hBB' : B = B' := by
            by_contra hne
            exact Finset.disjoint_left.1 ((e r).2.2.2.1 B hB B' hB' hne) hjB hjB'
          exact hBB' ▸ hkB'
      · have huB' : τ_blk.symm j ∈ B' := by
          rw [hBeq, List.mem_toFinset, List.mem_map]
          exact ⟨j, List.mem_filter.2 ⟨List.mem_finRange j, (hrel_eq r).1 j⟩, rfl⟩
        exact Finset.disjoint_left.1 ((e r).2.2.2.1 B hB B' hB' (Ne.symm hne)) hjB huB'
    have hC_nd : ∀ C ∈ canonClasses (rel r), C.Nodup := by
      intro C hC
      rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hC
      obtain ⟨j, -, rfl⟩ := hC
      exact (List.nodup_finRange _).filter _
    have hlenC : ∀ C ∈ canonClasses (rel r), C.length = a_p := by
      intro C hC
      obtain ⟨B, ⟨hB, hBeq⟩, -⟩ := hC_bij C hC
      have hcard : C.length = (C.map τ_blk.symm).toFinset.card := by
        rw [List.toFinset_card_of_nodup ((hC_nd C hC).map τ_blk.symm.injective), List.length_map]
      rw [hcard, ← hBeq, (e r).2.2.1 B hB]
    let toBlk : {C // C ∈ canonClasses (rel r)} → {B // B ∈ (e r).1} := fun C =>
      ⟨(C.1.map τ_blk.symm).toFinset, (hC_bij C.1 C.2).choose_spec.1.2 ▸
        (hC_bij C.1 C.2).choose_spec.1.1⟩
    have htoBlk_bij : Function.Bijective toBlk := by
      constructor
      · intro C₁ C₂ heq
        apply Subtype.ext
        have hfin : C₁.1.toFinset = C₂.1.toFinset := by
          have := congrArg (fun S : {B // B ∈ (e r).1} => S.1.map τ_blk.toEmbedding) heq
          dsimp [toBlk] at this
          ext k
          have := congrArg (k ∈ ·) this
          simpa [Finset.mem_map] using this
        have h12 : ∀ k : Fin parts.length, k ∈ C₁.1 ↔ k ∈ C₂.1 := fun k => by
          simpa using congrArg (k ∈ ·) hfin
        have hC1 : C₁.1 ∈ canonClasses (rel r) := C₁.2
        have hC2 : C₂.1 ∈ canonClasses (rel r) := C₂.2
        unfold canonClasses at hC1 hC2
        rw [List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hC1 hC2
        obtain ⟨j₁, -, hj1⟩ := hC1
        obtain ⟨j₂, -, hj2⟩ := hC2
        have hj12 : rel r j₁ j₂ = true := by
          have hm : j₂ ∈ C₂.1 := by rw [← hj2]; simp [(hrel_eq r).1 j₂]
          have hm1 := (h12 j₂).2 hm
          rw [← hj1] at hm1
          simpa using hm1
        rw [← hj1, ← hj2]
        congr 1
        funext k
        exact Bool.eq_iff_iff.2
          ⟨fun h => (hrel_eq r).2.2 j₂ j₁ k ((hrel_eq r).2.1 _ _ hj12) h,
           fun h => (hrel_eq r).2.2 j₁ j₂ k hj12 h⟩
      · intro B
        have hBne : B.1.Nonempty := Finset.card_pos.1 (by rw [(e r).2.2.1 B.1 B.2]; omega)
        obtain ⟨u, hu⟩ := hBne
        let C := (List.finRange parts.length).filter (rel r (τ_blk u))
        have hC_mem : C ∈ canonClasses (rel r) := by
          rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map]
          exact ⟨τ_blk u, List.mem_finRange _, rfl⟩
        refine ⟨⟨C, hC_mem⟩, Subtype.ext ?_⟩
        ext v
        simp only [toBlk, List.mem_toFinset, List.mem_map, List.mem_filter, List.mem_finRange,
          true_and, C]
        constructor
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨B', hB', huB', hkB'⟩ := (hrel_iff r (τ_blk u) k).1 hk
          simp only [Equiv.symm_apply_apply] at huB'
          have hBB' : B.1 = B' := by
            by_contra hne
            exact Finset.disjoint_left.1 ((e r).2.2.2.1 B.1 B.2 B' hB' hne) hu huB'
          exact hBB' ▸ hkB'
        · intro hv
          refine ⟨τ_blk v, (hrel_iff r (τ_blk u) (τ_blk v)).2 ⟨B.1, B.2, by simpa using hu, by simpa using hv⟩,
            Equiv.symm_apply_apply _ _⟩
    have hcard_cls : (canonClasses (rel r)).length = b_p := by
      rw [← List.toFinset_card_of_nodup hcnd, ← (e r).2.1]
      refine Finset.card_bij (fun C hC => (toBlk ⟨C, List.mem_toFinset.1 hC⟩).1) ?_ ?_ ?_
      · intro C hC
        exact (toBlk ⟨C, List.mem_toFinset.1 hC⟩).2
      · intro C₁ hC₁ C₂ hC₂ heq
        exact congrArg Subtype.val
          (htoBlk_bij.1 (Subtype.ext heq : toBlk ⟨C₁, List.mem_toFinset.1 hC₁⟩ =
            toBlk ⟨C₂, List.mem_toFinset.1 hC₂⟩))
      · intro B hB
        obtain ⟨⟨C, hC⟩, hBC⟩ := htoBlk_bij.2 ⟨B, hB⟩
        exact ⟨C, List.mem_toFinset.2 hC, congrArg Subtype.val hBC⟩
    exact ⟨hcard_cls, hlenC⟩
  have hcls0_ab : (canonClasses (rel ⟨0, hn1⟩)).length = b_p ∧
      ((canonClasses (rel ⟨0, hn1⟩)).headD []).length = a_p := by
    have ⟨hb, ha⟩ := hcls_props ⟨0, hn1⟩
    refine ⟨hb, ?_⟩
    rcases h0 : canonClasses (rel ⟨0, hn1⟩) with _ | ⟨hd, tl⟩
    · rw [h0] at hb; simp at hb; omega
    · exact ha hd (h0 ▸ List.mem_cons_self)
  have hcond1 : (decide (3 ≤ ((canonClasses (rel ⟨0, hn1⟩)).headD []).length) &&
      decide (2 ≤ (canonClasses (rel ⟨0, hn1⟩)).length) &&
      decide (((canonClasses (rel ⟨0, hn1⟩)).headD []).length *
        (canonClasses (rel ⟨0, hn1⟩)).length = parts.length)) = true := by
    rw [hcls0_ab.1, hcls0_ab.2, hparts_len]
    simp [ha_ge, hb_ge, hm]
  dsimp only [rel] at hcond1
  simp only [hcond1, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hinjR : Function.Injective (fun r : Fin f.natDegree => canonClasses (rel r)) := by
    intro r₁ r₂ heq
    dsimp only at heq
    apply e.injective
    apply Subtype.ext
    have hrel12 : ∀ j₁ j₂ : Fin parts.length, rel r₁ j₁ j₂ = rel r₂ j₁ j₂ := by
      intro j₁ j₂
      apply Bool.eq_iff_iff.2
      rw [← mem_canonClasses_iff (rel r₁) (hrel_eq r₁).1 (hrel_eq r₁).2.1 (hrel_eq r₁).2.2,
        ← mem_canonClasses_iff (rel r₂) (hrel_eq r₂).1 (hrel_eq r₂).2.1 (hrel_eq r₂).2.2, heq]
    have hsame : ∀ x y : Fin m, sameBlk (e r₁) x y ↔ sameBlk (e r₂) x y := fun x y => by
      have hx : τ_blk.symm (τ_blk x) = x := τ_blk.symm_apply_apply x
      have hy : τ_blk.symm (τ_blk y) = y := τ_blk.symm_apply_apply y
      calc sameBlk (e r₁) x y
          ↔ sameBlk (e r₁) (τ_blk.symm (τ_blk x)) (τ_blk.symm (τ_blk y)) := by rw [hx, hy]
        _ ↔ rel r₁ (τ_blk x) (τ_blk y) = true := (hrel_iff r₁ (τ_blk x) (τ_blk y)).symm
        _ ↔ rel r₂ (τ_blk x) (τ_blk y) = true := by rw [hrel12]
        _ ↔ sameBlk (e r₂) (τ_blk.symm (τ_blk x)) (τ_blk.symm (τ_blk y)) := hrel_iff r₂ (τ_blk x) (τ_blk y)
        _ ↔ sameBlk (e r₂) x y := by rw [hx, hy]
    have hsub : ∀ s₁ s₂ : Fin f.natDegree,
        (∀ x y : Fin m, sameBlk (e s₁) x y ↔ sameBlk (e s₂) x y) →
        (e s₁).1 ⊆ (e s₂).1 := by
      intro s₁ s₂ hs B hB
      have hBne : B.Nonempty := Finset.card_pos.1 (by rw [(e s₁).2.2.1 B hB]; omega)
      obtain ⟨x, hx⟩ := hBne
      have hx2 : x ∈ (e s₂).1.sup id := by rw [(e s₂).2.2.2.2]; exact Finset.mem_univ _
      obtain ⟨B', hB', hxB'⟩ := Finset.mem_sup.1 hx2
      have hBB' : B = B' := by
        ext y
        constructor
        · intro hy
          obtain ⟨B'', hB'', hx'', hy''⟩ := (hs x y).1 ⟨B, hB, hx, hy⟩
          have h_eq : B' = B'' := by
            by_contra hne
            exact Finset.disjoint_left.1 ((e s₂).2.2.2.1 B' hB' B'' hB'' hne) hxB' hx''
          exact h_eq ▸ hy''
        · intro hy
          obtain ⟨B'', hB'', hx'', hy''⟩ := (hs x y).2 ⟨B', hB', hxB', hy⟩
          have h_eq : B = B'' := by
            by_contra hne
            exact Finset.disjoint_left.1 ((e s₁).2.2.2.1 B hB B'' hB'' hne) hx hx''
          exact h_eq ▸ hy''
      exact hBB' ▸ hB'
    exact Finset.Subset.antisymm (hsub r₁ r₂ hsame) (hsub r₂ r₁ fun x y => (hsame x y).symm)
  have hcond2 : (!(List.finRange f.natDegree).all (fun r => isEquivPartitionAB (rel r)
      ((canonClasses (rel ⟨0, hn1⟩)).headD []).length (canonClasses (rel ⟨0, hn1⟩)).length) ||
      !((List.finRange f.natDegree).map fun r => canonClasses (rel r)).Nodup) = false := by
    rw [Bool.or_eq_false_iff, Bool.not_eq_false', Bool.not_eq_false']
    refine ⟨?_, ?_⟩
    · simp only [List.all_eq_true, List.mem_finRange, true_implies]
      intro r
      simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
        true_implies, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      refine ⟨⟨⟨⟨fun j => (hrel_eq r).1 j, fun j₁ j₂ => ?_⟩, fun j₁ j₂ j₃ => ?_⟩, ?_⟩, ?_⟩
      · by_cases h12 : rel r j₁ j₂ = true
        · exact Or.inr ((hrel_eq r).2.1 j₁ j₂ h12)
        · exact Or.inl (Bool.eq_false_iff.2 h12)
      · by_cases h13 : (rel r j₁ j₂ && rel r j₂ j₃) = true
        · rw [Bool.and_eq_true] at h13
          exact Or.inr ((hrel_eq r).2.2 j₁ j₂ j₃ h13.1 h13.2)
        · exact Or.inl (Bool.eq_false_iff.2 h13)
      · rw [(hcls_props r).1, hcls0_ab.1]
      · intro C hC; rw [(hcls_props r).2 C hC, hcls0_ab.2]
    · exact decide_eq_true ((List.nodup_finRange f.natDegree).map hinjR)
  rw [hcond2]
  have hgen_φ : genGroup (giantGens parts.length isSym) = φ_blk.range :=
    genGroup_giantGens (by omega) φ_blk.range hrange_giant isSym htop_iff
  have hpush_some : ∀ g ∈ giantGens parts.length isSym, ∃ π : GalLab f ℓ, φ_blk π = g ∧
      ∀ r : Fin f.natDegree, pushClassTarget? rel g r = some (π.1 r) := by
    intro g hg_gen
    have hg_rng : g ∈ φ_blk.range := by
      rw [← hgen_φ]; exact Subgroup.subset_closure hg_gen
    obtain ⟨π, hπ⟩ := hg_rng
    refine ⟨π, hπ, fun r => ?_⟩
    have hpred : ∀ r' : Fin f.natDegree,
        ((List.finRange parts.length).all fun j₁ => (List.finRange parts.length).all fun j₂ =>
          rel r' (g j₁) (g j₂) == rel r j₁ j₂) = true ↔ r' = π.1 r := by
      intro r'
      simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
      constructor
      · intro heqv
        apply hinjR
        apply canonClasses_eq_of_rel_eq
        intro u v
        have hrel_ev : rel (π.1 r) u v = rel r (g⁻¹ u) (g⁻¹ v) := by
          apply Bool.eq_iff_iff.2
          simp only [rel, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          have hg_eq' : g = φ_blk π := hπ.symm
          rw [hg_eq']
          constructor
          · rintro (rfl | hmem)
            · exact Or.inl rfl
            · right
              have hinv := hO₁_closed _ hmem π⁻¹
              rw [idxToTriple_tripleIdx] at hinv
              simpa [map_inv] using hinv
          · rintro (heq | hmem)
            · exact Or.inl ((φ_blk π)⁻¹.injective heq)
            · right
              have hfwd := hO₁_closed _ hmem π
              rw [idxToTriple_tripleIdx] at hfwd
              simpa using hfwd
        rw [hrel_ev, ← heqv (g⁻¹ u) (g⁻¹ v)]
        simp
      · rintro rfl j₁ j₂
        apply Bool.eq_iff_iff.2
        simp only [rel, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
        rw [← hπ]
        constructor
        · rintro (heq | hmem)
          · exact Or.inl ((φ_blk π).injective heq)
          · right
            have hinv := hO₁_closed _ hmem π⁻¹
            rw [idxToTriple_tripleIdx] at hinv
            simpa [map_inv] using hinv
        · rintro (rfl | hmem)
          · exact Or.inl rfl
          · right
            have hfwd := hO₁_closed _ hmem π
            rw [idxToTriple_tripleIdx] at hfwd
            exact hfwd
    rcases hf : pushClassTarget? rel g r with _ | r'
    · exfalso
      have hn := List.find?_eq_none.1 hf (π.1 r) (List.mem_finRange _)
      rw [(hpred (π.1 r)).2 rfl] at hn
      exact absurd rfl hn
    · unfold pushClassTarget? at hf
      have hs := (hpred r').1
        (@List.find?_some (Fin f.natDegree) (fun r' => (List.finRange parts.length).all fun j₁ =>
          (List.finRange parts.length).all fun j₂ => rel r' (g j₁) (g j₂) == rel r j₁ j₂)
          r' (List.finRange f.natDegree) hf)
      rw [hs]
  have hno_none : (((giantGens parts.length isSym).map fun g =>
      let imgs := (List.finRange f.natDegree).map (pushClassTarget? rel g)
      if imgs.any Option.isNone then none
      else
        let fn : Fin f.natDegree → Fin f.natDegree := fun r => (pushClassTarget? rel g r).getD r
        if ((List.finRange f.natDegree).map fn).Nodup then some (permOfFun fn) else none).any
      Option.isNone) = false := by
    rw [← Bool.not_eq_true]
    intro hbad
    rw [List.any_eq_true] at hbad
    obtain ⟨opt, hopt, hnone⟩ := hbad
    cases opt with
    | some _ => cases hnone
    | none =>
      obtain ⟨g, hg_gen, hopt_eq⟩ := List.mem_map.1 hopt
      obtain ⟨π, _, hpush⟩ := hpush_some g hg_gen
      have himgs : ((List.finRange f.natDegree).map (pushClassTarget? rel g)).any Option.isNone = false := by
        rw [← Bool.not_eq_true, List.any_eq_true]
        rintro ⟨o, ho, ho_none⟩
        obtain ⟨r, -, rfl⟩ := List.mem_map.1 ho
        rw [hpush r] at ho_none; cases ho_none
      have hnd_fn : ((List.finRange f.natDegree).map fun r => (pushClassTarget? rel g r).getD r).Nodup := by
        have hfeq : (fun r => (pushClassTarget? rel g r).getD r) = π.1 := funext fun r => by
          rw [hpush r]; rfl
        rw [hfeq]
        exact (List.nodup_finRange _).map π.1.injective
      dsimp only at hopt_eq
      rw [himgs] at hopt_eq
      simp only [Bool.false_eq_true, ↓reduceIte] at hopt_eq
      rw [if_pos hnd_fn] at hopt_eq
      cases hopt_eq
  rw [hno_none]
  exact ⟨_, rfl⟩

/-- **Completeness of `f1BranchP`** on `IsF1PartitionAS` (`Theorem P`, QRH-free). -/
theorem f1BranchP_complete {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hF1 : IsF1PartitionAS (GalLab f ℓ)) :
    ∃ gens, (f1BranchP f a).run O = some gens := by
  classical
  have hn1 : 1 ≤ f.natDegree := by
    have hirr := irreducible_map_rat hg.1.isPrimitive hg.2.1
    have hpos := hirr.natDegree_pos
    have hdeg : (fQ f).natDegree = f.natDegree := hg.1.natDegree_map (Int.castRingHom ℚ)
    rw [hdeg] at hpos; exact hpos
  have hb8 : 1 ≤ f.natDegree ^ 8 := Nat.one_le_pow _ _ hn1
  have hL := (Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ
  unfold f1BranchP
  simp only [Prog.run_bind]
  rcases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with _ | els
  · dsimp only
    rw [Prog.run_bind]
    obtain ⟨a_p, b_p, e, ha_ge, hb_ge, hm_ge, hAlt_le, hle_range⟩ := hF1
    let m := a_p * b_p
    have hm_le_n : m ≤ f.natDegree := by
      have hcard := card_le_equipartition ha_ge hb_ge (rfl : m = a_p * b_p)
      rw [← Fintype.card_congr e, Fintype.card_fin] at hcard
      exact hcard
    have hinjAct : Function.Injective (partActHom a_p b_p m) := partActHom_injective ha_ge hb_ge rfl
    let φ : GalLab f ℓ →* Perm (Fin m) :=
      { toFun := fun g =>
          Classical.choose (hle_range ⟨g.1, g.2, rfl⟩)
        map_one' := by
          apply hinjAct
          have h := Classical.choose_spec (hle_range ⟨1, (GalLab f ℓ).one_mem, rfl⟩)
          rw [map_one]
          exact h.trans (permCongrHom e).map_one
        map_mul' := fun g₁ g₂ => by
          apply hinjAct
          have h12 := Classical.choose_spec
            (hle_range ⟨g₁.1 * g₂.1, (GalLab f ℓ).mul_mem g₁.2 g₂.2, rfl⟩)
          have h1 := Classical.choose_spec (hle_range ⟨g₁.1, g₁.2, rfl⟩)
          have h2 := Classical.choose_spec (hle_range ⟨g₂.1, g₂.2, rfl⟩)
          rw [map_mul, h1, h2, h12]
          exact (permCongrHom e).map_mul g₁.1 g₂.1 }
    have hφ_act : ∀ (g : GalLab f ℓ) (P : Equipartition a_p b_p m),
        partAct (φ g) P = e (g.1 (e.symm P)) := fun g P => by
      have h := Classical.choose_spec (hle_range ⟨g.1, g.2, rfl⟩)
      have := congrArg (fun π : Perm (Equipartition a_p b_p m) => π P) h
      dsimp only [φ]
      simpa [partActHom] using this
    have hφ_inj : Function.Injective φ := by
      intro g₁ g₂ heq
      apply Subtype.ext
      apply e.permCongr.injective
      apply Equiv.ext
      intro P
      have h1 := hφ_act g₁ P
      have h2 := hφ_act g₂ P
      rw [heq] at h1
      have : e (g₁.1 (e.symm P)) = e (g₂.1 (e.symm P)) := h1.symm.trans h2
      simpa using this
    have hAlt_in_range : alternatingGroup (Fin m) ≤ φ.range := by
      intro σ hσ
      have hmem : partActHom a_p b_p m σ ∈ (GalLab f ℓ).map (permCongrHom e).toMonoidHom :=
        hAlt_le ⟨σ, hσ, rfl⟩
      obtain ⟨π, hπ, hπeq⟩ := hmem
      refine ⟨⟨π, hπ⟩, ?_⟩
      apply hinjAct
      have hspec := Classical.choose_spec (hle_range ⟨π, hπ, rfl⟩)
      exact hspec.trans hπeq
    -- Construct witness `ω₀ : Fin 3 ↪ Fin n`
    let P₀ := baseEquipartition a_p b_p m (by omega) (by omega) rfl
    let x₀ : Fin m := ⟨0, by omega⟩
    let y₁ : Fin m := ⟨a_p, by dsimp [m]; nlinarith⟩
    let y₂ : Fin m := ⟨a_p + 1, by dsimp [m]; nlinarith⟩
    have ha0 : 0 < a_p := by omega
    have hy1_div : y₁.1 / a_p = 1 := by simp [y₁, Nat.div_self ha0]
    have hy2_div : y₂.1 / a_p = 1 := by
      rw [show y₂.1 = 1 + 1 * a_p from by dsimp [y₂]; omega,
        Nat.add_mul_div_right _ _ ha0, Nat.div_eq_of_lt (by omega), zero_add]
    let P₁ := partAct (Equiv.swap x₀ y₁) P₀
    let P₂ := partAct (Equiv.swap x₀ y₂) P₀
    have hx0_ne_y1 : x₀ ≠ y₁ := fun h => by have := congrArg Fin.val h; simp [x₀, y₁] at this; omega
    have hx0_ne_y2 : x₀ ≠ y₂ := fun h => by have := congrArg Fin.val h; simp [x₀, y₂] at this
    have hy1_ne_y2 : y₁ ≠ y₂ := fun h => by have := congrArg Fin.val h; simp [y₁, y₂] at this
    have hP01 : P₀ ≠ P₁ := by
      intro h
      have hc := congrArg (fun Q => ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ x₀ z ∧ sameBlk Q x₀ z).card) h
      have hleft : ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ x₀ z ∧ sameBlk P₀ x₀ z).card = a_p := by
        have hB0 : (Finset.univ : Finset (Fin m)).filter (fun i => i.1 / a_p = 0) ∈ P₀.1 :=
          Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        have heq : ((Finset.univ : Finset (Fin m)).filter fun z =>
            sameBlk P₀ x₀ z ∧ sameBlk P₀ x₀ z) =
            (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a_p = 0 := by
          ext z
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, and_self]
          rw [sameBlk_baseEquipartition (by omega) (by omega) rfl]
          simp [x₀, eq_comm]
        rw [heq]; exact P₀.2.2.1 _ hB0
      have hright := (commonBlkCard_swap_base ha_ge hb_ge rfl y₁ hy1_div x₀).2 (Or.inl rfl)
      change ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ x₀ z ∧ sameBlk P₁ x₀ z).card = 1 at hright
      rw [← hc, hleft] at hright
      omega
    have hP02 : P₀ ≠ P₂ := by
      intro h
      have hc := congrArg (fun Q => ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ x₀ z ∧ sameBlk Q x₀ z).card) h
      have hleft : ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ x₀ z ∧ sameBlk P₀ x₀ z).card = a_p := by
        have hB0 : (Finset.univ : Finset (Fin m)).filter (fun i => i.1 / a_p = 0) ∈ P₀.1 :=
          Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
        have heq : ((Finset.univ : Finset (Fin m)).filter fun z =>
            sameBlk P₀ x₀ z ∧ sameBlk P₀ x₀ z) =
            (Finset.univ : Finset (Fin m)).filter fun i => i.1 / a_p = 0 := by
          ext z
          rw [Finset.mem_filter, Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, and_self]
          rw [sameBlk_baseEquipartition (by omega) (by omega) rfl]
          simp [x₀, eq_comm]
        rw [heq]; exact P₀.2.2.1 _ hB0
      have hright := (commonBlkCard_swap_base ha_ge hb_ge rfl y₂ hy2_div x₀).2 (Or.inl rfl)
      change ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ x₀ z ∧ sameBlk P₂ x₀ z).card = 1 at hright
      rw [← hc, hleft] at hright
      omega
    have hP12 : P₁ ≠ P₂ := by
      intro h
      have h2 : sameBlk P₂ x₀ y₁ := by
        have hsb := (sameBlk_partAct (Equiv.swap x₀ y₂) P₀ y₂ y₁).2
          ((sameBlk_baseEquipartition (by omega) (by omega) rfl y₂ y₁).2 (hy2_div.trans hy1_div.symm))
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hx0_ne_y1.symm hy1_ne_y2] at hsb
        exact hsb
      rw [← h] at h2
      have hnot1 : ¬ sameBlk P₁ x₀ y₁ := by
        intro hsb
        have htmp := (sameBlk_partAct (Equiv.swap x₀ y₁) P₀ y₁ x₀).1
        rw [Equiv.swap_apply_right, Equiv.swap_apply_left] at htmp
        have h0 := (sameBlk_baseEquipartition (by omega) (by omega) rfl y₁ x₀).1 (htmp hsb)
        rw [hy1_div] at h0; simp [x₀] at h0
      exact hnot1 h2
    let ω₀ : Fin 3 ↪ Fin f.natDegree :=
      ⟨fun i => e.symm (![P₀, P₁, P₂] i), by
        intro i j hij
        apply e.symm.injective at hij
        fin_cases i <;> fin_cases j <;> simp_all [hP01.symm, hP02.symm, hP12.symm]⟩
    -- Any stabilizer element of `ω₀` fixes `x₀`
    have hstab_fix_x0 : ∀ g : GalLab f ℓ, ω₀.trans g.1.toEmbedding = ω₀ → φ g x₀ = x₀ := by
      intro g hg_eq
      have hfix0 : partAct (φ g) P₀ = P₀ := by
        have h0 := congrArg (fun w : Fin 3 ↪ Fin f.natDegree => e (w 0)) hg_eq
        change e (g.1 (e.symm P₀)) = e (e.symm P₀) at h0
        rw [Equiv.apply_symm_apply] at h0
        exact (hφ_act g P₀).trans h0
      have hfix1 : partAct (φ g) P₁ = P₁ := by
        have h1 := congrArg (fun w : Fin 3 ↪ Fin f.natDegree => e (w 1)) hg_eq
        change e (g.1 (e.symm P₁)) = e (e.symm P₁) at h1
        rw [Equiv.apply_symm_apply] at h1
        exact (hφ_act g P₁).trans h1
      have hfix2 : partAct (φ g) P₂ = P₂ := by
        have h2 := congrArg (fun w : Fin 3 ↪ Fin f.natDegree => e (w 2)) hg_eq
        change e (g.1 (e.symm P₂)) = e (e.symm P₂) at h2
        rw [Equiv.apply_symm_apply] at h2
        exact (hφ_act g P₂).trans h2
      have hc1 : ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ (φ g x₀) z ∧ sameBlk P₁ (φ g x₀) z).card = 1 := by
        rw [commonBlkCard_partAct (φ g) P₀ P₁ hfix0 hfix1 x₀]
        exact (commonBlkCard_swap_base ha_ge hb_ge rfl y₁ hy1_div x₀).2 (Or.inl rfl)
      have hc2 : ((Finset.univ : Finset (Fin m)).filter fun z =>
          sameBlk P₀ (φ g x₀) z ∧ sameBlk P₂ (φ g x₀) z).card = 1 := by
        rw [commonBlkCard_partAct (φ g) P₀ P₂ hfix0 hfix2 x₀]
        exact (commonBlkCard_swap_base ha_ge hb_ge rfl y₂ hy2_div x₀).2 (Or.inl rfl)
      have hm1 := (commonBlkCard_swap_base ha_ge hb_ge rfl y₁ hy1_div (φ g x₀)).1 hc1
      have hm2 := (commonBlkCard_swap_base ha_ge hb_ge rfl y₂ hy2_div (φ g x₀)).1 hc2
      rcases hm1 with h | h
      · exact h
      · rcases hm2 with h' | h'
        · exact h'
        · exact absurd (h.symm.trans h') hy1_ne_y2
    -- Build `σ₀_stab ∈ alternatingGroup (Fin m)` fixing `ω₀`, and `h_m ∈ alternatingGroup (Fin m)`
    have hgen_alt : ∃ (σ₀ : Perm (Fin m)) (h_m : Perm (Fin m)),
        σ₀ ∈ alternatingGroup (Fin m) ∧ h_m ∈ alternatingGroup (Fin m) ∧
        h_m x₀ = x₀ ∧ h_m ≠ 1 ∧
        (∀ i : Fin 3, partAct σ₀ (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i) ∧
        (∀ g ∈ alternatingGroup (Fin m), g x₀ = x₀ →
          g ∈ Subgroup.closure ({σ₀, h_m} : Set (Perm (Fin m)))) :=
      f1_block_stabilizer_gen ha_ge hb_ge rfl hm_ge
    obtain ⟨σ₀_m, h_m, hσ0_alt, hh_alt, hh_x0, hh_ne, hσ0_fix, hh_gen⟩ := hgen_alt
    obtain ⟨g_h, hg_h⟩ := hAlt_in_range hh_alt
    obtain ⟨g_σ0, hg_σ0⟩ := hAlt_in_range hσ0_alt
    have hg_σ0_fix : ω₀.trans g_σ0.1.toEmbedding = ω₀ := by
      refine Function.Embedding.ext fun i => ?_
      apply e.injective
      change e (g_σ0.1 (e.symm (![P₀, P₁, P₂] i))) = e (e.symm (![P₀, P₁, P₂] i))
      have hact := hφ_act g_σ0 (![P₀, P₁, P₂] i)
      rw [Equiv.apply_symm_apply]
      rw [← hact, hg_σ0, hσ0_fix i]
    -- Also an odd stabilizer element if `φ.range = ⊤`
    have hodd_stab : ∀ g : GalLab f ℓ, φ g x₀ = x₀ →
        ∃ g' : GalLab f ℓ, ω₀.trans g'.1.toEmbedding = ω₀ ∧
          φ (g'⁻¹ * g) ∈ alternatingGroup (Fin m) := by
      intro g hgx0
      by_cases hgalt : φ g ∈ alternatingGroup (Fin m)
      · exact ⟨1, by ext; rfl, by simpa using hgalt⟩
      · -- `Equiv.swap ⟨1, _⟩ ⟨2, _⟩` fixes `ω₀`
        let u₁ : Fin m := ⟨1, by omega⟩
        let u₂ : Fin m := ⟨2, by omega⟩
        have hu12 : u₁ ≠ u₂ := fun h => by have := congrArg Fin.val h; simp [u₁, u₂] at this
        let sw_m := Equiv.swap u₁ u₂
        have hsw_not_alt : sw_m ∉ alternatingGroup (Fin m) := by
          rw [Perm.mem_alternatingGroup, Perm.sign_swap hu12]; decide
        have htop_eq : φ.range = ⊤ := by
          apply eq_top_iff.2
          intro τ _
          by_cases hτ : τ ∈ alternatingGroup (Fin m)
          · exact hAlt_in_range hτ
          · have hmul : (φ g)⁻¹ * τ ∈ alternatingGroup (Fin m) := by
              rw [Perm.mem_alternatingGroup] at hgalt hτ ⊢
              have hsg : Perm.sign (φ g) = -1 := by
                rcases Int.units_eq_one_or (Perm.sign (φ g)) with h | h
                · exact absurd h hgalt
                · exact h
              have hsτ : Perm.sign τ = -1 := by
                rcases Int.units_eq_one_or (Perm.sign τ) with h | h
                · exact absurd h hτ
                · exact h
              rw [map_mul, map_inv, hsg, hsτ]; rfl
            obtain ⟨g₀, hg₀⟩ := hAlt_in_range hmul
            refine ⟨g * g₀, ?_⟩
            rw [map_mul, hg₀]; simp
        obtain ⟨g_sw, hg_sw⟩ := (by rw [htop_eq]; trivial : sw_m ∈ φ.range)
        have hg_sw_fix : ω₀.trans g_sw.1.toEmbedding = ω₀ := by
          refine Function.Embedding.ext fun i => ?_
          apply e.injective
          change e (g_sw.1 (e.symm (![P₀, P₁, P₂] i))) = e (e.symm (![P₀, P₁, P₂] i))
          have hact := hφ_act g_sw (![P₀, P₁, P₂] i)
          rw [Equiv.apply_symm_apply]
          rw [← hact, hg_sw]
          have hsw_P0 : partAct sw_m P₀ = P₀ := by
            ext B
            rw [partAct_swap_mem_iff]
            have hm : ∀ B₀ ∈ P₀.1, B₀.map sw_m.toEmbedding = B₀ := by
              intro B₀ hB₀
              simp only [P₀, baseEquipartition, Finset.mem_image, Finset.mem_univ, true_and] at hB₀
              obtain ⟨j, rfl⟩ := hB₀
              ext z
              simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
                true_and]
              have hd1 : u₁.1 / a_p = 0 := Nat.div_eq_of_lt (by dsimp [u₁]; omega)
              have hd2 : u₂.1 / a_p = 0 := Nat.div_eq_of_lt (by dsimp [u₂]; omega)
              constructor
              · rintro ⟨w, hw, rfl⟩
                by_cases h1 : w = u₁
                · rw [h1, Equiv.swap_apply_left, hd2, ← hd1, ← h1]; exact hw
                · by_cases h2 : w = u₂
                  · rw [h2, Equiv.swap_apply_right, hd1, ← hd2, ← h2]; exact hw
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hw
              · intro hz
                refine ⟨sw_m z, ?_, Equiv.swap_apply_self _ _ _⟩
                by_cases h1 : z = u₁
                · rw [h1, Equiv.swap_apply_left, hd2, ← hd1, ← h1]; exact hz
                · by_cases h2 : z = u₂
                  · rw [h2, Equiv.swap_apply_right, hd1, ← hd2, ← h2]; exact hz
                  · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hz
            constructor
            · rintro ⟨B₀, hB₀, rfl⟩; rwa [hm B₀ hB₀]
            · intro hB; exact ⟨B, hB, (hm B hB).symm⟩
          have hcomm_sw : ∀ y : Fin m, y = y₁ ∨ y = y₂ →
              sw_m * Equiv.swap x₀ y = Equiv.swap x₀ y * sw_m := by
            intro y hy
            have hy1' : y ≠ u₁ := by rcases hy with rfl | rfl <;> simp [u₁, y₁, y₂, Fin.ext_iff] <;> omega
            have hy2' : y ≠ u₂ := by rcases hy with rfl | rfl <;> simp [u₂, y₁, y₂, Fin.ext_iff] <;> omega
            have hx01 : x₀ ≠ u₁ := by simp [x₀, u₁, Fin.ext_iff]
            have hx02 : x₀ ≠ u₂ := by simp [x₀, u₂, Fin.ext_iff]
            apply Equiv.ext; intro z
            by_cases hz0 : z = x₀
            · rw [hz0, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hx01 hx02, Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hy1' hy2']
            · by_cases hzy : z = y
              · rw [hzy, Perm.mul_apply, Perm.mul_apply, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hy1' hy2', Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne hx01 hx02]
              · by_cases hzu1 : z = u₁
                · rw [hzu1, Perm.mul_apply, Perm.mul_apply]
                  dsimp only [sw_m]
                  rw [Equiv.swap_apply_of_ne_of_ne hx01.symm hy1'.symm, Equiv.swap_apply_left,
                    Equiv.swap_apply_of_ne_of_ne hx02.symm hy2'.symm]
                · by_cases hzu2 : z = u₂
                  · rw [hzu2, Perm.mul_apply, Perm.mul_apply]
                    dsimp only [sw_m]
                    rw [Equiv.swap_apply_of_ne_of_ne hx02.symm hy2'.symm, Equiv.swap_apply_right,
                      Equiv.swap_apply_of_ne_of_ne hx01.symm hy1'.symm]
                  · simp [sw_m, Equiv.swap_apply_of_ne_of_ne hz0 hzy,
                      Equiv.swap_apply_of_ne_of_ne hzu1 hzu2]
          fin_cases i
          · exact hsw_P0
          · have hm1 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul sw_m (Equiv.swap x₀ y₁))
            have hm2 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul (Equiv.swap x₀ y₁) sw_m)
            change partAct (sw_m * Equiv.swap x₀ y₁) P₀ = partAct sw_m (partAct (Equiv.swap x₀ y₁) P₀) at hm1
            change partAct (Equiv.swap x₀ y₁ * sw_m) P₀ = partAct (Equiv.swap x₀ y₁) (partAct sw_m P₀) at hm2
            dsimp only [Matrix.cons_val_one, Matrix.cons_val_zero]
            change partAct sw_m (partAct (Equiv.swap x₀ y₁) P₀) = partAct (Equiv.swap x₀ y₁) P₀
            rw [← hm1, hcomm_sw y₁ (Or.inl rfl), hm2, hsw_P0]
          · have hm1 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul sw_m (Equiv.swap x₀ y₂))
            have hm2 := congrArg (· P₀) ((partActHom a_p b_p m).map_mul (Equiv.swap x₀ y₂) sw_m)
            change partAct (sw_m * Equiv.swap x₀ y₂) P₀ = partAct sw_m (partAct (Equiv.swap x₀ y₂) P₀) at hm1
            change partAct (Equiv.swap x₀ y₂ * sw_m) P₀ = partAct (Equiv.swap x₀ y₂) (partAct sw_m P₀) at hm2
            dsimp only [Matrix.cons_val]
            change partAct sw_m (partAct (Equiv.swap x₀ y₂) P₀) = partAct (Equiv.swap x₀ y₂) P₀
            rw [← hm1, hcomm_sw y₂ (Or.inr rfl), hm2, hsw_P0]
        refine ⟨g_sw, hg_sw_fix, ?_⟩
        rw [Perm.mem_alternatingGroup] at hgalt ⊢
        rw [map_mul, map_inv, hg_sw, map_mul, map_inv]
        have hsg : Perm.sign (φ g) = -1 := by
          rcases Int.units_eq_one_or (Perm.sign (φ g)) with h | h
          · exact absurd h hgalt
          · exact h
        have hssw : Perm.sign sw_m = -1 := Perm.sign_swap hu12
        rw [hsg, hssw]; rfl
    -- Locate `O_orb` containing `ω₀`
    have horbs := Core.tupleOrb_spec hO hg 3
    obtain ⟨O_orb, hO_orb_mem, hω0_in⟩ := horbs.1 ω₀
    have hO_nd : O_orb.Nodup := tupleOrbP_nodup hO hg 3 O_orb hO_orb_mem
    have hO_iff : ∀ ω : Fin 3 ↪ Fin f.natDegree,
        ω ∈ O_orb ↔ ∃ g : GalLab f ℓ, ω₀.trans g.1.toEmbedding = ω := fun ω => by
      constructor
      · intro hω
        obtain ⟨π, hπ, hpeq⟩ := (horbs.2 ω₀ ω).1 ⟨O_orb, hO_orb_mem, hω0_in, hω⟩
        exact ⟨⟨π, hπ⟩, hpeq⟩
      · rintro ⟨g, rfl⟩
        exact mem_tupleOrbP_closed hO hg 3 O_orb hO_orb_mem ω₀ hω0_in g.1 g.2
    -- Every `x : Fin m` is attained on `O_orb`, so `O_orb.length ≥ m ≥ 8`
    have hO_surj_x : ∀ x : Fin m, ∃ ω ∈ O_orb, ∃ g : GalLab f ℓ,
        ω₀.trans g.1.toEmbedding = ω ∧ φ g x₀ = x := by
      intro x
      let z : Fin m := if x = ⟨1, by omega⟩ then ⟨2, by omega⟩ else ⟨1, by omega⟩
      let τ_m : Perm (Fin m) := if hx : x = x₀ then 1 else c3 x₀ x z
      have hzx0 : z ≠ x₀ := by
        dsimp [z]; split_ifs <;> simp [x₀, Fin.ext_iff]
      have hτ_alt : τ_m ∈ alternatingGroup (Fin m) := by
        dsimp only [τ_m]; split_ifs with hx
        · exact (alternatingGroup (Fin m)).one_mem
        · exact c3_mem_alternating (Ne.symm hx) hzx0.symm
      have hτ_x0 : τ_m x₀ = x := by
        dsimp only [τ_m]; split_ifs with hx
        · exact hx.symm
        · have hzx : z ≠ x := by
            dsimp [z]; split_ifs with h1 <;> intro he
            · rw [h1] at he; have := congrArg Fin.val he; simp at this
            · exact h1 he.symm
          rw [c3, Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hx hzx.symm]
      obtain ⟨g, hg⟩ := hAlt_in_range hτ_alt
      exact ⟨ω₀.trans g.1.toEmbedding, (hO_iff _).2 ⟨g, rfl⟩, g, rfl, by rw [hg, hτ_x0]⟩
    have hO_len8 : 8 ≤ O_orb.length := by
      let f_m : Fin m → O_orb.toFinset := fun x =>
        ⟨Classical.choose (hO_surj_x x), List.mem_toFinset.2 (Classical.choose_spec (hO_surj_x x)).1⟩
      have hf_inj : Function.Injective f_m := by
        intro x₁ x₂ heq
        have h1 := Classical.choose_spec (hO_surj_x x₁)
        have h2 := Classical.choose_spec (hO_surj_x x₂)
        obtain ⟨g₁, hg₁, hx₁⟩ := h1.2
        obtain ⟨g₂, hg₂, hx₂⟩ := h2.2
        have hωeq : ω₀.trans g₁.1.toEmbedding = ω₀.trans g₂.1.toEmbedding := by
          rw [hg₁, hg₂]; exact congrArg Subtype.val heq
        have hstab : ω₀.trans (g₁⁻¹ * g₂).1.toEmbedding = ω₀ := by
          refine Function.Embedding.ext fun i => ?_
          have := congrArg (fun w : Fin 3 ↪ Fin f.natDegree => g₁.1⁻¹ (w i)) hωeq
          simpa [Perm.mul_apply] using this.symm
        have hfix := hstab_fix_x0 (g₁⁻¹ * g₂) hstab
        rw [map_mul, map_inv] at hfix
        have h1' := congrArg (φ g₁) hfix
        rw [← Perm.mul_apply, mul_inv_cancel_left, hx₁, hx₂] at h1'
        exact h1'.symm
      have hcard : m ≤ O_orb.length := by
        calc m = Fintype.card (Fin m) := (Fintype.card_fin m).symm
          _ ≤ Fintype.card O_orb.toFinset := Fintype.card_le_of_injective f_m hf_inj
          _ = O_orb.toFinset.card := Fintype.card_coe O_orb.toFinset
          _ = O_orb.length := List.toFinset_card_of_nodup hO_nd
      omega
    have hO_len_n3 : O_orb.length ≤ f.natDegree ^ 3 := by
      have hcard : Fintype.card (Fin 3 ↪ Fin f.natDegree) ≤ f.natDegree ^ 3 := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
        calc f.natDegree.descFactorial 3
            = (f.natDegree - 2) * ((f.natDegree - 1) * f.natDegree) := by
                simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
          _ ≤ f.natDegree * (f.natDegree * f.natDegree) :=
                Nat.mul_le_mul (Nat.sub_le _ _) (Nat.mul_le_mul (Nat.sub_le _ _) le_rfl)
          _ = f.natDegree ^ 3 := by ring
      calc O_orb.length = O_orb.toFinset.card := (List.toFinset_card_of_nodup hO_nd).symm
        _ = Fintype.card O_orb.toFinset := (Fintype.card_coe O_orb.toFinset).symm
        _ ≤ Fintype.card (Fin 3 ↪ Fin f.natDegree) :=
          Fintype.card_le_of_injective (fun x : O_orb.toFinset => x.1) Subtype.val_injective
        _ ≤ f.natDegree ^ 3 := hcard
    have hO_cand : O_orb ∈ ((Core.tupleOrbP f a 3).run O).filter fun O_orb =>
        O_orb.Nodup && decide (8 ≤ O_orb.length) && decide (O_orb.length ≤ f.natDegree ^ 3) := by
      rw [List.mem_filter]
      exact ⟨hO_orb_mem, by simp [hO_nd, hO_len8, hO_len_n3]⟩
    -- Build orbital graph `Γ` from `(ω₀, ω₀.trans g_h.1.toEmbedding)`
    let ω₁ := ω₀.trans g_h.1.toEmbedding
    have hω1_in : ω₁ ∈ O_orb := (hO_iff ω₁).2 ⟨g_h, rfl⟩
    obtain ⟨Γ, hΓ_mem, hN, -, -, hΓ_adj⟩ :=
      (tupleOrbitalGraphsP_invariant hO hg 3 (by decide) O_orb hO_nd).2 ω₀ hω0_in ω₁ hω1_in
    -- Characterize reachability in `Γ`: `u ~ v ↔ φ g_u x₀ = φ g_v x₀`
    let xOfIdx : Fin O_orb.length → Fin m := fun u =>
      φ (Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _))) x₀
    have hxOfIdx_eq : ∀ u : Fin O_orb.length, ∀ g : GalLab f ℓ,
        ω₀.trans g.1.toEmbedding = O_orb.get u → xOfIdx u = φ g x₀ := by
      intro u g hg
      have hch := Classical.choose_spec ((hO_iff (O_orb.get u)).1 (List.get_mem _ _))
      have hstab : ω₀.trans ((Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _)))⁻¹ * g).1.toEmbedding = ω₀ := by
        refine Function.Embedding.ext fun i => ?_
        have := congrArg (fun w : Fin 3 ↪ Fin f.natDegree =>
          (Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _))).1⁻¹ (w i)) (hch.trans hg.symm)
        rw [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this ⊢
        change ((Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _)))⁻¹.1 * g.1) (ω₀ i) = ω₀ i
        rw [Perm.mul_apply]
        have hinv : (Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _))).1⁻¹
            ((Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _))).1 (ω₀ i)) = ω₀ i := by
          rw [← Perm.mul_apply, inv_mul_cancel, Perm.coe_one, id_eq]
        rw [hinv] at this
        exact this.symm
      have hfix := hstab_fix_x0 _ hstab
      rw [map_mul, map_inv] at hfix
      have h1 := congrArg (φ (Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _)))) hfix
      rw [← Perm.mul_apply, mul_inv_cancel_left] at h1
      exact h1.symm
    have hreach_iff : ∀ u v : Fin O_orb.length,
        Γ.toGraph.Reachable (finCongr hN.symm u) (finCongr hN.symm v) ↔ xOfIdx u = xOfIdx v := by
      intro u v
      constructor
      · intro hreach
        obtain ⟨w⟩ := hreach
        have hadj_x : ∀ a b : Fin O_orb.length,
            Γ.toGraph.Adj (finCongr hN.symm a) (finCongr hN.symm b) → xOfIdx a = xOfIdx b := by
          intro a b hab
          obtain ⟨-, ⟨π, hπ, h1, h2⟩ | ⟨π, hπ, h1, h2⟩⟩ := (hΓ_adj a b).1 hab
          · have h1' : ω₀.trans (⟨π, hπ⟩ : GalLab f ℓ).1.toEmbedding = O_orb.get a := h1
            have h2' : ω₀.trans (⟨π, hπ⟩ * g_h).1.toEmbedding = O_orb.get b := by
              refine Function.Embedding.ext fun i => ?_
              exact congrArg (fun w : Fin 3 ↪ Fin f.natDegree => w i) h2
            rw [hxOfIdx_eq a ⟨π, hπ⟩ h1', hxOfIdx_eq b (⟨π, hπ⟩ * g_h) h2', map_mul, Perm.mul_apply,
              hg_h, hh_x0]
          · have h1' : ω₀.trans (⟨π, hπ⟩ : GalLab f ℓ).1.toEmbedding = O_orb.get b := h1
            have h2' : ω₀.trans (⟨π, hπ⟩ * g_h).1.toEmbedding = O_orb.get a := by
              refine Function.Embedding.ext fun i => ?_
              exact congrArg (fun w : Fin 3 ↪ Fin f.natDegree => w i) h2
            rw [hxOfIdx_eq b ⟨π, hπ⟩ h1', hxOfIdx_eq a (⟨π, hπ⟩ * g_h) h2', map_mul, Perm.mul_apply,
              hg_h, hh_x0]
        have hwalk : ∀ {p q : Fin Γ.N}, Γ.toGraph.Walk p q →
            xOfIdx ((finCongr hN.symm).symm p) = xOfIdx ((finCongr hN.symm).symm q) := by
          intro p q wpq
          induction wpq with
          | nil => rfl
          | @cons p r q hpr _ ih =>
            have h1 := hadj_x ((finCongr hN.symm).symm p) ((finCongr hN.symm).symm r) (by simpa using hpr)
            exact h1.trans ih
        simpa using hwalk w
      · intro hxy
        let gu := Classical.choose ((hO_iff (O_orb.get u)).1 (List.get_mem _ _))
        let gv := Classical.choose ((hO_iff (O_orb.get v)).1 (List.get_mem _ _))
        have hgu : ω₀.trans gu.1.toEmbedding = O_orb.get u :=
          Classical.choose_spec ((hO_iff (O_orb.get u)).1 (List.get_mem _ _))
        have hgv : ω₀.trans gv.1.toEmbedding = O_orb.get v :=
          Classical.choose_spec ((hO_iff (O_orb.get v)).1 (List.get_mem _ _))
        have hdiff_x0 : φ (gu⁻¹ * gv) x₀ = x₀ := by
          rw [map_mul, map_inv, Perm.mul_apply]
          have hveq : φ gv x₀ = φ gu x₀ := (hxOfIdx_eq v gv hgv).symm.trans (hxy.symm.trans (hxOfIdx_eq u gu hgu))
          rw [hveq, ← Perm.mul_apply, inv_mul_cancel, Perm.coe_one, id_eq]
        obtain ⟨g', hg'_fix, hg'_alt⟩ := hodd_stab (gu⁻¹ * gv) hdiff_x0
        let k_m := φ (g'⁻¹ * (gu⁻¹ * gv))
        have hk_x0 : k_m x₀ = x₀ := by
          have hg'x0 : φ g' x₀ = x₀ := hstab_fix_x0 g' hg'_fix
          have h1 : k_m x₀ = (φ g')⁻¹ (φ (gu⁻¹ * gv) x₀) := by
            simp only [k_m, map_mul, Perm.mul_apply, map_inv]
          rw [h1, hdiff_x0]
          exact Perm.inv_eq_iff_eq.2 hg'x0.symm
        have hk_cl := hh_gen k_m hg'_alt hk_x0
        -- Let's use the clean vertex map `idxOf : GalLab f ℓ → Fin O_orb.length` via `O_orb.get`
        have hex_idx : ∀ g : GalLab f ℓ, ∃ w : Fin O_orb.length, O_orb.get w = ω₀.trans g.1.toEmbedding := by
          intro g
          obtain ⟨w, hw⟩ := List.get_of_mem ((hO_iff (ω₀.trans g.1.toEmbedding)).2 ⟨g, rfl⟩)
          exact ⟨w, hw⟩
        let idxOf : GalLab f ℓ → Fin O_orb.length := fun g => Classical.choose (hex_idx g)
        have hidxOf_spec : ∀ g : GalLab f ℓ, O_orb.get (idxOf g) = ω₀.trans g.1.toEmbedding :=
          fun g => Classical.choose_spec (hex_idx g)
        have hidxOf_eq : ∀ g₁ g₂ : GalLab f ℓ,
            ω₀.trans g₁.1.toEmbedding = ω₀.trans g₂.1.toEmbedding → idxOf g₁ = idxOf g₂ := by
          intro g₁ g₂ h
          apply (List.Nodup.get_inj_iff hO_nd).1
          exact (hidxOf_spec g₁).trans (h.trans (hidxOf_spec g₂).symm)
        have hidx_adj_h : ∀ g : GalLab f ℓ,
            Γ.toGraph.Reachable (finCongr hN.symm (idxOf g)) (finCongr hN.symm (idxOf (g * g_h))) := by
          intro g
          by_cases heq : idxOf g = idxOf (g * g_h)
          · rw [heq]
          · apply SimpleGraph.Adj.reachable
            rw [hΓ_adj]
            refine ⟨heq, Or.inl ⟨g.1, g.2, (hidxOf_spec g).symm, ?_⟩⟩
            rw [hidxOf_spec]; ext i; rfl
        have hidx_adj_σ0 : ∀ g : GalLab f ℓ, idxOf (g * g_σ0) = idxOf g := by
          intro g
          apply hidxOf_eq
          refine Function.Embedding.ext fun i => ?_
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Perm.mul_apply]
          have := congrArg (fun w : Fin 3 ↪ Fin f.natDegree => w i) hg_σ0_fix
          exact congrArg g.1 this
        have hidx_inv_h : ∀ g : GalLab f ℓ,
            Γ.toGraph.Reachable (finCongr hN.symm (idxOf g)) (finCongr hN.symm (idxOf (g * g_h⁻¹))) := by
          intro g
          have h := hidx_adj_h (g * g_h⁻¹)
          have heq : g * g_h⁻¹ * g_h = g := by group
          rw [heq] at h
          exact h.symm
        have hidx_inv_σ0 : ∀ g : GalLab f ℓ, idxOf (g * g_σ0⁻¹) = idxOf g := by
          intro g
          have h := (hidx_adj_σ0 (g * g_σ0⁻¹)).symm
          have heq : g * g_σ0⁻¹ * g_σ0 = g := by group
          rwa [heq] at h
        have hind_cl : ∀ s ∈ Subgroup.closure ({σ₀_m, h_m} : Set (Perm (Fin m))),
            ∀ g : GalLab f ℓ, ∃ gs : GalLab f ℓ, φ gs = s ∧
              Γ.toGraph.Reachable (finCongr hN.symm (idxOf g)) (finCongr hN.symm (idxOf (g * gs))) := by
          intro s hs
          induction hs using Subgroup.closure_induction with
          | mem x hx =>
            rcases hx with rfl | rfl
            · intro g; exact ⟨g_σ0, hg_σ0, by rw [hidx_adj_σ0]⟩
            · intro g; exact ⟨g_h, hg_h, hidx_adj_h g⟩
          | one => intro g; exact ⟨1, map_one _, by simp⟩
          | mul x y _ _ ihx ihy =>
            intro g
            obtain ⟨gx, hgx, hrx⟩ := ihx g
            obtain ⟨gy, hgy, hry⟩ := ihy (g * gx)
            refine ⟨gx * gy, by rw [map_mul, hgx, hgy], ?_⟩
            rw [← mul_assoc]
            exact hrx.trans hry
          | inv x _ ihx =>
            intro g
            obtain ⟨gx, hgx, hrx⟩ := ihx g
            refine ⟨gx⁻¹, by rw [map_inv, hgx], ?_⟩
            obtain ⟨gx', hgx', hrx'⟩ := ihx (g * gx⁻¹)
            have heq : gx' = gx := hφ_inj (hgx'.trans hgx.symm)
            rw [heq] at hrx'
            have heq2 : g * gx⁻¹ * gx = g := by group
            rw [heq2] at hrx'
            exact hrx'.symm
        obtain ⟨gk, hgk, hrk⟩ := hind_cl k_m hk_cl (gu * g')
        have hgk_eq : gk = g'⁻¹ * (gu⁻¹ * gv) := hφ_inj hgk
        have hprod_eq : gu * g' * gk = gv := by rw [hgk_eq]; group
        rw [hprod_eq] at hrk
        have hu_idx : idxOf (gu * g') = u := by
          apply (List.Nodup.get_inj_iff hO_nd).1
          rw [hidxOf_spec, ← hgu]
          refine Function.Embedding.ext fun i => ?_
          simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Perm.mul_apply]
          have := congrArg (fun w : Fin 3 ↪ Fin f.natDegree => w i) hg'_fix
          exact congrArg gu.1 this
        have hv_idx : idxOf gv = v := by
          apply (List.Nodup.get_inj_iff hO_nd).1
          rw [hidxOf_spec, ← hgv]
        rwa [hu_idx, hv_idx] at hrk
    -- Now `parts = liftComps O_orb (graphComponents Γ)` has length `m` and satisfies `validBlockPartsB`
    let comps := (graphComponentsP Γ).run O
    let parts := liftComps O_orb comps
    have hcomps : comps = graphComponents Γ := run_graphComponentsP O Γ
    have hinv_orb := (tupleOrbitalGraphsP_invariant hO hg 3 (by decide) O_orb hO_nd).1 Γ hΓ_mem
    obtain ⟨hN', -, -, hΓ_inv, -⟩ := hinv_orb
    have hclosedFin : ∀ π ∈ GalLab f ℓ, ∀ u : Fin O_orb.length,
        (O_orb.get u).trans π.toEmbedding ∈ O_orb :=
      fun π hπ u => mem_tupleOrbP_closed hO hg 3 O_orb hO_orb_mem _ (List.get_mem _ _) π hπ
    have hparts_spec : parts.length = m ∧
        (∃ τ_blk : Fin m ≃ Fin parts.length,
          ∀ (x : Fin m) (ω : Fin 3 ↪ Fin f.natDegree),
            ω ∈ parts.get (τ_blk x) ↔ ∃ g : GalLab f ℓ, ω₀.trans g.1.toEmbedding = ω ∧ φ g x₀ = x) := by
      have hlift_iff : ∀ (blk : List (Fin Γ.N)) (ω : Fin 3 ↪ Fin f.natDegree),
          ω ∈ blk.filterMap (fun idx =>
            if h : idx.1 < O_orb.length then some (O_orb.get ⟨idx.1, h⟩) else none) ↔
            ∃ idx ∈ blk, ∃ h : idx.1 < O_orb.length, O_orb.get ⟨idx.1, h⟩ = ω := by
        intro blk ω
        simp only [List.mem_filterMap]
        constructor
        · rintro ⟨idx, hidx, hopt⟩
          split_ifs at hopt with hlt
          exact ⟨idx, hidx, hlt, Option.some.inj hopt⟩
        · rintro ⟨idx, hidx, hlt, rfl⟩
          exact ⟨idx, hidx, by simp [hlt]⟩
      have hblk_to_x : ∀ blk ∈ comps, ∃! x : Fin m,
          ∀ v ∈ blk, xOfIdx (finCongr hN v) = x := by
        intro blk hblk
        rw [hcomps] at hblk
        obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil blk (graphComponents_nonempty Γ blk hblk)
        refine ⟨xOfIdx (finCongr hN v₀), fun v hv => ?_, fun y hy => ?_⟩
        · have hsm : Γ.toGraph.Reachable v₀ v :=
            (graphComponents_same_iff Γ v₀ v).1 ⟨blk, hblk, hv₀, hv⟩
          have hsm' : Γ.toGraph.Reachable (finCongr hN.symm (finCongr hN v₀))
              (finCongr hN.symm (finCongr hN v)) := by simpa using hsm
          exact ((hreach_iff _ _).1 hsm').symm
        · exact (hy v₀ hv₀).symm
      let toX : Fin parts.length → Fin m := fun i =>
        Classical.choose (hblk_to_x (comps.get (finCongr (by simp [parts, liftComps]) i)) (List.get_mem _ _)).exists
      have htoX_spec : ∀ i : Fin parts.length, ∀ v ∈ comps.get (finCongr (by simp [parts, liftComps]) i),
          xOfIdx (finCongr hN v) = toX i := fun i =>
        Classical.choose_spec (hblk_to_x (comps.get (finCongr (by simp [parts, liftComps]) i)) (List.get_mem _ _)).exists
      have htoX_bij : Function.Bijective toX := by
        constructor
        · intro i₁ i₂ heq
          let c₁ := comps.get (finCongr (by simp [parts, liftComps]) i₁)
          let c₂ := comps.get (finCongr (by simp [parts, liftComps]) i₂)
          obtain ⟨v₁, hv₁⟩ := List.exists_mem_of_ne_nil c₁ (graphComponents_nonempty Γ c₁ (hcomps ▸ List.get_mem _ _))
          obtain ⟨v₂, hv₂⟩ := List.exists_mem_of_ne_nil c₂ (graphComponents_nonempty Γ c₂ (hcomps ▸ List.get_mem _ _))
          have hx12 : xOfIdx (finCongr hN v₁) = xOfIdx (finCongr hN v₂) :=
            (htoX_spec i₁ v₁ hv₁).trans (heq.trans (htoX_spec i₂ v₂ hv₂).symm)
          have hreach : Γ.toGraph.Reachable v₁ v₂ := by
            simpa using (hreach_iff (finCongr hN v₁) (finCongr hN v₂)).2 hx12
          obtain ⟨B, hB, hBv1, hBv2⟩ := (graphComponents_same_iff Γ v₁ v₂).2 hreach
          have heq1 : c₁ = B := graphComponents_disjoint Γ c₁ (hcomps ▸ List.get_mem _ _) B hB v₁ hv₁ hBv1
          have heq2 : c₂ = B := graphComponents_disjoint Γ c₂ (hcomps ▸ List.get_mem _ _) B hB v₂ hv₂ hBv2
          have hnd_comps : comps.Nodup := by
            rw [hcomps, graphComponents_eq]
            refine (List.nodup_finRange Γ.N |>.filter _).map_on fun j₁ hj₁ j₂ hj₂ heq => ?_
            have h1 : Γ.toGraph.Reachable j₂ j₁ :=
              (mem_compBlock_iff Γ j₂ j₁).1
                (heq ▸ (mem_compBlock_iff Γ j₁ j₁).2 (SimpleGraph.Reachable.refl j₁))
            have h2 := (mem_compReps_iff Γ j₁).1 hj₁ j₂ h1.symm
            have h3 := (mem_compReps_iff Γ j₂).1 hj₂ j₁ h1
            exact Fin.ext (by omega)
          have hc12 : c₁ = c₂ := heq1.trans heq2.symm
          exact (finCongr (by simp [parts, liftComps])).injective ((List.Nodup.get_inj_iff hnd_comps).1 hc12)
        · intro x
          obtain ⟨ω, hω, g, hg, hgx⟩ := hO_surj_x x
          obtain ⟨u, hu⟩ := List.get_of_mem hω
          obtain ⟨blk, hblk, hv_blk⟩ := graphComponents_cover Γ (finCongr hN.symm u)
          obtain ⟨k, hk⟩ := List.get_of_mem (hcomps ▸ hblk : blk ∈ comps)
          let i : Fin parts.length := (finCongr (by simp [parts, liftComps])).symm k
          refine ⟨i, ?_⟩
          have hv_mem : finCongr hN.symm u ∈ comps.get (finCongr (by simp [parts, liftComps]) i) := by
            rw [show finCongr (by simp [parts, liftComps]) i = k from Equiv.apply_symm_apply _ _, hk]
            exact hv_blk
          have hx_eq := htoX_spec i _ hv_mem
          rw [← hx_eq, show finCongr hN (finCongr hN.symm u) = u from Equiv.apply_symm_apply _ _]
          exact (hxOfIdx_eq u g (hg.trans hu.symm)).trans hgx
      let τ_blk := (Equiv.ofBijective toX htoX_bij).symm
      refine ⟨(Fintype.card_fin parts.length).symm.trans ((Fintype.card_congr τ_blk.symm).trans (Fintype.card_fin m)),
        τ_blk, fun x ω => ?_⟩
      have hblk_get := List.getElem_map (f := fun blk : List (Fin Γ.N) => blk.filterMap fun idx =>
        if h : idx.1 < O_orb.length then some (O_orb.get ⟨idx.1, h⟩) else none)
        (l := comps) (i := (τ_blk x).1) (h := (τ_blk x).2)
      change ω ∈ (List.map (fun blk : List (Fin Γ.N) => blk.filterMap fun idx =>
        if h : idx.1 < O_orb.length then some (O_orb.get ⟨idx.1, h⟩) else none) comps)[(τ_blk x).1]'(τ_blk x).2 ↔ _
      rw [hblk_get, hlift_iff]
      have htoX_tau : toX (τ_blk x) = x := Equiv.ofBijective_apply_symm_apply _ htoX_bij x
      constructor
      · rintro ⟨idx, hidx, hlt, rfl⟩
        have hx_eq := htoX_spec (τ_blk x) idx hidx
        rw [htoX_tau] at hx_eq
        let u : Fin O_orb.length := ⟨idx.1, hlt⟩
        have hidx_u : finCongr hN idx = u := Fin.ext rfl
        rw [hidx_u] at hx_eq
        obtain ⟨g, hg_eq⟩ := (hO_iff (O_orb.get u)).1 (List.get_mem _ _)
        refine ⟨g, hg_eq, ?_⟩
        rw [← hxOfIdx_eq u g hg_eq, hx_eq]
      · rintro ⟨g, hg_eq, hgx⟩
        have hω_in : ω ∈ O_orb := (hO_iff ω).2 ⟨g, hg_eq⟩
        obtain ⟨u, hu⟩ := List.get_of_mem hω_in
        obtain ⟨blk, hblk, hv_blk⟩ := graphComponents_cover Γ (finCongr hN.symm u)
        obtain ⟨k, hk⟩ := List.get_of_mem (hcomps ▸ hblk : blk ∈ comps)
        let i : Fin parts.length := (finCongr (by simp [parts, liftComps])).symm k
        have hv_mem : finCongr hN.symm u ∈ comps.get (finCongr (by simp [parts, liftComps]) i) := by
          rw [show finCongr (by simp [parts, liftComps]) i = k from Equiv.apply_symm_apply _ _, hk]
          exact hv_blk
        have hti : toX i = x := by
          have := htoX_spec i _ hv_mem
          rw [← this, show finCongr hN (finCongr hN.symm u) = u from Equiv.apply_symm_apply _ _]
          exact (hxOfIdx_eq u g (hg_eq.trans hu.symm)).trans hgx
        have hi_eq : i = τ_blk x := (Equiv.ofBijective toX htoX_bij).injective (hti.trans htoX_tau.symm)
        refine ⟨finCongr hN.symm u, ?_, u.2, ?_⟩
        · rw [← hi_eq]; exact hv_mem
        · exact hu
    obtain ⟨hparts_len, τ_blk, hτ_spec⟩ := hparts_spec
    have hparts_inv : ∀ π ∈ GalLab f ℓ, ∀ B ∈ parts, ∃ B' ∈ parts,
        ∀ ω, ω ∈ B' ↔ ∃ ω₀' ∈ B, ω = ω₀'.trans π.toEmbedding := by
      intro π hπ B hB
      obtain ⟨j, hj⟩ := List.get_of_mem hB
      let x := τ_blk.symm j
      have hB_eq : B = parts.get (τ_blk x) := by rw [← hj]; simp [x]
      refine ⟨parts.get (τ_blk (φ ⟨π, hπ⟩ x)), List.get_mem _ _, fun ω => ?_⟩
      rw [hτ_spec (φ ⟨π, hπ⟩ x) ω, hB_eq]
      constructor
      · rintro ⟨g, rfl, hg_x⟩
        let g' : GalLab f ℓ := ⟨π, hπ⟩⁻¹ * g
        refine ⟨ω₀.trans g'.1.toEmbedding, (hτ_spec x _).2 ⟨g', rfl, ?_⟩, ?_⟩
        · simp only [g', map_mul, map_inv, Perm.mul_apply, hg_x]
          rw [← Perm.mul_apply, inv_mul_cancel, Perm.coe_one, id_eq]
        · ext i; simp [g', Perm.mul_apply]
      · rintro ⟨ω₁, hω₁, rfl⟩
        obtain ⟨g', rfl, hg'x⟩ := (hτ_spec x ω₁).1 hω₁
        refine ⟨⟨π, hπ⟩ * g', ?_, ?_⟩
        · ext i; rfl
        · rw [map_mul, Perm.mul_apply, hg'x]
    have hnodup_filterMap : ∀ (l : List (Fin Γ.N))
        (fn : Fin Γ.N → Option (Fin 3 ↪ Fin f.natDegree)),
        l.Nodup → (∀ a b y, fn a = some y → fn b = some y → a = b) →
        (l.filterMap fn).Nodup := by
      intro l fn hnd hinj
      induction l with
      | nil => simp
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        rw [List.filterMap_cons]
        cases ha : fn a with
        | none => exact ih hnd.2
        | some y =>
          rw [List.nodup_cons]
          refine ⟨?_, ih hnd.2⟩
          intro hy
          obtain ⟨b, hb, hfb⟩ := List.mem_filterMap.1 hy
          exact hnd.1 (hinj a b y ha hfb ▸ hb)
    have hvalid : validBlockPartsB O_orb parts = true := by
      simp only [validBlockPartsB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.any_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
        Bool.not_eq_true']
      refine ⟨⟨⟨⟨⟨hO_nd, by omega⟩, by omega⟩, fun B hB => ?_⟩, fun ω hω => ?_⟩, fun i j => ?_⟩
      · obtain ⟨blk, hblk, rfl⟩ := List.mem_map.1 hB
        have hblk' : blk ∈ graphComponents Γ := hcomps ▸ hblk
        obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil blk (graphComponents_nonempty Γ blk hblk')
        have hlt0 : v₀.1 < O_orb.length := hN ▸ v₀.2
        have hblk_nd : blk.Nodup := by
          rw [graphComponents_eq] at hblk'
          obtain ⟨r, -, rfl⟩ := List.mem_map.1 hblk'
          exact compBlock_nodup Γ r
        refine ⟨⟨?_, hnodup_filterMap blk _ hblk_nd fun a b y ha hb => ?_⟩, fun ω hω => ?_⟩
        · rw [Bool.eq_false_iff]; intro hemp
          have hmem : O_orb.get ⟨v₀.1, hlt0⟩ ∈ blk.filterMap fun idx =>
              if h : idx.1 < O_orb.length then some (O_orb.get ⟨idx.1, h⟩) else none :=
            List.mem_filterMap.2 ⟨v₀, hv₀, by simp [hlt0]⟩
          rw [List.isEmpty_iff.1 hemp] at hmem; cases hmem
        · by_cases ha_lt : a.1 < O_orb.length
          · rw [dif_pos ha_lt] at ha
            obtain ⟨rfl⟩ := Option.some.inj ha
            by_cases hb_lt : b.1 < O_orb.length
            · rw [dif_pos hb_lt] at hb
              have hget := (List.Nodup.get_inj_iff hO_nd).1 (Option.some.inj hb).symm
              exact Fin.ext (congrArg (Fin.val : Fin O_orb.length → ℕ) hget)
            · rw [dif_neg hb_lt] at hb; cases hb
          · rw [dif_neg ha_lt] at ha; cases ha
        · obtain ⟨idx, _, hflt⟩ := List.mem_filterMap.1 hω
          by_cases hlt : idx.1 < O_orb.length
          · rw [dif_pos hlt] at hflt
            obtain ⟨rfl⟩ := Option.some.inj hflt
            exact List.get_mem _ _
          · rw [dif_neg hlt] at hflt; cases hflt
      · obtain ⟨g, hg_eq⟩ := (hO_iff ω).1 hω
        exact ⟨parts.get (τ_blk (φ g x₀)), List.get_mem _ _, (hτ_spec _ _).2 ⟨g, hg_eq, rfl⟩⟩
      · by_cases hij : i = j
        · exact Or.inl hij
        · right
          intro ω hωi
          rw [Bool.eq_false_iff]; intro hωj
          obtain ⟨g₁, hg₁, hgx1⟩ := (hτ_spec (τ_blk.symm i) ω).1 (by simpa using hωi)
          obtain ⟨g₂, hg₂, hgx2⟩ := (hτ_spec (τ_blk.symm j) ω).1 (by simpa [decide_eq_true_eq] using hωj)
          have hstab : ω₀.trans (g₁⁻¹ * g₂).1.toEmbedding = ω₀ := by
            refine Function.Embedding.ext fun k => ?_
            have := congrArg (fun w : Fin 3 ↪ Fin f.natDegree => g₁.1⁻¹ (w k)) (hg₁.trans hg₂.symm)
            simpa [Perm.mul_apply] using this.symm
          have hfix := hstab_fix_x0 (g₁⁻¹ * g₂) hstab
          rw [map_mul, map_inv] at hfix
          have hfix2 := congrArg (φ g₁) hfix
          rw [← Perm.mul_apply, mul_inv_cancel_left, hgx1, hgx2] at hfix2
          exact hij (τ_blk.symm.injective hfix2.symm)
    obtain ⟨hsys, -, hm8, hmn⟩ := validBlockPartsB_spec hvalid hparts_inv
    -- Prove `tryF1GraphP f a O_orb Γ` succeeds
    have htry_graph : ∃ gens, (tryF1GraphP f a O_orb Γ).run O = some gens := by
      have hresB_some := lemmaBResolventsP_complete hO hg hsys
      rcases hresB : (lemmaBResolventsP f a 3 O_orb parts).run O with _ | ⟨c₀, c₁, hPi, bPi⟩
      · rw [hresB] at hresB_some; cases hresB_some
      · obtain ⟨hvPi, hHPi, hHmPi, hHsPi, hHdegPi, hLabPi, hgalPi⟩ :=
          lemmaBResolventsP_galois_eq hO hg hsys hresB
        let φ_blk : GalLab f ℓ →* Perm (Fin parts.length) :=
          { toFun := fun g => permOnTupleBlocks hsys.1 hsys.2.2.2.1 g.1 (hsys.2.2.2.2 g.1 g.2)
              (hsys.2.2.2.2 g.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g.2))
            map_one' := by
              apply Equiv.ext; intro i
              obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
              have hmem := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 1
                (hsys.2.2.2.2 1 (GalLab f ℓ).one_mem)
                (hsys.2.2.2.2 1⁻¹ (GalLab f ℓ).one_mem) i w₀).2 ⟨w₀, hw₀, by ext; rfl⟩
              by_contra hne
              exact hsys.2.2.2.1 _ i hne w₀ hmem hw₀
            map_mul' := fun g₁ g₂ => by
              apply Equiv.ext; intro i
              obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil (parts.get i) (hsys.1 _ (List.get_mem _ _))
              have h2 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₂.1 (hsys.2.2.2.2 g₂.1 g₂.2)
                (hsys.2.2.2.2 g₂.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₂.2)) i
                (w₀.trans g₂.1.toEmbedding)).2 ⟨w₀, hw₀, rfl⟩
              have h1 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g₁.1 (hsys.2.2.2.2 g₁.1 g₁.2)
                (hsys.2.2.2.2 g₁.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g₁.2)) _
                ((w₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding)).2 ⟨_, h2, rfl⟩
              have h12 := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 (g₁.1 * g₂.1)
                (hsys.2.2.2.2 (g₁.1 * g₂.1) ((GalLab f ℓ).mul_mem g₁.2 g₂.2))
                (hsys.2.2.2.2 (g₁.1 * g₂.1)⁻¹ (Subgroup.inv_mem (GalLab f ℓ) ((GalLab f ℓ).mul_mem g₁.2 g₂.2)))
                i (w₀.trans (g₁.1 * g₂.1).toEmbedding)).2 ⟨w₀, hw₀, rfl⟩
              have heq : (w₀.trans g₂.1.toEmbedding).trans g₁.1.toEmbedding =
                  w₀.trans (g₁.1 * g₂.1).toEmbedding := by ext a; rfl
              rw [heq] at h1
              by_contra hne
              exact hsys.2.2.2.1 _ _ hne _ h12 h1 }
        have hφ_blk_eq : ∀ (g : GalLab f ℓ) (x : Fin m), φ_blk g (τ_blk x) = τ_blk (φ g x) := by
          intro g x
          obtain ⟨w₀, hw₀⟩ := List.exists_mem_of_ne_nil (parts.get (τ_blk x)) (hsys.1 _ (List.get_mem _ _))
          obtain ⟨g₀, rfl, hg0x⟩ := (hτ_spec x w₀).1 hw₀
          have hmem := (permOnTupleBlocks_spec hsys.1 hsys.2.2.2.1 g.1 (hsys.2.2.2.2 g.1 g.2)
            (hsys.2.2.2.2 g.1⁻¹ (Subgroup.inv_mem (GalLab f ℓ) g.2)) (τ_blk x)
            ((ω₀.trans g₀.1.toEmbedding).trans g.1.toEmbedding)).2 ⟨_, hw₀, rfl⟩
          have hmem2 : (ω₀.trans g₀.1.toEmbedding).trans g.1.toEmbedding ∈ parts.get (τ_blk (φ g x)) := by
            rw [hτ_spec (φ g x)]
            refine ⟨g * g₀, ?_, ?_⟩
            · ext k; rfl
            · rw [map_mul, Perm.mul_apply, hg0x]
          by_contra hne
          exact hsys.2.2.2.1 _ _ hne _ hmem hmem2
        have hrange_giant : IsGiant φ_blk.range := by
          intro σ hσA
          let σ_m : Perm (Fin m) := Equiv.permCongr τ_blk.symm σ
          have hσ_m : σ_m ∈ alternatingGroup (Fin m) := by
            rw [Perm.mem_alternatingGroup] at hσA ⊢; simpa [σ_m] using hσA
          obtain ⟨g, hg_m⟩ := hAlt_in_range hσ_m
          refine ⟨g, ?_⟩
          apply Equiv.ext; intro j
          have h1 := hφ_blk_eq g (τ_blk.symm j)
          simpa [σ_m, Equiv.permCongr_apply, hg_m] using h1
        have hgal_giant : IsGiant (GalLab hPi (labelOfProd hvPi hHPi)) := by
          intro σ hσA
          let σ_p : Perm (Fin parts.length) := Equiv.permCongr (finCongr hHdegPi) σ
          have hσ_p : σ_p ∈ alternatingGroup (Fin parts.length) := by
            rw [Perm.mem_alternatingGroup] at hσA ⊢; simpa [σ_p] using hσA
          obtain ⟨g, hg_p⟩ := hrange_giant hσ_p
          apply (hgalPi σ).2
          refine ⟨g.1, g.2, ?_⟩
          apply Equiv.ext; intro i
          have := congrArg (fun τ : Perm (Fin parts.length) =>
            (finCongr (natDegree_of_prod hHPi)).symm (τ (finCongr (natDegree_of_prod hHPi) i))) hg_p
          simpa [φ_blk, σ_p, Equiv.permCongr_apply] using this.symm
        have hfl : (ansFactorQ O hPi).length = 1 :=
          f1_resolvent_len_one hO hvPi hHPi hHmPi hHdegPi (by omega) hgal_giant
        have hHirr : Irreducible hPi := by
          obtain ⟨q, hq⟩ := List.length_eq_one_iff.1 hfl
          obtain ⟨hF1, hF2⟩ := hO.lll hPi hHmPi
          have hq_mem : q ∈ ansFactorQ O hPi := by rw [hq]; simp
          have hq_eq : q = hPi := by rw [← hF2, hq]; simp
          exact hq_eq ▸ (hF1 q hq_mem).2
        have hGoodPi : GoodInput hPi bPi (labelOfProd hvPi hHPi) := ⟨hHmPi, hHirr, hLabPi⟩
        have hgt := Core.giant_spec hO hLit.sixTransitive hGoodPi (by omega)
        have hgt1 : ((Core.giantP hPi bPi).run O).1 = true := hgt.1.2 hgal_giant
        set gt := (Core.giantP hPi bPi).run O
        have htop_iff : gt.2 = true ↔ φ_blk.range = ⊤ := by
          rw [hgt.2]
          constructor
          · intro htop
            ext σ
            simp only [Subgroup.mem_top, iff_true]
            let σ' : Perm (Fin hPi.natDegree) := Equiv.permCongr (finCongr hHdegPi).symm σ
            obtain ⟨π, hπ, hπeq⟩ := (hgalPi σ').1 (by rw [htop]; trivial)
            refine ⟨⟨π, hπ⟩, ?_⟩
            apply Equiv.ext; intro i
            have := congrArg (fun τ : Perm (Fin hPi.natDegree) =>
              finCongr (natDegree_of_prod hHPi) (τ ((finCongr (natDegree_of_prod hHPi)).symm i))) hπeq
            simpa [σ', Equiv.permCongr_apply, φ_blk] using this.symm
          · intro htop
            ext σ'
            simp only [Subgroup.mem_top, iff_true]
            let σ : Perm (Fin parts.length) := Equiv.permCongr (finCongr hHdegPi) σ'
            obtain ⟨⟨π, hπ⟩, hπeq⟩ := htop ▸ Subgroup.mem_top σ
            apply (hgalPi σ').2
            refine ⟨π, hπ, ?_⟩
            apply Equiv.ext; intro i
            have := congrArg (fun τ : Perm (Fin parts.length) =>
              (finCongr (natDegree_of_prod hHPi)).symm (τ (finCongr (natDegree_of_prod hHPi) i))) hπeq
            simpa [σ, Equiv.permCongr_apply, φ_blk] using this.symm
        let N := f.natDegree * parts.length * parts.length
        have hres3_some : ∃ H₃ b₃,
            (tripleLoopP f a parts c₀ c₁ (2 * N * N + 1)).run O = some (H₃, b₃) := by
          obtain ⟨c, hc1, hc2, hinj3⟩ := exists_tripleSLP_injective ℓ parts c₀ c₁ hvPi
          have hstab3 := (tripleSLP_equivariant ℓ hsys c₀ c₁ c).2
          have hspec3 := Core.labRes_spec hO hg N (tripleSLP f.natDegree parts c₀ c₁ c) hstab3
          have hne_none : (Core.labResP f a N (tripleSLP f.natDegree parts c₀ c₁ c)).run O ≠ none :=
            fun hnone => (hspec3.1.1 hnone) hinj3
          obtain ⟨⟨H₀, b₀⟩, hres⟩ := Option.ne_none_iff_exists'.1 hne_none
          exact tripleLoopP_run_isSome f a parts c₀ c₁ (2 * N * N + 1) ⟨c, hc1, hc2, H₀, b₀, hres⟩
        obtain ⟨H₃, b₃, hres3⟩ := hres3_some
        obtain ⟨c, -, -, hc_res⟩ := tripleLoopP_run_some f a parts c₀ c₁ _ H₃ b₃ hres3
        obtain ⟨heq3, hstab3⟩ := tripleSLP_equivariant ℓ hsys c₀ c₁ c
        have hspec3 := Core.labRes_spec hO hg N (tripleSLP f.natDegree parts c₀ c₁ c) hstab3
        have hinj3 : Function.Injective fun k => slpVal ℓ (tripleSLP f.natDegree parts c₀ c₁ c k) := by
          by_contra hnot
          have hnone := hspec3.1.2 hnot
          rw [hnone] at hc_res; cases hc_res
        obtain ⟨hH3, hb3_len, hb3⟩ := hspec3.2 H₃ b₃ hc_res
        have horb3 := factorOrbitsP_spec hO (tripleSLP f.natDegree parts c₀ c₁ c) _ heq3 hinj3 hH3 ⟨hb3_len, hb3⟩
        let orbs3 := (factorOrbitsOfP N H₃ b₃).run O
        let offDiag := orbs3.filter fun blk =>
          blk.any fun idx =>
            let t := idxToTriple f.natDegree parts.length idx
            t.1.1 == 0 && t.2.1 != t.2.2
        let x₁_m : Fin m := ⟨1, by omega⟩
        have hx0_ne_x1 : x₀ ≠ x₁_m := fun h => by have := congrArg Fin.val h; simp [x₀, x₁_m] at this
        have hx1_div : x₁_m.1 / a_p = 0 := Nat.div_eq_of_lt (by dsimp [x₁_m]; omega)
        let k₀ : Fin N := tripleIdx (e.symm P₀) (τ_blk x₀) (τ_blk x₁_m)
        obtain ⟨O₁, hO₁_orbs, hk0_in⟩ := horb3.1 k₀
        have hO₁_closed : ∀ x ∈ O₁, ∀ π : GalLab f ℓ,
            tripleIdx (π.1 (idxToTriple f.natDegree parts.length x).1)
              (φ_blk π (idxToTriple f.natDegree parts.length x).2.1)
              (φ_blk π (idxToTriple f.natDegree parts.length x).2.2) ∈ O₁ := by
          intro x hx π
          have hc := horb3.2.2 O₁ hO₁_orbs x hx π.1 π.2
          rw [dif_pos π.2] at hc
          dsimp only [φ_blk]
          exact hc
        have hO₁_iff : ∀ (r : Fin f.natDegree) (j₁ j₂ : Fin parts.length),
            tripleIdx r j₁ j₂ ∈ O₁ ↔
              ∃ g : GalLab f ℓ, g.1 (e.symm P₀) = r ∧ φ_blk g (τ_blk x₀) = j₁ ∧
                φ_blk g (τ_blk x₁_m) = j₂ := by
          intro r j₁ j₂
          constructor
          · intro hmem
            obtain ⟨π, hπ, hpeq⟩ := (horb3.2.1 k₀ (tripleIdx r j₁ j₂)).1 ⟨O₁, hO₁_orbs, hk0_in, hmem⟩
            rw [dif_pos hπ] at hpeq
            have heq_t := congrArg (idxToTriple f.natDegree parts.length) hpeq
            simp only [k₀, idxToTriple_tripleIdx] at heq_t
            exact ⟨⟨π, hπ⟩, congrArg Prod.fst heq_t, congrArg (fun p => p.2.1) heq_t,
              congrArg (fun p => p.2.2) heq_t⟩
          · rintro ⟨g, rfl, rfl, rfl⟩
            have := hO₁_closed k₀ hk0_in g
            rwa [idxToTriple_tripleIdx] at this
        have hO₁_offDiag : O₁ ∈ offDiag := by
          rw [List.mem_filter]
          refine ⟨hO₁_orbs, ?_⟩
          haveI := galLab_isPretransitive hg.1 hg.2.1 ℓ
          obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq (GalLab f ℓ) (e.symm P₀) (⟨0, hn1⟩ : Fin f.natDegree)
          let idx₀ : Fin N := tripleIdx (⟨0, hn1⟩ : Fin f.natDegree) (φ_blk π (τ_blk x₀)) (φ_blk π (τ_blk x₁_m))
          have hmem : idx₀ ∈ O₁ := (hO₁_iff _ _ _).2 ⟨π, hπ, rfl, rfl⟩
          rw [List.any_eq_true]
          refine ⟨idx₀, hmem, ?_⟩
          rw [idxToTriple_tripleIdx]
          have hne : φ_blk π (τ_blk x₀) ≠ φ_blk π (τ_blk x₁_m) :=
            fun h => hx0_ne_x1 (τ_blk.injective ((φ_blk π).injective h))
          simp [hne]
        have hrel_iff : ∀ (r : Fin f.natDegree) (j₁ j₂ : Fin parts.length),
            ((j₁ == j₂) || decide (tripleIdx r j₁ j₂ ∈ O₁)) = true ↔
              sameBlk (e r) (τ_blk.symm j₁) (τ_blk.symm j₂) := by
          intro r j₁ j₂
          rw [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
          let u₁ := τ_blk.symm j₁
          let u₂ := τ_blk.symm j₂
          constructor
          · rintro (rfl | hmem)
            · have hcov : u₁ ∈ (e r).1.sup id := by rw [(e r).2.2.2.2]; exact Finset.mem_univ _
              obtain ⟨B, hB, huB⟩ := Finset.mem_sup.1 hcov
              exact ⟨B, hB, huB, huB⟩
            · obtain ⟨g, hgr, hgj1, hgj2⟩ := (hO₁_iff r j₁ j₂).1 hmem
              have hu1 : φ g x₀ = u₁ := τ_blk.injective (by rw [← hφ_blk_eq, hgj1]; simp [u₁])
              have hu2 : φ g x₁_m = u₂ := τ_blk.injective (by rw [← hφ_blk_eq, hgj2]; simp [u₂])
              have her : e r = partAct (φ g) P₀ := by
                rw [← hgr, hφ_act g P₀]
              change sameBlk (e r) u₁ u₂
              rw [her, ← hu1, ← hu2, sameBlk_partAct, sameBlk_baseEquipartition (by omega) (by omega) rfl]
              simp [x₀, hx1_div]
          · intro hsb
            by_cases hj12 : j₁ = j₂
            · exact Or.inl hj12
            · right
              have hu12 : u₁ ≠ u₂ := fun h => hj12 (τ_blk.symm.injective h)
              obtain ⟨σ₁, hσ1_alt, hσ1_act⟩ := equipartition_transitive ha_ge hb_ge rfl (e r)
              have hsb0 : sameBlk P₀ (σ₁⁻¹ u₁) (σ₁⁻¹ u₂) := by
                have := (sameBlk_partAct σ₁ P₀ (σ₁⁻¹ u₁) (σ₁⁻¹ u₂)).1
                rw [hσ1_act, perm_apply_inv_self, perm_apply_inv_self] at this
                exact this hsb
              rw [sameBlk_baseEquipartition (by omega) (by omega) rfl] at hsb0
              obtain ⟨σ₂, hσ2_alt, hσ2_fix, hσ2_x0, hσ2_x1⟩ := stab_baseEquipartition_two_trans
                ha_ge hb_ge rfl hx0_ne_x1 (fun h => hu12 (σ₁⁻¹.injective h))
                (by simp [x₀, hx1_div]) hsb0
              let σ := σ₁ * σ₂
              have hσ_alt : σ ∈ alternatingGroup (Fin m) :=
                (alternatingGroup (Fin m)).mul_mem hσ1_alt hσ2_alt
              obtain ⟨g, hg⟩ := hAlt_in_range hσ_alt
              apply (hO₁_iff r j₁ j₂).2
              refine ⟨g, ?_, ?_, ?_⟩
              · apply e.injective
                have hact := hφ_act g P₀
                rw [← hact, hg]
                have hmul := congrArg (· P₀) ((partActHom a_p b_p m).map_mul σ₁ σ₂)
                change partAct (σ₁ * σ₂) P₀ = partAct σ₁ (partAct σ₂ P₀) at hmul
                rw [hmul, hσ2_fix, hσ1_act]
              · rw [hφ_blk_eq, hg]
                change τ_blk (σ₁ (σ₂ x₀)) = j₁
                rw [hσ2_x0, perm_apply_inv_self]; simp [u₁]
              · rw [hφ_blk_eq, hg]
                change τ_blk (σ₁ (σ₂ x₁_m)) = j₂
                rw [hσ2_x1, perm_apply_inv_self]; simp [u₂]
        have hver_some : ∃ gens, verifyF1Orbit f.natDegree parts.length gt.2 O₁ = some gens :=
          verifyF1Orbit_complete_aux ha_ge hb_ge rfl τ_blk hm8 hmn hparts_len
            hrange_giant htop_iff hO₁_closed hrel_iff
        obtain ⟨gens, hgens⟩ := hver_some
        have hfind_ne : offDiag.findSome? (verifyF1Orbit f.natDegree parts.length gt.2) ≠ none := by
          have hmem_find : ∀ l : List (List (Fin N)),
              O₁ ∈ l → l.findSome? (verifyF1Orbit f.natDegree parts.length gt.2) ≠ none := by
            intro l hl
            induction l with
            | nil => cases hl
            | cons x xs ih =>
              simp only [List.findSome?_cons]
              rcases List.mem_cons.1 hl with rfl | hl'
              · rw [hgens]; simp
              · cases hfx : verifyF1Orbit f.natDegree parts.length gt.2 x with
                | none => exact ih hl'
                | some _ => simp
          exact hmem_find offDiag hO₁_offDiag
        obtain ⟨gens', hgens'⟩ := Option.ne_none_iff_exists'.1 hfind_ne
        refine ⟨gens', ?_⟩
        unfold tryF1GraphP
        rw [Prog.run_bind]
        dsimp only
        rw [hvalid]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Prog.run_bind, hresB]
        dsimp only
        have hfac_eq : (Core.factorQP hPi).run O = ansFactorQ O hPi := by simp
        rw [Prog.run_bind, hfac_eq, hfl]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
        rw [hgt1]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [Prog.run_bind, hres3]
        dsimp only
        rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']
        exact hgens'
    obtain ⟨gens₁, htry_graph'⟩ := htry_graph
    obtain ⟨gens₂, htry_orb⟩ := firstSomeM_isSome hΓ_mem htry_graph'
    have htry_orb' : (tryF1OrbitP f a O_orb).run O = some gens₂ := by
      unfold tryF1OrbitP; rw [Prog.run_bind]; exact htry_orb
    exact firstSomeM_isSome hO_cand htry_orb'
  · -- `landauLabP f a (f.natDegree ^ 8)` returned `some els`
    dsimp only
    rw [Prog.run_pure']
    exact ⟨els, rfl⟩

/-- **Top-level `Spec.lean` QRH-free AS branch contract for `f1BranchP`**. -/
theorem f1BranchP_isASBranchQRHFreeAlg :
    IsASBranchQRHFreeAlg (fun f ℓ => IsF1PartitionAS (GalLab f ℓ)) f1BranchP := by
  intro O hO
  refine ⟨fun _ hLit _ f a ℓ hg _ => ⟨fun gens hrun => f1BranchP_sound hO hLit hg hrun,
    fun _ hF1 => f1BranchP_complete hO hLit hg hF1⟩, fun hA => f1BranchP_cost hO hA⟩

end F1Proofs

/-! ## 5. Computability and axiom hygiene audit -/

#assert_computable tripleIdx idxToTriple tripleE tripleSLP tripleLoopP liftComps validBlockPartsB
  canonClasses isEquivPartitionAB pushClassTarget? verifyF1Orbit tryF1GraphP tryF1OrbitP f1BranchP

#print axioms GaloisGroups.E2E.Primitive.f1BranchP_sound
#print axioms GaloisGroups.E2E.Primitive.f1BranchP_cost
#print axioms GaloisGroups.E2E.Primitive.f1BranchP_complete
#print axioms GaloisGroups.E2E.Primitive.f1BranchP_isASBranchQRHFreeAlg

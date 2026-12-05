import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundAffine
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundTensor
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.SoundSlice

/-!
# Soundness of Projective Classes, Tuple Block Systems, and Higman `G₀`-Primitivity

Proves:
1. `c2ProjClasses_sound`: `saBig` is a partition of `r0` into exact `𝔽_Q`-projective lines;
2. `c2BuildProjBlocksAux_sound`: `IsTupleBlockSystem` on `O_orb` and `G₀`-action on `fibArr`;
3. `c2CheckG0PrimOnProj_sound`: Higman's criterion proving `IsPreprimitive` on `Fin partsBig.length`
   and transporting `IsPreprimitive` equivariantly to `ℙ(A)` or `S_pts`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

private def c2BPA_fibers {n p dQ a₀ b : ℕ} (F : C2FQFieldData p dQ) (f₀ : ℕ)
    (src0 : Fin n) (n0 : List (Fin n)) (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p)
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (useSmall : Bool) (ptsA : List (List (Fin n))) : List (List (Fin n)) :=
  ptsA.map fun P =>
    let fqBasis := if useSmall then c2FQSubBasis p dQ f₀ F else []
    let sameLineA (u v : Fin a₀ → Fin dQ → ZMod p) : Bool :=
      if useSmall then
        match (List.finRange a₀).find? fun i => !(c2IsZeroQ (u i)) with
        | none => false
        | some i0 =>
          let ratio := c2FQMul F (v i0) (c2FQInv F (u i0))
          (c2CoordsInBasisZMod p dQ fqBasis ratio).isSome && (List.finRange a₀).all fun i =>
            let prod := c2FQMul F ratio (u i); (List.finRange dQ).all fun k => prod k == v i k
      else (c2FQRref F 2 ((List.finRange a₀).map fun i j => if j.1 == 0 then u i else v i)).1 == 1
    let tensorVecA (z : Fin n) : Option (Fin a₀ → Fin dQ → ZMod p) :=
      let tz := toTensor z
      ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (tz i m))).map fun m0 i => tz i m0
    let c0 := coordsA (P.headD src0)
    n0.filter fun z => match tensorVecA z with | none => false | some cz => sameLineA c0 cz

private def c2BPA_fibArr {n : ℕ} (fibers : List (List (Fin n))) : Array (Option ℕ) :=
  (fibers.mapIdx fun idx fib => (idx, fib)).foldl (fun arr (idx, fib) =>
    fib.foldl (fun a d => a.set! d.1 (some idx)) arr) (Array.replicate n none)

private def c2BPA_okPart {n : ℕ} (n0 : List (Fin n)) (fibers : List (List (Fin n)))
    (fibArr : Array (Option ℕ)) : Bool :=
  n0.all (fun d => (fibArr.getD d.1 none).isSome) &&
    (fibers.mapIdx fun idx fib => (idx, fib)).all fun (idx, fib) =>
      fib.all fun d => fibArr.getD d.1 none == some idx

private def c2BPA_okOrb3 {n p e : ℕ} (vecIdx : Fin n → Fin e → ZMod p)
    (idxVec : (Fin e → ZMod p) → Fin n) (orb3 : List (List (Fin 3 ↪ Fin n)))
    (fibArr : Array (Option ℕ)) : Bool :=
  orb3.all fun B => match B with
    | [] => true
    | t0 :: _ =>
      let fibOf (t : Fin 3 ↪ Fin n) : Option ℕ × Option ℕ :=
        (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none,
         fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none)
      let sameFib (t : Fin 3 ↪ Fin n) : Bool :=
        match fibOf t with | (some j1, some j2) => j1 == j2 | _ => false
      match fibOf t0 with
      | (some _, some _) => B.all fun t => sameFib t == sameFib t0
      | _ => B.all fun t => let (f1, f2) := fibOf t; f1.isNone || f2.isNone

private lemma c2BPA_okOrb3_mem_some {n p e : ℕ} (vecIdx : Fin n → Fin e → ZMod p)
    (idxVec : (Fin e → ZMod p) → Fin n) (orb3 : List (List (Fin 3 ↪ Fin n)))
    (fibArr : Array (Option ℕ))
    (hok : c2BPA_okOrb3 vecIdx idxVec orb3 fibArr = true)
    {B : List (Fin 3 ↪ Fin n)} (hB : B ∈ orb3) {hd : Fin 3 ↪ Fin n} {tl : List (Fin 3 ↪ Fin n)}
    (hBeq : B = hd :: tl) {j1 j2 : ℕ}
    (hhd : (fibArr.getD (idxVec (fun k => vecIdx (hd 1) k - vecIdx (hd 0) k)).1 none,
            fibArr.getD (idxVec (fun k => vecIdx (hd 2) k - vecIdx (hd 0) k)).1 none) = (some j1, some j2)) :
    ∀ t ∈ B,
      (match (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none,
              fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none) with
        | (some a, some b) => a == b | _ => false) = (j1 == j2) := by
  have h1 := List.all_eq_true.1 hok B hB
  dsimp only at h1
  generalize hB' : B = B' at h1
  rw [hBeq] at hB'
  cases hB'
  dsimp only at h1
  rw [hhd] at h1
  intro t ht
  exact beq_iff_eq.1 (List.all_eq_true.1 h1 t ht)

private lemma c2BPA_okOrb3_mem_none {n p e : ℕ} (vecIdx : Fin n → Fin e → ZMod p)
    (idxVec : (Fin e → ZMod p) → Fin n) (orb3 : List (List (Fin 3 ↪ Fin n)))
    (fibArr : Array (Option ℕ))
    (hok : c2BPA_okOrb3 vecIdx idxVec orb3 fibArr = true)
    {B : List (Fin 3 ↪ Fin n)} (hB : B ∈ orb3) {hd : Fin 3 ↪ Fin n} {tl : List (Fin 3 ↪ Fin n)}
    (hBeq : B = hd :: tl) {o1 o2 : Option ℕ}
    (hhd : (fibArr.getD (idxVec (fun k => vecIdx (hd 1) k - vecIdx (hd 0) k)).1 none,
            fibArr.getD (idxVec (fun k => vecIdx (hd 2) k - vecIdx (hd 0) k)).1 none) = (o1, o2))
    (hn : o1 = none ∨ o2 = none) :
    ∀ t ∈ B,
      (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none).isNone ||
      (fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none).isNone = true := by
  have h1 := List.all_eq_true.1 hok B hB
  dsimp only at h1
  generalize hB' : B = B' at h1
  rw [hBeq] at hB'
  cases hB'
  dsimp only at h1
  rw [hhd] at h1
  rcases hn with rfl | rfl
  · intro t ht; exact List.all_eq_true.1 h1 t ht
  · cases o1 <;> (intro t ht; exact List.all_eq_true.1 h1 t ht)

private def c2BPA_parts {n p e : ℕ} (vecIdx : Fin n → Fin e → ZMod p)
    (idxVec : (Fin e → ZMod p) → Fin n) (fibers : List (List (Fin n))) :
    List (List (Fin 2 ↪ Fin n)) :=
  fibers.map fun fib => (List.finRange n).flatMap fun x => fib.filterMap fun d =>
    let y := idxVec (fun k => vecIdx x k + vecIdx d k)
    if hne : x ≠ y then some (⟨![x, y], fun a1 a2 h => by fin_cases a1 <;> fin_cases a2 <;> simp_all [Ne.symm]⟩ : Fin 2 ↪ Fin n) else none

private lemma c2BuildProjBlocksAux_eq {n p e dQ a₀ b : ℕ} (F : C2FQFieldData p dQ) (f₀ : ℕ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 : Fin n) (n0 : List (Fin n))
    (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p)
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (useSmall : Bool) (ptsA : List (List (Fin n))) :
    let fibers := c2BPA_fibers F f₀ src0 n0 coordsA toTensor useSmall ptsA
    let fibArr := c2BPA_fibArr fibers
    let parts := c2BPA_parts vecIdx idxVec fibers
    c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA =
      if (fibers.map List.length).sum != n0.length || fibers.any (·.isEmpty) then none
      else if !c2BPA_okPart n0 fibers fibArr || !c2BPA_okOrb3 vecIdx idxVec orb3 fibArr then none
      else some (parts.flatten, parts, fibArr) := rfl

private def c2Prim_pairsOf {n : ℕ} (src0 : Fin n) (fibArr : Array (Option ℕ))
    (B : List (Fin 3 ↪ Fin n)) : List (ℕ × ℕ) :=
  B.filterMap fun t =>
    if t 0 != src0 then none
    else match fibArr.getD (t 1).1 none, fibArr.getD (t 2).1 none with
      | some i, some j => if i != j then some (i, j) else none
      | _, _ => none

private def c2Prim_adjOf (numPts : ℕ) (l : List (ℕ × ℕ)) : Array (Array Bool) :=
  l.foldl (fun mat (i, j) =>
    let mat1 := mat.set! i ((mat.getD i (Array.replicate numPts false)).set! j true)
    mat1.set! j ((mat1.getD j (Array.replicate numPts false)).set! i true))
    (Array.replicate numPts (Array.replicate numPts false))

private def c2Prim_graphOf {n : ℕ} (src0 : Fin n) (numPts : ℕ) (fibArr : Array (Option ℕ))
    (B : List (Fin 3 ↪ Fin n)) : GraphData :=
  ⟨numPts, fun u v => ((c2Prim_adjOf numPts (c2Prim_pairsOf src0 fibArr B)).getD u.1 #[]).getD v.1 false⟩

private lemma c2CheckG0PrimOnProj_eq {n : ℕ} (src0 : Fin n) (numPts : ℕ) (fibArr : Array (Option ℕ))
    (orb2 : List (List (Fin 2 ↪ Fin n))) (orb3 : List (List (Fin 3 ↪ Fin n))) :
    c2CheckG0PrimOnProj src0 numPts fibArr orb2 orb3 =
      if numPts < 2 then false
      else
        ((List.range numPts).all fun j =>
          orb2.any fun B =>
            (B.any fun t => t 0 == src0 && fibArr.getD (t 1).1 none == some 0) &&
            (B.any fun t => t 0 == src0 && fibArr.getD (t 1).1 none == some j)) &&
        (orb3.all fun B =>
          if (c2Prim_pairsOf src0 fibArr B).isEmpty then true
          else (graphComponents (c2Prim_graphOf src0 numPts fibArr B)).length == 1) := rfl

private lemma c2AdjArr_edge_mem (numPts : ℕ) (pairs : List (ℕ × ℕ)) (u v : Fin numPts)
    (huv : ((c2Prim_adjOf numPts pairs).getD u.1 #[]).getD v.1 false = true) :
    (u.1, v.1) ∈ pairs ∨ (v.1, u.1) ∈ pairs := by
  have hgetD : ∀ {α : Type} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size), a.getD i d = a[i]'hi :=
    fun a i d hi => by unfold Array.getD; rw [dif_pos hi]; rfl
  have hset_eq : ∀ {α : Type} (a : Array α) (r i : ℕ) (x : α) (hi : i < a.size),
      (a.set! r x)[i]'(by simp [hi]) = if i = r then x else a[i]'hi := fun a r i x hi => by
    by_cases hr : r < a.size
    · simp only [Array.set!, Array.setIfInBounds, hr, ↓reduceDIte]
      by_cases hir : i = r
      · subst hir; simp
      · rw [Array.getElem_set_ne hr hi (Ne.symm hir), if_neg hir]
    · simp only [Array.set!, Array.setIfInBounds, hr, ↓reduceDIte]
      rw [if_neg (fun (h : i = r) => hr (h ▸ hi))]
  have hfold_adj : ∀ (l : List (ℕ × ℕ)) (mat : Array (Array Bool)),
      mat.size = numPts → (∀ i (hi : i < mat.size), (mat[i]'hi).size = numPts) →
      let mat' := l.foldl (fun m (i, j) =>
        let m1 := m.set! i ((m.getD i (Array.replicate numPts false)).set! j true)
        m1.set! j ((m1.getD j (Array.replicate numPts false)).set! i true)) mat
      mat'.size = numPts ∧ (∀ i (hi : i < mat'.size), (mat'[i]'hi).size = numPts) ∧
      ∀ u v : Fin numPts, (mat'.getD u.1 #[]).getD v.1 false = true →
        (u.1, v.1) ∈ l ∨ (v.1, u.1) ∈ l ∨ (mat.getD u.1 #[]).getD v.1 false = true := by
    intro l; induction l with
    | nil => intro mat h1 h2; exact ⟨h1, h2, fun _ _ h => Or.inr (Or.inr h)⟩
    | cons pr tl ih =>
      intro mat h1 h2; rw [List.foldl_cons]
      have hset1_sz : ∀ (m : Array (Array Bool)) (r c : ℕ),
          m.size = numPts → (∀ i (hi : i < m.size), (m[i]'hi).size = numPts) →
          let m' := m.set! r ((m.getD r (Array.replicate numPts false)).set! c true)
          m'.size = numPts ∧ (∀ i (hi : i < m'.size), (m'[i]'hi).size = numPts) ∧
          ∀ u v : Fin numPts, (m'.getD u.1 #[]).getD v.1 false = true →
            (u.1 = r ∧ v.1 = c) ∨ (m.getD u.1 #[]).getD v.1 false = true := by
        intro m r c hm1 hm2
        have hsz' : (m.set! r ((m.getD r (Array.replicate numPts false)).set! c true)).size = numPts := by simp [hm1]
        have hrow_sz : ∀ i (hi : i < (m.set! r ((m.getD r (Array.replicate numPts false)).set! c true)).size),
            ((m.set! r ((m.getD r (Array.replicate numPts false)).set! c true))[i]'hi).size = numPts := fun i hi => by
          have hi_m : i < m.size := hm1.symm ▸ (hsz' ▸ hi)
          rw [hset_eq m r i _ hi_m]
          by_cases hir : i = r
          · subst hir; rw [if_pos rfl, Array.size_set!, hgetD m i _ hi_m, hm2 i hi_m]
          · rw [if_neg hir, hm2 i hi_m]
        refine ⟨hsz', hrow_sz, fun u v huv => ?_⟩
        have hu_m : u.1 < m.size := hm1.symm ▸ u.2
        have hu_m' : u.1 < (m.set! r ((m.getD r (Array.replicate numPts false)).set! c true)).size := hsz'.symm ▸ u.2
        have hv_m : v.1 < (m[u.1]'hu_m).size := (hm2 u.1 hu_m).symm ▸ v.2
        have hv_m' : v.1 < ((m.set! r ((m.getD r (Array.replicate numPts false)).set! c true))[u.1]'hu_m').size :=
          (hrow_sz u.1 hu_m').symm ▸ v.2
        rw [hgetD _ u.1 #[] hu_m'] at huv
        rw [hgetD m u.1 #[] hu_m, hgetD (m[u.1]'hu_m) v.1 false hv_m]
        by_cases hur : u.1 = r
        · have hrow : (m.set! r ((m.getD r (Array.replicate numPts false)).set! c true))[u.1]'hu_m' =
              (m[u.1]'hu_m).set! c true := by
            rw [hset_eq m r u.1 _ hu_m, if_pos hur, ← hur, hgetD m u.1 _ hu_m]
          rw [hrow, hgetD _ v.1 false (by simp [hv_m]), hset_eq (m[u.1]'hu_m) c v.1 true hv_m] at huv
          by_cases hvc : v.1 = c
          · exact Or.inl ⟨hur, hvc⟩
          · rw [if_neg hvc] at huv; exact Or.inr huv
        · have hrow : (m.set! r ((m.getD r (Array.replicate numPts false)).set! c true))[u.1]'hu_m' = m[u.1]'hu_m := by
            rw [hset_eq m r u.1 _ hu_m, if_neg hur]
          rw [hrow, hgetD _ v.1 false hv_m] at huv
          exact Or.inr huv
      have hs1 := hset1_sz mat pr.1 pr.2 h1 h2
      have hs2 := hset1_sz _ pr.2 pr.1 hs1.1 hs1.2.1
      have hrec := ih _ hs2.1 hs2.2.1
      refine ⟨hrec.1, hrec.2.1, fun u v huv => ?_⟩
      rcases hrec.2.2 u v huv with htl1 | htl2 | hm2
      · exact Or.inl (List.mem_cons_of_mem _ htl1)
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ htl2))
      · rcases hs2.2.2 u v hm2 with ⟨h1', h2'⟩ | hm1
        · exact Or.inr (Or.inl (by rw [show (v.1, u.1) = pr from Prod.ext h2' h1']; exact List.mem_cons_self))
        · rcases hs1.2.2 u v hm1 with ⟨h1', h2'⟩ | hm0
          · exact Or.inl (by rw [show (u.1, v.1) = pr from Prod.ext h1' h2']; exact List.mem_cons_self)
          · exact Or.inr (Or.inr hm0)
  have h0 := (hfold_adj pairs (Array.replicate numPts (Array.replicate numPts false)) (by simp)
    (fun i hi => by simp)).2.2 u v huv
  rcases h0 with h1 | h2 | hinit
  · exact Or.inl h1
  · exact Or.inr h2
  · exfalso
    rw [hgetD _ u.1 #[] (by simp [u.2]), Array.getElem_replicate,
        hgetD _ v.1 false (by simp [v.2]), Array.getElem_replicate] at hinit
    cases hinit

open scoped Polynomial LinearAlgebra.Projectivization Pointwise
open IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Soundness of `c2ProjClasses` -/

lemma c2ProjClasses_sound {n p dQ a₀ f₀ : ℕ} [hp : Fact p.Prime]
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (heInv : ∀ x, eF x ≠ 0 → eF (c2FQInv F x) = (eF x)⁻¹)
    {r0 : List (Fin n)} {coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p}
    (hr0_nz : ∀ v ∈ r0, ∃ i : Fin a₀, eF (coordsA v i) ≠ 0)
    {saQ saBig : List (List (Fin n))}
    (hcls : c2ProjClasses F f₀ r0 coordsA = some (saQ, saBig)) :
    (∀ C ∈ saBig, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
    (∀ v ∈ r0, ∃! idx : Fin saBig.length, v ∈ saBig[idx.1]'idx.2) ∧
    (∀ (idx : Fin saBig.length) (v : Fin n), v ∈ saBig[idx.1]'idx.2 →
      ∀ (h : Fin n), h ∈ (saBig[idx.1]'idx.2).head? →
        ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA h i)) ∧
    (∀ (idx₁ idx₂ : Fin saBig.length), idx₁ ≠ idx₂ →
      ∀ h₁ ∈ (saBig[idx₁.1]'idx₁.2).head?, ∀ h₂ ∈ (saBig[idx₂.1]'idx₂.2).head?,
        ¬ ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA h₂ i) = c * eF (coordsA h₁ i)) := by
  classical
  unfold c2ProjClasses at hcls; dsimp only at hcls
  split_ifs at hcls with hfq_ne
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hcls)
  let rel : (Fin a₀ → Fin dQ → ZMod p) → (Fin a₀ → Fin dQ → ZMod p) → Bool := fun u v =>
    (c2FQRref F 2 ((List.finRange a₀).map fun i (j : Fin 2) => if j.1 == 0 then u i else v i)).1 == 1
  have hrel_iff : ∀ u v : Fin n, u ∈ r0 → v ∈ r0 → (rel (coordsA u) (coordsA v) = true ↔
      ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ i : Fin a₀, eF (coordsA v i) = c * eF (coordsA u i)) := fun u v hu hv => by
    dsimp only [rel]; rw [beq_iff_eq]
    exact c2FQRref_two_rank_one_iff he0 heAdd heMul heInv (coordsA u) (coordsA v) (hr0_nz u hu) (hr0_nz v hv)
  -- Track foldl invariant for `groupBy rel`
  let step : List (List (Fin n)) → Fin n → List (List (Fin n)) := fun cls pt =>
    let idx := cls.findIdx fun c => match c.head? with | none => false | some h => rel (coordsA h) (coordsA pt)
    if idx < cls.length then cls.modify idx (pt :: ·) else cls ++ [[pt]]
  have hfold_inv : ∀ (l : List (Fin n)) (init : List (List (Fin n))),
      (∀ v ∈ l, v ∈ r0) →
      (∀ C ∈ init, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) →
      (∀ (i : Fin init.length) (v : Fin n), v ∈ init[i.1]'i.2 →
        ∀ h ∈ (init[i.1]'i.2).head?,
          ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ k : Fin a₀, eF (coordsA v k) = c * eF (coordsA h k)) →
      (∀ (i₁ i₂ : Fin init.length), i₁ ≠ i₂ →
        ∀ h₁ ∈ (init[i₁.1]'i₁.2).head?, ∀ h₂ ∈ (init[i₂.1]'i₂.2).head?,
          ¬ ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ k : Fin a₀, eF (coordsA h₂ k) = c * eF (coordsA h₁ k)) →
      let out := l.foldl step init
      (∀ C ∈ out, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
      (∀ v, (∃ i : Fin out.length, v ∈ out[i.1]'i.2) ↔ v ∈ l ∨ ∃ i : Fin init.length, v ∈ init[i.1]'i.2) ∧
      (∀ (i : Fin out.length) (v : Fin n), v ∈ out[i.1]'i.2 →
        ∀ h ∈ (out[i.1]'i.2).head?,
          ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ k : Fin a₀, eF (coordsA v k) = c * eF (coordsA h k)) ∧
      (∀ (i₁ i₂ : Fin out.length), i₁ ≠ i₂ →
        ∀ h₁ ∈ (out[i₁.1]'i₁.2).head?, ∀ h₂ ∈ (out[i₂.1]'i₂.2).head?,
          ¬ ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ k : Fin a₀, eF (coordsA h₂ k) = c * eF (coordsA h₁ k)) := by
    intro l; induction l with
    | nil =>
      intro init _ h1 h2 h3
      exact ⟨h1, fun v => by simp, h2, h3⟩
    | cons pt rest ih =>
      intro init hl h1 h2 h3
      rw [List.foldl_cons]
      have hpt_r0 : pt ∈ r0 := hl pt List.mem_cons_self
      let idx := init.findIdx fun c => match c.head? with | none => false | some h => rel (coordsA h) (coordsA pt)
      have hstep_inv :
          (∀ C ∈ step init pt, C ≠ [] ∧ ∀ v ∈ C, v ∈ r0) ∧
          (∀ v, (∃ i : Fin (step init pt).length, v ∈ (step init pt)[i.1]'i.2) ↔
            v = pt ∨ ∃ i : Fin init.length, v ∈ init[i.1]'i.2) ∧
          (∀ (i : Fin (step init pt).length) (v : Fin n), v ∈ (step init pt)[i.1]'i.2 →
            ∀ h ∈ ((step init pt)[i.1]'i.2).head?,
              ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ k : Fin a₀, eF (coordsA v k) = c * eF (coordsA h k)) ∧
          (∀ (i₁ i₂ : Fin (step init pt).length), i₁ ≠ i₂ →
            ∀ h₁ ∈ ((step init pt)[i₁.1]'i₁.2).head?, ∀ h₂ ∈ ((step init pt)[i₂.1]'i₂.2).head?,
              ¬ ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ k : Fin a₀, eF (coordsA h₂ k) = c * eF (coordsA h₁ k)) := by
        by_cases hlt : idx < init.length
        · have hstep_eq : step init pt = init.modify idx (pt :: ·) := by dsimp only [step]; exact if_pos hlt
          rw [hstep_eq]
          have hlen_m : (init.modify idx (pt :: ·)).length = init.length := by simp
          have hidx_ok := List.findIdx_lt_length.1 hlt
          have hpred_idx : (match (init[idx]'hlt).head? with | none => false | some h => rel (coordsA h) (coordsA pt)) = true :=
            List.findIdx_getElem (w := hlt)
          obtain ⟨hd0, tl0, hinit_idx⟩ := List.exists_cons_of_ne_nil (h1 _ (List.getElem_mem hlt)).1
          have hhd0_r0 : hd0 ∈ r0 := (h1 _ (List.getElem_mem hlt)).2 hd0 (by simp [hinit_idx])
          rw [hinit_idx] at hpred_idx
          obtain ⟨c_pt, hc_pt_nz, hpt_hd0⟩ := (hrel_iff hd0 pt hhd0_r0 hpt_r0).1 hpred_idx
          have hget_m : ∀ (i : ℕ) (hi : i < init.length),
              (init.modify idx (pt :: ·))[i]'(hlen_m.symm ▸ hi) =
                if i = idx then pt :: init[i]'hi else init[i]'hi := by
            have hgen : ∀ (l : List (List (Fin n))) (k i : ℕ) (hi : i < l.length) (hm : i < (l.modify k (pt :: ·)).length),
                (l.modify k (pt :: ·))[i]'hm = if i = k then pt :: l[i]'hi else l[i]'hi := by
              intro l; induction l with
              | nil => intro k i hi; cases hi
              | cons a tl ih =>
                intro k i hi hm
                cases k with
                | zero =>
                  cases i with
                  | zero => simp
                  | succ i' => simp
                | succ k' =>
                  cases i with
                  | zero => simp
                  | succ i' =>
                    change (a :: tl.modify k' (pt :: ·))[i' + 1]'_ = _
                    simp only [List.getElem_cons_succ, Nat.succ.injEq]
                    exact ih k' i' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hm)
            exact fun i hi => hgen init idx i hi (hlen_m.symm ▸ hi)
          refine ⟨fun C hC => ?_, fun v => ?_, fun i v hv h hh => ?_, fun i₁ i₂ hne h₁ hh₁ h₂ hh₂ => ?_⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hC
            have hj' : j < init.length := hlen_m ▸ hj
            rw [hget_m j hj']
            split_ifs
            · exact ⟨List.cons_ne_nil _ _, fun u hu => by
                rcases List.mem_cons.1 hu with rfl | hu'
                · exact hpt_r0
                · exact (h1 _ (List.getElem_mem hj')).2 u hu'⟩
            · exact h1 _ (List.getElem_mem hj')
          · constructor
            · rintro ⟨i, hi⟩
              have hi' : i.1 < init.length := hlen_m ▸ i.2
              rw [hget_m i.1 hi'] at hi
              split_ifs at hi
              · rcases List.mem_cons.1 hi with rfl | hv'
                · exact Or.inl rfl
                · exact Or.inr ⟨⟨i.1, hi'⟩, hv'⟩
              · exact Or.inr ⟨⟨i.1, hi'⟩, hi⟩
            · rintro (rfl | ⟨i, hi⟩)
              · refine ⟨⟨idx, hlen_m.symm ▸ hlt⟩, ?_⟩
                rw [hget_m idx hlt, if_pos rfl]; exact List.mem_cons_self
              · refine ⟨⟨i.1, hlen_m.symm ▸ i.2⟩, ?_⟩
                rw [hget_m i.1 i.2]
                split_ifs
                · exact List.mem_cons_of_mem _ hi
                · exact hi
          · have hi' : i.1 < init.length := hlen_m ▸ i.2
            rw [hget_m i.1 hi'] at hv hh
            split_ifs at hv hh with hieq
            · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hh; subst hh
              rcases List.mem_cons.1 hv with rfl | hv'
              · exact ⟨1, one_ne_zero, fun k => by simp⟩
              · have hhd0_mem : hd0 ∈ (init[i.1]'hi').head? := by simp [hieq, hinit_idx]
                obtain ⟨cv, hcv_nz, hcv⟩ := h2 ⟨i.1, hi'⟩ v hv' hd0 hhd0_mem
                refine ⟨cv * c_pt⁻¹, mul_ne_zero hcv_nz (inv_ne_zero hc_pt_nz), fun k => ?_⟩
                rw [hcv k, hpt_hd0 k]; field_simp [hc_pt_nz]
            · exact h2 ⟨i.1, hi'⟩ v hv h hh
          · have hi₁ : i₁.1 < init.length := hlen_m ▸ i₁.2
            have hi₂ : i₂.1 < init.length := hlen_m ▸ i₂.2
            have hne' : (⟨i₁.1, hi₁⟩ : Fin init.length) ≠ ⟨i₂.1, hi₂⟩ := fun he => hne (Fin.ext (Fin.mk.inj he))
            rw [hget_m i₁.1 hi₁] at hh₁; rw [hget_m i₂.1 hi₂] at hh₂
            by_cases he1 : i₁.1 = idx <;> by_cases he2 : i₂.1 = idx
            · exact absurd (Fin.ext (he1.trans he2.symm)) hne
            · simp only [he1, he2, ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₁ hh₂; subst hh₁
              rintro ⟨c, hc0, hce⟩
              have hhd0_mem : hd0 ∈ (init[i₁.1]'hi₁).head? := by simp [he1, hinit_idx]
              exact h3 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hne' hd0 hhd0_mem h₂ hh₂
                ⟨c * c_pt, mul_ne_zero hc0 hc_pt_nz, fun k => by rw [hce k, hpt_hd0 k]; ring⟩
            · simp only [he1, he2, ↓reduceIte, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₁ hh₂; subst hh₂
              rintro ⟨c, hc0, hce⟩
              have hhd0_mem : hd0 ∈ (init[i₂.1]'hi₂).head? := by simp [he2, hinit_idx]
              exact h3 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hne' h₁ hh₁ hd0 hhd0_mem
                ⟨c_pt⁻¹ * c, mul_ne_zero (inv_ne_zero hc_pt_nz) hc0, fun k => by
                  have h1 := hce k; rw [hpt_hd0 k] at h1; field_simp [hc_pt_nz]; linear_combination h1⟩
            · simp only [he1, he2, ↓reduceIte] at hh₁ hh₂
              exact h3 ⟨i₁.1, hi₁⟩ ⟨i₂.1, hi₂⟩ hne' h₁ hh₁ h₂ hh₂
        · have hstep_eq : step init pt = init ++ [[pt]] := by dsimp only [step]; exact if_neg hlt
          rw [hstep_eq]
          have hnone_rel : ∀ (i : Fin init.length) (h : Fin n), h ∈ (init[i.1]'i.2).head? →
              ¬ ∃ c : GaloisField p dQ, c ≠ 0 ∧ ∀ k : Fin a₀, eF (coordsA pt k) = c * eF (coordsA h k) := by
            intro i h hh hrel_ex
            have hfalse := List.findIdx_eq_length.1 (le_antisymm (List.findIdx_le_length) (not_lt.1 hlt))
              (init[i.1]'i.2) (List.getElem_mem i.2)
            rw [Option.mem_def] at hh; rw [hh] at hfalse
            have hh_r0 : h ∈ r0 := (h1 _ (List.getElem_mem i.2)).2 h (List.mem_of_head? hh)
            have ht := (hrel_iff h pt hh_r0 hpt_r0).2 hrel_ex
            simp [ht] at hfalse
          refine ⟨fun C hC => ?_, fun v => ?_, fun i v hv h hh => ?_, fun i₁ i₂ hne h₁ hh₁ h₂ hh₂ => ?_⟩
          · rcases List.mem_append.1 hC with hC1 | hC2
            · exact h1 C hC1
            · rcases List.mem_singleton.1 hC2 with rfl
              exact ⟨List.cons_ne_nil _ _, fun u hu => by rcases List.mem_singleton.1 hu with rfl; exact hpt_r0⟩
          · constructor
            · rintro ⟨i, hi⟩
              by_cases hilt : i.1 < init.length
              · rw [List.getElem_append_left hilt] at hi; exact Or.inr ⟨⟨i.1, hilt⟩, hi⟩
              · have hieq : i.1 = init.length := by have hi2 : i.1 < init.length + 1 := (by simpa using i.2); omega
                rw [List.getElem_append_right (by omega)] at hi
                simp only [hieq, Nat.sub_self, List.getElem_singleton, List.mem_singleton] at hi
                exact Or.inl hi
            · rintro (rfl | ⟨i, hi⟩)
              · refine ⟨⟨init.length, by simp⟩, ?_⟩
                rw [List.getElem_append_right le_rfl]; simp
              · refine ⟨⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩, ?_⟩
                rw [List.getElem_append_left i.2]; exact hi
          · by_cases hilt : i.1 < init.length
            · rw [List.getElem_append_left hilt] at hv hh; exact h2 ⟨i.1, hilt⟩ v hv h hh
            · have hieq : i.1 = init.length := by have hi2 : i.1 < init.length + 1 := (by simpa using i.2); omega
              rw [List.getElem_append_right (by omega)] at hv hh
              simp only [hieq, Nat.sub_self, List.getElem_singleton, List.mem_singleton, List.head?_cons,
                Option.mem_def, Option.some.injEq] at hv hh
              subst hv; subst hh; exact ⟨1, one_ne_zero, fun k => by simp⟩
          · by_cases h1lt : i₁.1 < init.length <;> by_cases h2lt : i₂.1 < init.length
            · rw [List.getElem_append_left h1lt] at hh₁; rw [List.getElem_append_left h2lt] at hh₂
              exact h3 ⟨i₁.1, h1lt⟩ ⟨i₂.1, h2lt⟩ (fun he => hne (Fin.ext (Fin.mk.inj he))) h₁ hh₁ h₂ hh₂
            · have h2eq : i₂.1 = init.length := by have hi2 : i₂.1 < init.length + 1 := (by simpa using i₂.2); omega
              rw [List.getElem_append_left h1lt] at hh₁; rw [List.getElem_append_right (by omega)] at hh₂
              simp only [h2eq, Nat.sub_self, List.getElem_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₂
              subst hh₂; exact hnone_rel ⟨i₁.1, h1lt⟩ h₁ hh₁
            · have h1eq : i₁.1 = init.length := by have hi1 : i₁.1 < init.length + 1 := (by simpa using i₁.2); omega
              rw [List.getElem_append_right (by omega)] at hh₁; rw [List.getElem_append_left h2lt] at hh₂
              simp only [h1eq, Nat.sub_self, List.getElem_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at hh₁
              subst hh₁
              rintro ⟨c, hc0, hce⟩
              exact hnone_rel ⟨i₂.1, h2lt⟩ h₂ hh₂ ⟨c⁻¹, inv_ne_zero hc0, fun k => by
                have := hce k; field_simp [hc0]; linear_combination -this⟩
            · have h1eq : i₁.1 = init.length := by have hi1 : i₁.1 < init.length + 1 := (by simpa using i₁.2); omega
              have h2eq : i₂.1 = init.length := by have hi2 : i₂.1 < init.length + 1 := (by simpa using i₂.2); omega
              exact absurd (Fin.ext (h1eq.trans h2eq.symm)) hne
      have hrec := ih (step init pt) (fun v hv => hl v (List.mem_cons_of_mem _ hv))
        hstep_inv.1 hstep_inv.2.2.1 hstep_inv.2.2.2
      refine ⟨hrec.1, fun v => ?_, hrec.2.2.1, hrec.2.2.2⟩
      rw [hrec.2.1 v, hstep_inv.2.1 v, List.mem_cons]; tauto
  have hres := hfold_inv r0 [] (fun _ h => h) (fun _ h => by cases h)
    (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  refine ⟨hres.1, fun v hv => ?_, hres.2.2.1, hres.2.2.2⟩
  obtain ⟨idx, hidx⟩ := (hres.2.1 v).2 (Or.inl hv)
  refine ⟨idx, hidx, fun idx' hidx' => ?_⟩
  by_contra hne
  obtain ⟨h1, t1, ht1⟩ := List.exists_cons_of_ne_nil (hres.1 _ (List.getElem_mem idx'.2)).1
  have ht1' : (r0.foldl step [])[idx'.1]'idx'.2 = h1 :: t1 := ht1
  have hh1 : h1 ∈ ((r0.foldl step [])[idx'.1]'idx'.2).head? := by rw [ht1']; rfl
  obtain ⟨h2, t2, ht2⟩ := List.exists_cons_of_ne_nil (hres.1 _ (List.getElem_mem idx.2)).1
  have ht2' : (r0.foldl step [])[idx.1]'idx.2 = h2 :: t2 := ht2
  have hh2 : h2 ∈ ((r0.foldl step [])[idx.1]'idx.2).head? := by rw [ht2']; rfl
  obtain ⟨c1, hc1, h1v⟩ := hres.2.2.1 idx' v hidx' h1 hh1
  obtain ⟨c2, hc2, h2v⟩ := hres.2.2.1 idx v hidx h2 hh2
  exact hres.2.2.2 idx' idx hne h1 hh1 h2 hh2 ⟨c1 * c2⁻¹, mul_ne_zero hc1 (inv_ne_zero hc2), fun k => by
    have ha := h1v k; have hb := h2v k; field_simp [hc2]; rw [mul_comm, ← hb, ha]⟩

/-! ### Section 2: `c2BuildProjBlocksAux` and `c2CheckG0PrimOnProj` soundness -/

/-- Soundness of `c2BuildProjBlocksAux`: produces a valid `IsTupleBlockSystem` on `O_orb` and
a `G₀`-equivariant `fibArr` partition of `n0`. -/
lemma c2BuildProjBlocksAux_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (F : C2FQFieldData p dQ)
    {vecIdx : Fin f.natDegree → Fin e → ZMod p}
    {idxVec : (Fin e → ZMod p) → Fin f.natDegree}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {src0 : Fin f.natDegree} (hsrc0_zero : vecIdx src0 = 0)
    (hAGL : ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    {n0 : List (Fin f.natDegree)}
    (hn0_nd : n0.Nodup) (hn0_nz : src0 ∉ n0)
    (hn0_inv : ∀ g : GalLab f ℓ, ∀ d : Fin f.natDegree,
      d ∈ n0 ↔ idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d)) ∈ n0)
    {coordsA : Fin f.natDegree → Fin a₀ → Fin dQ → ZMod p}
    {toTensor : Fin f.natDegree → Fin a₀ → Fin b → Fin dQ → ZMod p}
    {useSmall : Bool} {ptsA : List (List (Fin f.natDegree))}
    {orbO : List (Fin 2 ↪ Fin f.natDegree)} {parts : List (List (Fin 2 ↪ Fin f.natDegree))}
    {fibArr : Array (Option ℕ)}
    (haux : c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA =
      some (orbO, parts, fibArr)) :
    parts.length = ptsA.length ∧
    IsTupleBlockSystem orbO parts (GalLab f ℓ) ∧
    (∀ d ∈ n0, ∃ idx : Fin parts.length, fibArr.getD d.1 none = some idx.1) ∧
    (∀ (d : Fin f.natDegree) (idx : ℕ), fibArr.getD d.1 none = some idx → d ∈ n0 ∧ idx < parts.length) ∧
    (∀ (g : GalLab f ℓ) (d : Fin f.natDegree) (i j : Fin parts.length),
      d ∈ n0 → fibArr.getD d.1 none = some i.1 →
      fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d))).1 none = some j.1 →
      ∀ ω : Fin 2 ↪ Fin f.natDegree,
        ω ∈ parts.get j ↔ ∃ ω₀ ∈ parts.get i, ω = ω₀.trans g.1.toEmbedding) ∧
    (useSmall = false → ∀ (d : Fin f.natDegree) (idx : Fin ptsA.length),
      fibArr.getD d.1 none = some idx.1 ↔
        d ∈ n0 ∧ ∃ m0 : Fin b,
          ((List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (toTensor d i m))) = some m0 ∧
          (c2FQRref F 2 ((List.finRange a₀).map fun i j =>
            if j.1 == 0 then coordsA ((ptsA[idx.1]'idx.2).headD src0) i else toTensor d i m0)).1 == 1) := by
  obtain ⟨_, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  rw [← horb3] at horb3_spec
  let fibers := c2BPA_fibers F f₀ src0 n0 coordsA toTensor useSmall ptsA
  let fibArr0 := c2BPA_fibArr fibers
  let okPart0 := c2BPA_okPart n0 fibers fibArr0
  let okOrb30 := c2BPA_okOrb3 vecIdx idxVec orb3 fibArr0
  let parts0 := c2BPA_parts vecIdx idxVec fibers
  rw [c2BuildProjBlocksAux_eq F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA] at haux
  by_cases hbad1 : ((fibers.map List.length).sum != n0.length || fibers.any (·.isEmpty)) = true
  · rw [if_pos hbad1] at haux; cases haux
  rw [if_neg hbad1] at haux
  by_cases hbad2 : (!okPart0 || !okOrb30) = true
  · rw [if_pos hbad2] at haux; cases haux
  rw [if_neg hbad2] at haux
  classical
  simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff, List.any_eq_true, not_exists, not_and] at hbad1
  rcases hbad1 with ⟨hsum_len, hfib_ne⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hbad2
  rcases hbad2 with ⟨hokPart, hokOrb3⟩
  simp only [okPart0, c2BPA_okPart, Bool.and_eq_true, List.all_eq_true] at hokPart
  rcases hokPart with ⟨hn0_some, hfib_tag⟩
  have hp1 := Prod.mk.inj (Option.some.inj haux)
  have horbO_eq : parts0.flatten = orbO := hp1.1
  have hparts_eq : parts0 = parts := (Prod.mk.inj hp1.2).1
  have hfibArr_eq : fibArr0 = fibArr := (Prod.mk.inj hp1.2).2
  have hparts_len : parts.length = ptsA.length := by rw [← hparts_eq]; simp [parts0, c2BPA_parts, fibers, c2BPA_fibers]
  have hfib_len : fibers.length = ptsA.length := by simp [fibers, c2BPA_fibers]
  -- Every `fib ∈ fibers` is a `filter` of `n0`, hence `Nodup` and `⊆ n0`
  have hfib_sub : ∀ (idx : ℕ) (hidx : idx < fibers.length) (d : Fin f.natDegree),
      d ∈ fibers[idx]'hidx → d ∈ n0 := fun idx hidx d hd => by
    simp only [fibers, c2BPA_fibers, List.getElem_map] at hd; exact (List.mem_filter.1 hd).1
  have hfib_nd : ∀ (idx : ℕ) (hidx : idx < fibers.length), (fibers[idx]'hidx).Nodup := fun idx hidx => by
    simp only [fibers, c2BPA_fibers, List.getElem_map]; exact hn0_nd.filter _
  -- `fibArr` tags every `d ∈ fibers[idx]` with `some idx`, and ONLY elements of `⋃ fibers` have `isSome`!
  have hfib_tag' : ∀ (idx : ℕ) (hidx : idx < fibers.length) (d : Fin f.natDegree),
      d ∈ fibers[idx]'hidx → fibArr.getD d.1 none = some idx := fun idx hidx d hd => by
    rw [← hfibArr_eq]
    have h1 := hfib_tag (idx, fibers[idx]'hidx) (List.mem_mapIdx.2 ⟨idx, hidx, rfl⟩)
    exact beq_iff_eq.1 (h1 d hd)
  have hfib_disj : ∀ (i j : ℕ) (hi : i < fibers.length) (hj : j < fibers.length),
      i ≠ j → ∀ d, d ∈ fibers[i]'hi → d ∈ fibers[j]'hj → False := fun i j hi hj hij d hdi hdj => by
    have h1 := hfib_tag' i hi d hdi; have h2 := hfib_tag' j hj d hdj
    exact hij (Option.some.inj (h1.symm.trans h2))
  -- Track `fibArr` values: every `some idx` in `fibArr` comes from some `d ∈ fibers[idx]` (with `idx < fibers.length`)!
  have hfibArr_spec : ∀ (d : Fin f.natDegree) (idx : ℕ), fibArr.getD d.1 none = some idx →
      ∃ hidx : idx < fibers.length, d ∈ fibers[idx]'hidx := by
    have hgetD : ∀ {α : Type} (a : Array α) (i : ℕ) (d : α) (hi : i < a.size), a.getD i d = a[i]'hi :=
      fun a i d hi => by unfold Array.getD; rw [dif_pos hi]; rfl
    have hinner : ∀ (l : List (Fin f.natDegree)) (idx : ℕ) (arr : Array (Option ℕ)), arr.size = f.natDegree →
        (l.foldl (fun (a : Array (Option ℕ)) d => a.set! d.1 (some idx)) arr).size = f.natDegree ∧
        ∀ (d : Fin f.natDegree) (k : ℕ),
          (l.foldl (fun (a : Array (Option ℕ)) x => a.set! x.1 (some idx)) arr).getD d.1 none = some k →
          (d ∈ l ∧ k = idx) ∨ arr.getD d.1 none = some k := by
      intro l idx; induction l with
      | nil => intro arr hsz; exact ⟨hsz, fun _ _ h => Or.inr h⟩
      | cons a tl ihl =>
        intro arr hsz; rw [List.foldl_cons]
        have ha_lt : a.1 < arr.size := hsz.symm ▸ a.2
        have hrec := ihl (arr.set! a.1 (some idx)) (by simp [hsz])
        refine ⟨hrec.1, fun d k hk => ?_⟩
        rcases hrec.2 d k hk with ⟨hdtl, rfl⟩ | hset
        · exact Or.inl ⟨List.mem_cons_of_mem _ hdtl, rfl⟩
        · have hd_lt : d.1 < arr.size := hsz.symm ▸ d.2
          rw [hgetD _ d.1 none (by simp [hd_lt])] at hset
          rw [hgetD arr d.1 none hd_lt]
          simp only [Array.set!, Array.setIfInBounds, ha_lt, ↓reduceDIte] at hset
          by_cases hda : d = a
          · subst hda; simp at hset; exact Or.inl ⟨List.mem_cons_self, hset.symm⟩
          · have hne : a.1 ≠ d.1 := fun h => hda (Fin.ext h.symm)
            rw [Array.getElem_set_ne ha_lt hd_lt hne] at hset
            exact Or.inr hset
    have houter : ∀ (l : List (ℕ × List (Fin f.natDegree))) (arr : Array (Option ℕ)), arr.size = f.natDegree →
        (l.foldl (fun a pr => pr.2.foldl (fun a' d => a'.set! d.1 (some pr.1)) a) arr).size = f.natDegree ∧
        ∀ (d : Fin f.natDegree) (k : ℕ),
          (l.foldl (fun a pr => pr.2.foldl (fun a' d => a'.set! d.1 (some pr.1)) a) arr).getD d.1 none = some k →
          (∃ fib, (k, fib) ∈ l ∧ d ∈ fib) ∨ arr.getD d.1 none = some k := by
      intro l; induction l with
      | nil => intro arr hsz; exact ⟨hsz, fun _ _ h => Or.inr h⟩
      | cons pr tl iht =>
        intro arr hsz; rw [List.foldl_cons]
        have hin := hinner pr.2 pr.1 arr hsz
        have hrec := iht _ hin.1
        refine ⟨hrec.1, fun d k hk => ?_⟩
        rcases hrec.2 d k hk with ⟨fib, hmem, hdfib⟩ | hprev
        · exact Or.inl ⟨fib, List.mem_cons_of_mem _ hmem, hdfib⟩
        · rcases hin.2 d k hprev with ⟨hdpr, rfl⟩ | horr
          · exact Or.inl ⟨pr.2, List.mem_cons_self, hdpr⟩
          · exact Or.inr horr
    intro d idx hget
    rw [← hfibArr_eq] at hget
    dsimp only [fibArr0, c2BPA_fibArr] at hget
    have ho := (houter (fibers.mapIdx fun i fib => (i, fib)) (Array.replicate f.natDegree none) (by simp)).2 d idx hget
    rcases ho with ⟨fib, hmem, hdfib⟩ | hnone
    · obtain ⟨i, hi_lt, hpair⟩ := List.mem_mapIdx.1 hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      exact ⟨hi_lt, hdfib⟩
    · rw [hgetD _ d.1 none (by simp [d.2]), Array.getElem_replicate] at hnone; cases hnone
  have hfib_iff : ∀ (d : Fin f.natDegree) (idx : Fin fibers.length),
      d ∈ fibers[idx.1]'idx.2 ↔ fibArr.getD d.1 none = some idx.1 := fun d idx =>
    ⟨hfib_tag' idx.1 idx.2 d, fun h => by
      obtain ⟨hidx, hd⟩ := hfibArr_spec d idx.1 h; exact hd⟩
  have hn0_idx : ∀ d ∈ n0, ∃ idx : Fin fibers.length, fibArr.getD d.1 none = some idx.1 := fun d hd => by
    have hs := hn0_some d hd
    rw [hfibArr_eq] at hs
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.1 hs
    obtain ⟨hlt, _⟩ := hfibArr_spec d idx hidx
    exact ⟨⟨idx, hlt⟩, hidx⟩
  -- Helper: membership characterization of `parts.get i`
  have hmem_part : ∀ (i : Fin parts.length) (ω : Fin 2 ↪ Fin f.natDegree),
      ω ∈ parts.get i ↔
        ∃ d ∈ fibers[i.1]'(by simpa [hparts_len, hfib_len] using i.2),
          ω 1 = idxVec (vecIdx (ω 0) + vecIdx d) := by
    intro i ω
    have hi_fib : i.1 < fibers.length := by simpa [hparts_len, hfib_len] using i.2
    have hget_p : parts.get i = (List.finRange f.natDegree).flatMap fun x =>
        (fibers[i.1]'hi_fib).filterMap fun d =>
          let y := idxVec (fun k => vecIdx x k + vecIdx d k)
          if hne : x ≠ y then some ⟨![x, y], fun a1 a2 h => by fin_cases a1 <;> fin_cases a2 <;> simp_all [Ne.symm]⟩ else none := by
      have h1 : parts.get i = parts[i.1]'i.2 := rfl
      rw [h1]; subst hparts_eq; simp [parts0, c2BPA_parts, List.getElem_map]
    rw [hget_p, List.mem_flatMap]
    constructor
    · rintro ⟨x, -, hfm⟩
      obtain ⟨d, hd, hsome⟩ := List.mem_filterMap.1 hfm
      dsimp only at hsome
      split_ifs at hsome with hne
      obtain rfl := Option.some.inj hsome
      exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, hω1⟩
      refine ⟨ω 0, List.mem_finRange _, List.mem_filterMap.2 ⟨d, hd, ?_⟩⟩
      have hne : ω 0 ≠ idxVec (fun k => vecIdx (ω 0) k + vecIdx d k) := by
        rw [show (fun k => vecIdx (ω 0) k + vecIdx d k) = vecIdx (ω 0) + vecIdx d from rfl, ← hω1]
        exact fun h => by exact absurd (ω.injective h) (by decide)
      dsimp only
      rw [dif_pos hne]; congr 1
      refine Function.Embedding.ext fun a => ?_
      fin_cases a
      · rfl
      · exact hω1.symm
  -- Prove `g` preserves the fiber-equivalence relation on `n0` using `hokOrb3`!
  have hfib_pres : ∀ (g : GalLab f ℓ) (d₁ d₂ : Fin f.natDegree), d₁ ∈ n0 → d₂ ∈ n0 →
      (fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₁))).1 none =
       fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₂))).1 none ↔
       fibArr.getD d₁.1 none = fibArr.getD d₂.1 none) := by
    have hfwd : ∀ (g : GalLab f ℓ) (d₁ d₂ : Fin f.natDegree), d₁ ∈ n0 → d₂ ∈ n0 →
        fibArr.getD d₁.1 none = fibArr.getD d₂.1 none →
        fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₁))).1 none =
          fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₂))).1 none := by
      intro g d₁ d₂ hd₁ hd₂ heq
      by_cases h12 : d₁ = d₂
      · subst h12; rfl
      · have hne1 : src0 ≠ d₁ := fun h => hn0_nz (h ▸ hd₁)
        have hne2 : src0 ≠ d₂ := fun h => hn0_nz (h ▸ hd₂)
        have hinj3 : Function.Injective ![src0, d₁, d₂] := fun a b hab => by
          fin_cases a <;> fin_cases b
          · rfl
          · exact absurd hab hne1
          · exact absurd hab hne2
          · exact absurd hab.symm hne1
          · rfl
          · exact absurd hab h12
          · exact absurd hab.symm hne2
          · exact absurd hab.symm h12
          · rfl
        let tr0 : Fin 3 ↪ Fin f.natDegree := ⟨![src0, d₁, d₂], hinj3⟩
        have htr0_0 : tr0 0 = src0 := rfl
        have htr0_1 : tr0 1 = d₁ := rfl
        have htr0_2 : tr0 2 = d₂ := rfl
        obtain ⟨B, hB, htr0, htr1⟩ := (horb3_spec tr0 (tr0.trans g.1.toEmbedding)).2 ⟨g.1, g.2, rfl⟩
        obtain ⟨idx, hidx⟩ := hn0_idx d₁ hd₁
        have hidx2 : fibArr.getD d₂.1 none = some idx.1 := heq.symm.trans hidx
        -- Extract constancy on `B` from `hokOrb3`
        obtain ⟨hdB, tlB, hBeq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem htr0)
        have hok_fib : c2BPA_okOrb3 vecIdx idxVec orb3 fibArr = true := hfibArr_eq ▸ hokOrb3
        let fibOf (t : Fin 3 ↪ Fin f.natDegree) : Option ℕ × Option ℕ :=
          (fibArr.getD (idxVec (fun k => vecIdx (t 1) k - vecIdx (t 0) k)).1 none,
           fibArr.getD (idxVec (fun k => vecIdx (t 2) k - vecIdx (t 0) k)).1 none)
        have htr0_fib : fibOf tr0 = (some idx.1, some idx.1) := by
          simp only [fibOf, htr0_0, htr0_1, htr0_2, hsrc0_zero, Pi.zero_apply, sub_zero]
          change (fibArr.getD (idxVec (vecIdx d₁)).1 none, fibArr.getD (idxVec (vecIdx d₂)).1 none) = _
          rw [hvi, hvi, hidx, hidx2]
        have htr1_fib : fibOf (tr0.trans g.1.toEmbedding) =
            (fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₁))).1 none,
             fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₂))).1 none) := by
          have hd1' : (fun k => vecIdx (g.1 d₁) k - vecIdx (g.1 src0) k) = c2LinPartHom hvi hiv hAGL g (vecIdx d₁) := by
            have := c2LinPartHom_diff hvi hiv hAGL g src0 d₁
            rw [hsrc0_zero, sub_zero] at this; exact this.symm
          have hd2' : (fun k => vecIdx (g.1 d₂) k - vecIdx (g.1 src0) k) = c2LinPartHom hvi hiv hAGL g (vecIdx d₂) := by
            have := c2LinPartHom_diff hvi hiv hAGL g src0 d₂
            rw [hsrc0_zero, sub_zero] at this; exact this.symm
          simp only [fibOf, Function.Embedding.trans_apply, Equiv.coe_toEmbedding, htr0_0, htr0_1, htr0_2]
          rw [hd1', hd2']
        cases hhd_fib : fibOf hdB with
        | mk o1 o2 =>
          cases o1 with
          | none =>
            have h0 := c2BPA_okOrb3_mem_none vecIdx idxVec orb3 fibArr hok_fib hB hBeq hhd_fib (Or.inl rfl) tr0 htr0
            change (fibOf tr0).1.isNone || (fibOf tr0).2.isNone = true at h0
            rw [htr0_fib] at h0; simp at h0
          | some j1 =>
            cases o2 with
            | none =>
              have h0 := c2BPA_okOrb3_mem_none vecIdx idxVec orb3 fibArr hok_fib hB hBeq hhd_fib (Or.inr rfl) tr0 htr0
              change (fibOf tr0).1.isNone || (fibOf tr0).2.isNone = true at h0
              rw [htr0_fib] at h0; simp at h0
            | some j2 =>
              have hBall := c2BPA_okOrb3_mem_some vecIdx idxVec orb3 fibArr hok_fib hB hBeq hhd_fib
              have h0 : (match fibOf tr0 with | (some a, some b) => a == b | _ => false) = (j1 == j2) := hBall tr0 htr0
              have h1 : (match fibOf (tr0.trans g.1.toEmbedding) with | (some a, some b) => a == b | _ => false) = (j1 == j2) :=
                hBall (tr0.trans g.1.toEmbedding) htr1
              have hj12 : (j1 == j2) = true := by simpa [htr0_fib] using h0.symm
              rw [hj12] at h1
              obtain ⟨k1, hk1⟩ := hn0_idx _ ((hn0_inv g d₁).1 hd₁)
              obtain ⟨k2, hk2⟩ := hn0_idx _ ((hn0_inv g d₂).1 hd₂)
              have h1' : (k1.1 == k2.1) = true := by simpa [htr1_fib, hk1, hk2] using h1
              rw [hk1, hk2, beq_iff_eq.1 h1']
    intro g d₁ d₂ hd₁ hd₂
    refine ⟨fun h => ?_, hfwd g d₁ d₂ hd₁ hd₂⟩
    have hback := hfwd g⁻¹ _ _ ((hn0_inv g d₁).1 hd₁) ((hn0_inv g d₂).1 hd₂) h
    have hinv1 : idxVec (c2LinPartHom hvi hiv hAGL g⁻¹ (vecIdx (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₁))))) = d₁ := by
      rw [hiv, ← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply, hvi]
    have hinv2 : idxVec (c2LinPartHom hvi hiv hAGL g⁻¹ (vecIdx (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₂))))) = d₂ := by
      rw [hiv, ← Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Perm.one_apply, hvi]
    rwa [hinv1, hinv2] at hback
  -- Prove the block-preservation property of `parts` for every `g : GalLab f ℓ`
  have hpart_action : ∀ (g : GalLab f ℓ) (d : Fin f.natDegree) (i j : Fin parts.length),
      d ∈ n0 → fibArr.getD d.1 none = some i.1 →
      fibArr.getD (idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d))).1 none = some j.1 →
      ∀ ω : Fin 2 ↪ Fin f.natDegree,
        ω ∈ parts.get j ↔ ∃ ω₀ ∈ parts.get i, ω = ω₀.trans g.1.toEmbedding := by
    intro g d i j hd hi hj ω
    have hi_f : i.1 < fibers.length := by simpa [hparts_len, hfib_len] using i.2
    have hj_f : j.1 < fibers.length := by simpa [hparts_len, hfib_len] using j.2
    rw [hmem_part j ω]
    constructor
    · rintro ⟨d', hd', hω1⟩
      have hd'_n0 : d' ∈ n0 := hfib_sub j.1 hj_f d' hd'
      let d₀ := idxVec (c2LinPartHom hvi hiv hAGL g⁻¹ (vecIdx d'))
      have hd₀_n0 : d₀ ∈ n0 := (hn0_inv g⁻¹ d').1 hd'_n0
      have hgd₀ : idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₀)) = d' := by
        simp only [d₀, hiv, ← Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Perm.one_apply, hvi]
      have hd₀_fib : d₀ ∈ fibers[i.1]'hi_f := by
        rw [hfib_iff d₀ ⟨i.1, hi_f⟩, ← hi]
        refine (hfib_pres g d₀ d hd₀_n0 hd).1 ?_
        rw [hgd₀, hj, hfib_tag' j.1 hj_f d' hd']
      refine ⟨ω.trans g.1⁻¹.toEmbedding, (hmem_part i _).2 ⟨d₀, hd₀_fib, ?_⟩, ?_⟩
      · have hdiff := c2LinPartHom_diff hvi hiv hAGL g⁻¹ (ω 0) (ω 1)
        have hdiff' : vecIdx ((g⁻¹).1 (ω 1)) - vecIdx ((g⁻¹).1 (ω 0)) = c2LinPartHom hvi hiv hAGL g⁻¹ (vecIdx d') := by
          rw [← hdiff, hω1, hiv, add_sub_cancel_left]
        have h1 : vecIdx (g.1⁻¹ (ω 1)) = vecIdx (g.1⁻¹ (ω 0)) + vecIdx d₀ := by
          simp only [d₀, hiv]; exact eq_add_of_sub_eq' hdiff'
        have h2 := congrArg idxVec h1; simpa [hvi] using h2
      · ext a; simp
    · rintro ⟨ω₀, hω₀, rfl⟩
      obtain ⟨d₀, hd₀, hω₀1⟩ := (hmem_part i ω₀).1 hω₀
      have hd₀_n0 : d₀ ∈ n0 := hfib_sub i.1 hi_f d₀ hd₀
      let d' := idxVec (c2LinPartHom hvi hiv hAGL g (vecIdx d₀))
      have hd'_fib : d' ∈ fibers[j.1]'hj_f := by
        rw [hfib_iff d' ⟨j.1, hj_f⟩, ← hj]
        exact (hfib_pres g d₀ d hd₀_n0 hd).2 ((hfib_tag' i.1 hi_f d₀ hd₀).trans hi.symm)
      refine ⟨d', hd'_fib, ?_⟩
      have hdiff := c2LinPartHom_diff hvi hiv hAGL g (ω₀ 0) (ω₀ 1)
      have hdiff' : vecIdx (g.1 (ω₀ 1)) - vecIdx (g.1 (ω₀ 0)) = c2LinPartHom hvi hiv hAGL g (vecIdx d₀) := by
        rw [← hdiff, hω₀1, hiv, add_sub_cancel_left]
      have h1 : vecIdx (g.1 (ω₀ 1)) = vecIdx (g.1 (ω₀ 0)) + vecIdx d' := by
        simp only [d', hiv]; exact eq_add_of_sub_eq' hdiff'
      have h2 := congrArg idxVec h1; simpa [hvi] using h2
  -- Assemble `IsTupleBlockSystem orbO parts (GalLab f ℓ)`
  have hsys : IsTupleBlockSystem orbO parts (GalLab f ℓ) := by
    refine ⟨fun B hB => ?_, fun B hB => ?_, fun B hB ω hω => by
        rw [← horbO_eq]; exact List.mem_flatten.2 ⟨B, hparts_eq ▸ hB, hω⟩,
      fun i j hij ω hi hj => ?_, fun π hπ i => ?_⟩
    · rw [← hparts_eq] at hB; dsimp only [parts0, c2BPA_parts] at hB
      rcases List.mem_map.1 hB with ⟨fib, hfib, rfl⟩
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil fib (by intro he; exact hfib_ne fib hfib (by simp [he]))
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hfib
      have hd_n0 : d ∈ n0 := hfib_sub idx hidx d hd
      have hne0 : src0 ≠ d := fun h => hn0_nz (h ▸ hd_n0)
      have hne_y : src0 ≠ idxVec (fun k => vecIdx src0 k + vecIdx d k) := by
        rw [show (fun k => vecIdx src0 k + vecIdx d k) = vecIdx d from by funext k; simp [hsrc0_zero], hvi]
        exact hne0
      let ω0 : Fin 2 ↪ Fin f.natDegree := ⟨![src0, idxVec (fun k => vecIdx src0 k + vecIdx d k)],
        fun a1 a2 h => by
          fin_cases a1 <;> fin_cases a2
          · rfl
          · exact absurd h hne_y
          · exact absurd h.symm hne_y
          · rfl⟩
      exact List.ne_nil_of_mem (a := ω0) (List.mem_flatMap.2 ⟨src0, List.mem_finRange _,
        List.mem_filterMap.2 ⟨d, hd, by rw [dif_pos hne_y]⟩⟩)
    · rw [← hparts_eq] at hB; dsimp only [parts0, c2BPA_parts] at hB
      rcases List.mem_map.1 hB with ⟨fib, hfib, rfl⟩
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hfib
      refine List.nodup_flatMap.2 ⟨fun x _ => ?_,
        (List.nodup_finRange f.natDegree).pairwise_of_forall_ne fun x₁ _ x₂ _ hne =>
          List.disjoint_iff_ne.2 fun ω₁ h₁ ω₂ h₂ heq => by
            obtain ⟨_, _, hs₁⟩ := List.mem_filterMap.1 h₁; split_ifs at hs₁
            obtain rfl := Option.some.inj hs₁
            obtain ⟨_, _, hs₂⟩ := List.mem_filterMap.1 h₂; split_ifs at hs₂
            obtain rfl := Option.some.inj hs₂
            exact hne (congrArg (fun e : Fin 2 ↪ Fin f.natDegree => e 0) heq)⟩
      refine List.Nodup.filterMap (fun d₁ d₂ ω h₁ h₂ => ?_) (hfib_nd idx hidx)
      by_cases hne1 : x ≠ idxVec (fun k => vecIdx x k + vecIdx d₁ k)
      · by_cases hne2 : x ≠ idxVec (fun k => vecIdx x k + vecIdx d₂ k)
        · rw [dif_pos hne1] at h₁; rw [dif_pos hne2] at h₂
          have heq := (Option.some.inj h₁).trans (Option.some.inj h₂).symm
          have h1 : vecIdx (idxVec (fun k => vecIdx x k + vecIdx d₁ k)) =
              vecIdx (idxVec (fun k => vecIdx x k + vecIdx d₂ k)) :=
            congrArg (fun e : Fin 2 ↪ Fin f.natDegree => vecIdx (e 1)) heq
          rw [hiv, hiv] at h1
          have h2 : vecIdx d₁ = vecIdx d₂ := funext fun k => add_left_cancel (congrFun h1 k)
          have h3 := congrArg idxVec h2; simpa [hvi] using h3
        · rw [dif_neg hne2] at h₂; cases h₂
      · rw [dif_neg hne1] at h₁; cases h₁
    · obtain ⟨d₁, hd₁, h1⟩ := (hmem_part i ω).1 hi
      obtain ⟨d₂, hd₂, h2⟩ := (hmem_part j ω).1 hj
      have hdeq : d₁ = d₂ := by
        have h3 := congrArg vecIdx (h1.symm.trans h2); rw [hiv, hiv] at h3
        have h4 := congrArg idxVec (add_left_cancel h3); simpa [hvi] using h4
      subst hdeq
      exact hfib_disj i.1 j.1 (by simpa [hparts_len, hfib_len] using i.2)
        (by simpa [hparts_len, hfib_len] using j.2) (fun h => hij (Fin.ext h)) d₁ hd₁ hd₂
    · have hi_f : i.1 < fibers.length := by simpa [hparts_len, hfib_len] using i.2
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil (fibers[i.1]'hi_f) (by
        intro he; exact hfib_ne _ (List.getElem_mem hi_f) (by simp [he]))
      have hd_n0 : d ∈ n0 := hfib_sub i.1 hi_f d hd
      obtain ⟨j_f, hj_f⟩ := hn0_idx _ ((hn0_inv ⟨π, hπ⟩ d).1 hd_n0)
      let j : Fin parts.length := ⟨j_f.1, by simpa [hparts_len, hfib_len] using j_f.2⟩
      exact ⟨j, hpart_action ⟨π, hπ⟩ d i j hd_n0 (hfib_tag' i.1 hi_f d hd) hj_f⟩
  refine ⟨hparts_len, hsys,
    fun d hd => by obtain ⟨idx, hidx⟩ := hn0_idx d hd; exact ⟨⟨idx.1, by simpa [hparts_len, hfib_len] using idx.2⟩, hidx⟩,
    fun d idx hget => by
      obtain ⟨hidx, hd⟩ := hfibArr_spec d idx hget
      exact ⟨hfib_sub idx hidx d hd, by simpa [hparts_len, hfib_len] using hidx⟩,
    hpart_action,
    fun huf d idx => by
      have hidx_f : idx.1 < fibers.length := by simpa [hfib_len] using idx.2
      constructor
      · intro hget
        obtain ⟨_, hd⟩ := hfibArr_spec d idx.1 hget
        simp only [fibers, c2BPA_fibers, List.getElem_map, List.mem_filter] at hd
        rcases hd with ⟨hd_n0, hcond⟩
        refine ⟨hd_n0, ?_⟩
        cases hfind : (List.finRange b).find? fun m => (List.finRange a₀).any fun i => !(c2IsZeroQ (toTensor d i m)) with
        | none => simp [hfind] at hcond
        | some m0 =>
          refine ⟨m0, rfl, ?_⟩
          simpa [hfind, huf] using hcond
      · rintro ⟨hd_n0, m0, hfind, hrk⟩
        apply hfib_tag' idx.1 hidx_f d
        simp only [fibers, c2BPA_fibers, List.getElem_map, List.mem_filter]
        exact ⟨hd_n0, by simpa [hfind, huf] using hrk⟩⟩

/-- Higman's criterion via `c2CheckG0PrimOnProj`: if `c2CheckG0PrimOnProj = true`, the `G₀`-action
on `Fin numPts` via `fibArr` is `IsPreprimitive`. -/
lemma c2CheckG0PrimOnProj_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {src0 : Fin f.natDegree} {numPts : ℕ} {fibArr : Array (Option ℕ)}
    {orb2 : List (List (Fin 2 ↪ Fin f.natDegree))}
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb2 : orb2 = (tupleOrbBoundedP f a 2 (by decide)).run O)
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    (hfib_valid : ∀ (d : Fin f.natDegree) (idx : ℕ), fibArr.getD d.1 none = some idx → d ≠ src0 ∧ idx < numPts)
    (hfib_nonempty : ∀ i : Fin numPts, ∃ d : Fin f.natDegree, fibArr.getD d.1 none = some i.1)
    (act : MulAction.stabilizer (GalLab f ℓ) src0 →* Perm (Fin numPts))
    (hact_eq : ∀ (g : MulAction.stabilizer (GalLab f ℓ) src0) (d : Fin f.natDegree) (i : Fin numPts),
      fibArr.getD d.1 none = some i.1 → fibArr.getD (g.1.1 d).1 none = some (act g i).1)
    (hchk : c2CheckG0PrimOnProj src0 numPts fibArr orb2 orb3 = true) :
    2 ≤ numPts ∧ IsPreprimitive act.range (Fin numPts) := by
  obtain ⟨_, horb2_spec⟩ := tupleOrbBoundedP_spec hO hg 2 (by decide)
  obtain ⟨_, horb3_spec⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
  rw [← horb2] at horb2_spec; rw [← horb3] at horb3_spec
  rw [c2CheckG0PrimOnProj_eq] at hchk
  by_cases hlt2 : numPts < 2
  · rw [ite_eq_left hlt2] at hchk; cases hchk
  rw [ite_eq_right hlt2] at hchk
  have hge2 : 2 ≤ numPts := not_lt.1 hlt2
  classical
  rcases Bool.and_eq_true_iff.1 hchk with ⟨hokTrans0, hokConn0⟩
  have hokTrans := List.all_eq_true.1 hokTrans0
  have hokConn := List.all_eq_true.1 hokConn0
  -- Step 1: Pretransitivity from `okTrans`
  have htrans : ∀ i j : Fin numPts, ∃ π : act.range, π.1 i = j := by
    have hfrom0 : ∀ j : Fin numPts, ∃ g : MulAction.stabilizer (GalLab f ℓ) src0, act g ⟨0, by omega⟩ = j := by
      intro j
      obtain ⟨B, hB, hBpair⟩ := List.any_eq_true.1 (hokTrans j.1 (List.mem_range.2 j.2))
      simp only [Bool.and_eq_true, List.any_eq_true] at hBpair
      obtain ⟨t1, ht1, ht1_p⟩ := hBpair.1
      obtain ⟨t2, ht2, ht2_p⟩ := hBpair.2
      simp only [beq_iff_eq] at ht1_p ht2_p
      obtain ⟨g, hgG, hgt⟩ := (horb2_spec t1 t2).1 ⟨B, hB, ht1, ht2⟩
      have hg0 : g src0 = src0 := by
        have h0 := congrArg (fun e : Fin 2 ↪ Fin f.natDegree => e 0) hgt
        simpa [ht1_p.1, ht2_p.1] using h0
      have hg1 : g (t1 1) = t2 1 := congrArg (fun e : Fin 2 ↪ Fin f.natDegree => e 1) hgt
      let g0 : MulAction.stabilizer (GalLab f ℓ) src0 := ⟨⟨g, hgG⟩, hg0⟩
      refine ⟨g0, Fin.ext ?_⟩
      have hact := hact_eq g0 (t1 1) ⟨0, by omega⟩ ht1_p.2
      rw [show g0.1.1 (t1 1) = t2 1 from hg1, ht2_p.2] at hact
      exact (Option.some.inj hact).symm
    intro i j
    obtain ⟨g1, hg1⟩ := hfrom0 i
    obtain ⟨g2, hg2⟩ := hfrom0 j
    refine ⟨⟨act (g2 * g1⁻¹), ⟨g2 * g1⁻¹, rfl⟩⟩, ?_⟩
    change act (g2 * g1⁻¹) i = j
    rw [map_mul, map_inv, Perm.mul_apply, ← hg1]
    change act g2 ((act g1).symm (act g1 ⟨0, by omega⟩)) = j
    rw [Equiv.symm_apply_apply, hg2]
  have : MulAction.IsPretransitive act.range (Fin numPts) := ⟨htrans⟩
  -- Step 2: Higman's criterion via `hokConn`
  refine ⟨hge2, ⟨fun {S} hS => ?_⟩⟩
  have hS' := MulAction.isBlock_iff_smul_eq_or_disjoint.1 hS
  by_contra hnt
  unfold MulAction.IsTrivialBlock at hnt
  push Not at hnt
  rcases hnt with ⟨hnot_sub, hnot_univ⟩
  obtain ⟨x, hxS, y, hyS, hxy⟩ := hnot_sub
  obtain ⟨z, hzS⟩ : ∃ z : Fin numPts, z ∉ S := by
    by_contra hall; push Not at hall; exact hnot_univ (Set.eq_univ_iff_forall.2 hall)
  -- Pick representatives `dx, dy` in `fibArr` for `x, y` and locate the `orb3`-orbit `B` of `(src0, dx, dy)`
  obtain ⟨dx, hdx⟩ := hfib_nonempty x
  obtain ⟨dy, hdy⟩ := hfib_nonempty y
  have hdx_ne : dx ≠ src0 := (hfib_valid dx x.1 hdx).1
  have hdy_ne : dy ≠ src0 := (hfib_valid dy y.1 hdy).1
  have hdxy : dx ≠ dy := fun h => hxy (Fin.ext (Option.some.inj (hdx.symm.trans (h ▸ hdy))))
  have hinj3 : Function.Injective ![src0, dx, dy] := fun a b hab => by
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hab.symm hdx_ne
    · exact absurd hab.symm hdy_ne
    · exact absurd hab hdx_ne
    · rfl
    · exact absurd hab hdxy
    · exact absurd hab hdy_ne
    · exact absurd hab.symm hdxy
    · rfl
  let tr0 : Fin 3 ↪ Fin f.natDegree := ⟨![src0, dx, dy], hinj3⟩
  obtain ⟨B, hB, htr0, _⟩ := (horb3_spec tr0 tr0).2 ⟨1, (GalLab f ℓ).one_mem, by ext a; simp⟩
  have hBconn := hokConn B hB
  let pairs : List (ℕ × ℕ) := c2Prim_pairsOf src0 fibArr B
  let G_B : GraphData := c2Prim_graphOf src0 numPts fibArr B
  have hxy_in : (x.1, y.1) ∈ pairs := by
    refine List.mem_filterMap.2 ⟨tr0, htr0, ?_⟩
    have ht0 : tr0 0 = src0 := rfl
    have ht1 : tr0 1 = dx := rfl
    have ht2 : tr0 2 = dy := rfl
    simp only [ht0, ht1, ht2, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdx, hdy, bne_iff_ne]
    rw [if_pos (fun h => hxy (Fin.ext h))]
  have hpairs_ne : pairs.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]; exact ⟨(x.1, y.1), hxy_in⟩
  have hBconn_len : (graphComponents G_B).length = 1 := by
    have h1 : (if pairs.isEmpty then true else (graphComponents G_B).length == 1) = true := hBconn
    rw [hpairs_ne] at h1; exact beq_iff_eq.1 h1
  -- Every edge `(u, v)` of `G_B` comes from `(i, j) ∈ pairs` (or `(j, i)`), hence `{u, v} = {act g x, act g y}`!
  have hedge_in_pairs : ∀ u v : Fin numPts, G_B.adj u v = true →
      (u.1, v.1) ∈ pairs ∨ (v.1, u.1) ∈ pairs := fun u v huv => c2AdjArr_edge_mem numPts pairs u v huv
  have hpair_act : ∀ a b : Fin numPts, (a.1, b.1) ∈ pairs →
      ∃ g : MulAction.stabilizer (GalLab f ℓ) src0, act g x = a ∧ act g y = b := by
    intro a b hab
    obtain ⟨t, htB, ht_some⟩ := List.mem_filterMap.1 hab
    split_ifs at ht_some with ht0
    cases h1 : fibArr.getD (t 1).1 none with
    | none => rw [h1] at ht_some; cases ht_some
    | some i1 =>
      cases h2 : fibArr.getD (t 2).1 none with
      | none => rw [h1, h2] at ht_some; cases ht_some
      | some i2 =>
        rw [h1, h2] at ht_some; dsimp only at ht_some
        split_ifs at ht_some with hne
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ht_some)
        obtain ⟨g, hgG, hgt⟩ := (horb3_spec tr0 t).1 ⟨B, hB, htr0, htB⟩
        have ht0_eq : t 0 = src0 := by simpa [bne_iff_ne] using ht0
        have hg0 : g src0 = src0 := by
          have h0 := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 0) hgt
          simpa [tr0, ht0_eq] using h0
        have hgx : g dx = t 1 := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 1) hgt
        have hgy : g dy = t 2 := congrArg (fun e : Fin 3 ↪ Fin f.natDegree => e 2) hgt
        let g0 : MulAction.stabilizer (GalLab f ℓ) src0 := ⟨⟨g, hgG⟩, hg0⟩
        refine ⟨g0, Fin.ext ?_, Fin.ext ?_⟩
        · have ha' := hact_eq g0 dx x hdx; rw [show g0.1.1 dx = t 1 from hgx, h1] at ha'
          exact (Option.some.inj ha').symm
        · have hb' := hact_eq g0 dy y hdy; rw [show g0.1.1 dy = t 2 from hgy, h2] at hb'
          exact (Option.some.inj hb').symm
  have hedge_block : ∀ u v : Fin numPts, G_B.adj u v = true → u ∈ S → v ∈ S := by
    intro u v huv huS
    rcases hedge_in_pairs u v huv with h1 | h2
    · obtain ⟨g0, hgx, hgy⟩ := hpair_act u v h1
      have hact_mem : (⟨act g0, ⟨g0, rfl⟩⟩ : act.range) • S = S := by
        rcases hS' ⟨act g0, ⟨g0, rfl⟩⟩ with heq | hdisj
        · exact heq
        · exfalso; exact Set.disjoint_left.1 hdisj ⟨x, hxS, hgx⟩ huS
      rw [← hact_mem]; exact ⟨y, hyS, hgy⟩
    · obtain ⟨g0, hgx, hgy⟩ := hpair_act v u h2
      have hact_mem : (⟨act g0, ⟨g0, rfl⟩⟩ : act.range) • S = S := by
        rcases hS' ⟨act g0, ⟨g0, rfl⟩⟩ with heq | hdisj
        · exact heq
        · exfalso; exact Set.disjoint_left.1 hdisj ⟨y, hyS, hgy⟩ huS
      rw [← hact_mem]; exact ⟨x, hxS, hgx⟩
  -- Since `(graphComponents G_B).length = 1`, `x` and `z` lie in the same component, so `z ∈ S`, contradiction!
  obtain ⟨C0, hC0_mem, hxC0⟩ := graphComponents_cover G_B x
  obtain ⟨C1, hC1_mem, hzC1⟩ := graphComponents_cover G_B z
  have hC01 : C0 = C1 := by
    cases hcs : graphComponents G_B with
    | nil => rw [hcs] at hC0_mem; cases hC0_mem
    | cons hd tl =>
      cases tl with
      | cons _ _ => rw [hcs] at hBconn_len; simp at hBconn_len
      | nil =>
        rw [hcs, List.mem_singleton] at hC0_mem hC1_mem
        exact hC0_mem.trans hC1_mem.symm
  have hreach := (graphComponents_same_iff G_B x z).1 ⟨C0, hC0_mem, hxC0, hC01 ▸ hzC1⟩
  rcases hreach with ⟨w⟩
  have hwalk_S' : ∀ {u v : Fin numPts}, G_B.toGraph.Walk u v → u ∈ S → v ∈ S := by
    intro u v w; induction w with
    | nil => exact fun h => h
    | cons hadj _ ih =>
      intro hu
      rcases hadj with ⟨_, h1 | h2⟩
      · exact ih (hedge_block _ _ h1 hu)
      · have hrev : ∀ a b : Fin numPts, G_B.adj b a = true → a ∈ S → b ∈ S := fun a b hba haS => by
          rcases hedge_in_pairs b a hba with h | h
          · obtain ⟨g0, hgx, hgy⟩ := hpair_act b a h
            have hact_mem : (⟨act g0, ⟨g0, rfl⟩⟩ : act.range) • S = S := by
              rcases hS' ⟨act g0, ⟨g0, rfl⟩⟩ with heq | hdisj
              · exact heq
              · exfalso; exact Set.disjoint_left.1 hdisj ⟨y, hyS, hgy⟩ haS
            rw [← hact_mem]; exact ⟨x, hxS, hgx⟩
          · obtain ⟨g0, hgx, hgy⟩ := hpair_act a b h
            have hact_mem : (⟨act g0, ⟨g0, rfl⟩⟩ : act.range) • S = S := by
              rcases hS' ⟨act g0, ⟨g0, rfl⟩⟩ with heq | hdisj
              · exact heq
              · exfalso; exact Set.disjoint_left.1 hdisj ⟨x, hxS, hgx⟩ haS
            rw [← hact_mem]; exact ⟨y, hyS, hgy⟩
        exact ih (hrev _ _ h2 hu)
  exact hzS (hwalk_S' w hxS)

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

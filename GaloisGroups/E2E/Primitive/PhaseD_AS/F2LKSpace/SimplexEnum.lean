import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.Recog
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.PhiGL
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamLSep.Geom
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.FamQRHFree
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde

/-!
# Family `F2.L`: `m`-Simplex Enumeration, Linear Forms, and Cyclic Product SLPs (`SimplexEnum`)

Provides computable builders (all verified `#assert_computable`) and exact specifications for
Theorem 23.6 `m`-simplex enumeration and evaluation on `PG(d - 1, q)`:
1. `echelonInsertFin` / `isLinIndepFin`: Gaussian elimination linear-independence test over `Fin q`.
2. `enumIncTuples` / `enumSimplices`: enumeration of all unordered `m`-simplices in `PG(d - 1, q)`.
3. `simplexCombAux` / `simplexTerms` / `sumSLPs` / `simplexFactorVdmSLP` / `simplexCycSLP` /
   `simplexP1SLP` / `diagGenPerm`: computable `m`-simplex cyclic product SLPs and diagonal generator.
4. `isLinIndepFin_iff`, `enumIncTuples_spec`, `enumSimplices_spec`, `eval_sumSLPs`, `cvecK`,
   `simplexLinVal`, `eval_simplexFactorVdmSLP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

/-! ## 1. Computable builders -/

/-- Insert one vector `v` into an upper-echelon pivot list `(col, row)` over `(Fin q, addT, mulT)`.
Returns `none` if `v` lies in the span of `pivots`, otherwise the extended pivot list. -/
def echelonInsertFin {q d : ℕ} (addT mulT : Fin q → Fin q → Fin q) (zeroQ oneQ : Fin q)
    (pivots : List (Fin d × (Fin d → Fin q))) (v : Fin d → Fin q) :
    Option (List (Fin d × (Fin d → Fin q))) :=
  let red : Fin d → Fin q := pivots.foldl (fun cur p =>
    let coeff := cur p.1
    if coeff == zeroQ then cur
    else
      let negC := negFinQ addT zeroQ coeff
      fun j => addT (cur j) (mulT negC (p.2 j))) v
  match (List.finRange d).find? fun j => red j != zeroQ with
  | none => none
  | some col =>
    let invC := invFinQ mulT zeroQ oneQ (red col)
    let normRow : Fin d → Fin q := fun j => mulT invC (red j)
    some (pivots ++ [(col, normRow)])

/-- Computable Gaussian-elimination linear-independence check over `(Fin q, addT, mulT)`. -/
def isLinIndepFin {q d : ℕ} (addT mulT : Fin q → Fin q → Fin q) (zeroQ oneQ : Fin q)
    (rows : List (Fin d → Fin q)) : Bool :=
  (rows.foldl (fun st v => st.bind (echelonInsertFin addT mulT zeroQ oneQ · v)) (some [])).isSome

/-- All strictly increasing `r`-tuples in `Fin M` starting at index `≥ start`. -/
def enumIncTuples (M : ℕ) : ℕ → ℕ → List (List (Fin M))
  | 0, _ => [[]]
  | r + 1, start =>
    ((List.finRange M).filter fun x => decide (start ≤ x.1)).flatMap fun x =>
      (enumIncTuples M r (x.1 + 1)).map (x :: ·)

/-- All unordered `m`-simplices in `PG(d - 1, q)` represented as strictly increasing `m`-tuples
of linearly independent points in `Fin M`. -/
def enumSimplices {M : ℕ} (S : ProjSpaceData M) (m : ℕ) : List (List (Fin M)) :=
  (enumIncTuples M m 0).filter fun C =>
    isLinIndepFin S.addT S.mulT S.zeroQ S.oneQ (C.map S.cvec)

/-- Enumerate pairs `(e_sum % m, v_0 + ∑ prim^{e_j} v_j)` over `(e_1, …, e_{r}) ∈ [0..q-2]^r`. -/
def simplexCombAux {M : ℕ} (S : ProjSpaceData M) (primPows : List (Fin S.q)) (m : ℕ) :
    List (Fin M) → List (ℕ × (Fin S.d → Fin S.q)) → List (ℕ × (Fin S.d → Fin S.q))
  | [], acc => acc
  | p :: rest, acc =>
    let next := acc.flatMap fun (r, v) =>
      (List.range primPows.length).map fun e =>
        let c := primPows.getD e S.oneQ
        ((r + e) % m, fun j => S.addT (v j) (S.mulT c (S.cvec p j)))
    simplexCombAux S primPows m rest next

/-- Group the `(q - 1)^{m - 1}` points of an `m`-simplex `C` into `m` residue buckets `B_0, …, B_{m-1}`
where `B_r` collects combinations with `e_1 + … + e_{m-1} ≡ -r (mod m)`. -/
def simplexTerms {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) (prim : Fin S.q) (m : ℕ)
    (C : List (Fin M)) : List (List (Fin M)) :=
  if m = 0 then []
  else
    let primPows := (List.range (S.q - 1)).map (powFinQ S.mulT S.oneQ prim)
    let pairs := match C with
      | [] => []
      | p0 :: rest => simplexCombAux S primPows m rest [(0, S.cvec p0)]
    (List.range m).map fun r =>
      let target := (m - r) % m
      (pairs.filter fun p => p.1 == target).map fun p => findPointOfVecFin S p.2 hM

/-- Sum a list of `SLP M` via `vdmCurveAt xs 1 0 0` (`vdmCoeff 1 0 0 j = 1` for all `j`). -/
def sumSLPs {M : ℕ} (xs : List (SLP M)) : SLP M :=
  ComplexA4Bridge.vdmCurveAt xs 1 0 0

/-- Linear factor `ℓ_C(x(u, w, t))` as `m` `SLP M` coefficients modulo `Z^m - 1`. -/
def simplexFactorVdmSLP {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) (prim : Fin S.q) (m : ℕ)
    (u w t : ℤ) (C : List (Fin M)) : List (SLP M) :=
  let xPts := (List.finRange M).map fun P => ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t
  (simplexTerms S hM prim m C).map fun bucket =>
    sumSLPs (bucket.map fun P => xPts.getD P.1 ⟨[.const 0]⟩)

/-- Full cyclic product `F_Z(x(u, w, t))` modulo `Z^m - 1` over all unordered `m`-simplices. -/
def simplexCycSLP {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) (prim : Fin S.q) (m : ℕ)
    (simplices : List (List (Fin M))) (u w t : ℤ) : List (SLP M) :=
  ComplexA4Bridge.cyclicPolyProdSLP m (simplices.map (simplexFactorVdmSLP S hM prim m u w t))

/-- Sylvester–Berkowitz `P_1^{(m)}(t₀; F_Z(x(u, w, t)))` `N_m`-invariant separator SLP. -/
def simplexP1SLP {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) (prim : Fin S.q) (m : ℕ)
    (simplices : List (List (Fin M))) (t₀ u w t : ℤ) : SLP M :=
  ComplexA4Bridge.p1ResSLP m t₀ (simplexCycSLP S hM prim m simplices u w t)

/-- Projective diagonal generator `δ = [diag(prim, 1, …, 1)]` as a computable permutation of `Fin M`. -/
def diagGenPerm {M : ℕ} (S : ProjSpaceData M) (hM : 0 < M) (prim : Fin S.q) : Perm (Fin M) :=
  let f : Fin M → Fin M := fun x =>
    findPointOfVecFin S (fun j => if j.1 = 0 then S.mulT prim (S.cvec x j) else S.cvec x j) hM
  if (List.finRange M).all fun u => (List.finRange M).all fun w => u == w || (f u != f w) then
    permOfFun f
  else 1

#assert_computable echelonInsertFin isLinIndepFin enumIncTuples enumSimplices simplexCombAux
  simplexTerms sumSLPs simplexFactorVdmSLP simplexCycSLP simplexP1SLP diagGenPerm

/-! ## 2. Gaussian elimination and simplex enumeration proofs -/

noncomputable section SimplexEnumProofs

private def IsEchelon {K : Type*} [Field K] {d : ℕ} (pivs : List (Fin d × (Fin d → K))) : Prop :=
  (∀ i : Fin pivs.length, (pivs.get i).2 (pivs.get i).1 = 1) ∧
  (∀ i j : Fin pivs.length, i.1 < j.1 → (pivs.get j).2 (pivs.get i).1 = 0)

theorem isLinIndepFin_iff {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (rows : List (Fin S.d → Fin S.q)) :
    letI := G.hp
    isLinIndepFin S.addT S.mulT S.zeroQ S.oneQ rows = true ↔
      LinearIndependent (GaloisField S.p S.e) (fun i : Fin rows.length => fun j => G.eK (rows.get i j)) := by
  classical
  have := G.hp
  let K := GaloisField S.p S.e
  let toK : (Fin S.d → Fin S.q) → (Fin S.d → K) := fun v j => G.eK (v j)
  let toPivK : List (Fin S.d × (Fin S.d → Fin S.q)) → List (Fin S.d × (Fin S.d → K)) :=
    List.map fun p => (p.1, toK p.2)
  have hneg : ∀ a : Fin S.q, G.eK (negFinQ S.addT S.zeroQ a) = -(G.eK a) := fun a => by
    unfold negFinQ
    rcases hfd : (List.finRange S.q).find? (fun b => S.addT a b == S.zeroQ) with _ | b
    · exfalso
      have hn := List.find?_eq_none.1 hfd (G.eK.symm (-(G.eK a))) (List.mem_finRange _)
      have hsum : S.addT a (G.eK.symm (-(G.eK a))) = S.zeroQ :=
        G.eK.injective (by rw [G.eK_add, G.eK.apply_symm_apply, add_neg_cancel, G.eK_zero])
      simp [hsum] at hn
    · have hs := List.find?_some hfd
      simp only [beq_iff_eq] at hs
      have h1 := congrArg G.eK hs
      rw [G.eK_add, G.eK_zero] at h1
      exact eq_neg_of_add_eq_zero_right h1
  have hinv : ∀ a : Fin S.q, G.eK a ≠ 0 → G.eK (invFinQ S.mulT S.zeroQ S.oneQ a) = (G.eK a)⁻¹ := fun a ha => by
    unfold invFinQ
    have ha0 : (a == S.zeroQ) = false := by
      rw [beq_eq_false_iff_ne]; intro h; exact ha (h ▸ G.eK_zero)
    rw [ha0, ite_eq_right Bool.false_ne_true]
    rcases hfd : (List.finRange S.q).find? (fun b => S.mulT a b == S.oneQ && S.mulT b a == S.oneQ) with _ | b
    · exfalso
      have hn := List.find?_eq_none.1 hfd (G.eK.symm (G.eK a)⁻¹) (List.mem_finRange _)
      have h1 : S.mulT a (G.eK.symm (G.eK a)⁻¹) = S.oneQ :=
        G.eK.injective (by rw [G.eK_mul, G.eK.apply_symm_apply, mul_inv_cancel₀ ha, G.eK_one])
      have h2 : S.mulT (G.eK.symm (G.eK a)⁻¹) a = S.oneQ :=
        G.eK.injective (by rw [G.eK_mul, G.eK.apply_symm_apply, inv_mul_cancel₀ ha, G.eK_one])
      simp [h1, h2] at hn
    · have hs := List.find?_some hfd
      simp only [Bool.and_eq_true, beq_iff_eq] at hs
      have h1 := congrArg G.eK hs.1
      rw [G.eK_mul, G.eK_one] at h1
      exact eq_inv_of_mul_eq_one_right h1
  have hstep : ∀ (pivs : List (Fin S.d × (Fin S.d → Fin S.q))) (v : Fin S.d → Fin S.q),
      IsEchelon (toPivK pivs) →
      let W := Submodule.span K (Set.range fun i : Fin pivs.length => toK (pivs.get i).2)
      match echelonInsertFin S.addT S.mulT S.zeroQ S.oneQ pivs v with
      | none => toK v ∈ W
      | some pivs' =>
        toK v ∉ W ∧ IsEchelon (toPivK pivs') ∧
        Submodule.span K (Set.range fun i : Fin pivs'.length => toK (pivs'.get i).2) =
          W ⊔ Submodule.span K {toK v} := by
    intro pivs v hech W
    unfold echelonInsertFin
    dsimp only
    set red := pivs.foldl (fun cur p =>
      let coeff := cur p.1
      if coeff == S.zeroQ then cur
      else
        let negC := negFinQ S.addT S.zeroQ coeff
        fun j => S.addT (cur j) (S.mulT negC (p.2 j))) v
    have hred_props : toK v - toK red ∈ W ∧ ∀ i : Fin pivs.length, toK red (pivs.get i).1 = 0 := by
      have hfold : ∀ (l : List (Fin S.d × (Fin S.d → Fin S.q))),
          IsEchelon (toPivK l) →
          let Wl := Submodule.span K (Set.range fun i : Fin l.length => toK (l.get i).2)
          let r := l.foldl (fun cur p =>
            let coeff := cur p.1
            if coeff == S.zeroQ then cur
            else
              let negC := negFinQ S.addT S.zeroQ coeff
              fun j => S.addT (cur j) (S.mulT negC (p.2 j))) v
          toK v - toK r ∈ Wl ∧ ∀ i : Fin l.length, toK r (l.get i).1 = 0 := by
        intro l
        induction l using List.reverseRecOn with
        | nil => intro _; exact ⟨by simp, fun i => i.elim0⟩
        | append_singleton l p ih =>
          intro hech'
          have hech_l : IsEchelon (toPivK l) := by
            refine ⟨fun i => ?_, fun i j hij => ?_⟩
            · have hi : i.1 < l.length := by simpa [toPivK] using i.2
              have := hech'.1 ⟨i.1, by simp [toPivK]; omega⟩
              simpa [toPivK, List.get_eq_getElem, List.getElem_append_left i.2] using this
            · have hi : i.1 < l.length := by simpa [toPivK] using i.2
              have hj : j.1 < l.length := by simpa [toPivK] using j.2
              have := hech'.2 ⟨i.1, by simp [toPivK]; omega⟩ ⟨j.1, by simp [toPivK]; omega⟩ hij
              simpa [toPivK, List.get_eq_getElem, List.getElem_append_left i.2,
                List.getElem_append_left j.2] using this
          obtain ⟨hsub_l, hzero_l⟩ := ih hech_l
          simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
          set cur := l.foldl _ v
          have hp_one : toK p.2 p.1 = 1 := by
            have := hech'.1 ⟨l.length, by simp [toPivK]⟩
            simpa [toPivK, List.get_eq_getElem] using this
          have hp_zero : ∀ i : Fin l.length, toK p.2 (l.get i).1 = 0 := fun i => by
            have := hech'.2 ⟨i.1, by simp [toPivK, Nat.lt_succ_of_lt i.2]⟩ ⟨l.length, by simp [toPivK]⟩ i.2
            simpa [toPivK, List.get_eq_getElem, List.getElem_append_left i.2] using this
          have hWl_le : Submodule.span K (Set.range fun i : Fin l.length => toK (l.get i).2) ≤
              Submodule.span K (Set.range fun i : Fin (l ++ [p]).length => toK ((l ++ [p]).get i).2) := by
            rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
            refine Submodule.subset_span ⟨⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩, ?_⟩
            simp [List.get_eq_getElem, List.getElem_append_left i.2]
          have hp_mem : toK p.2 ∈ Submodule.span K
              (Set.range fun i : Fin (l ++ [p]).length => toK ((l ++ [p]).get i).2) :=
            Submodule.subset_span ⟨⟨l.length, by simp⟩, by simp [List.get_eq_getElem]⟩
          by_cases hc0 : (cur p.1 == S.zeroQ) = true
          · simp only [hc0, ↓reduceIte]
            refine ⟨hWl_le hsub_l, fun i => ?_⟩
            by_cases hil : i.1 < l.length
            · simpa [List.get_eq_getElem, List.getElem_append_left hil] using hzero_l ⟨i.1, hil⟩
            · have hieq : i.1 = l.length := by have := i.2; simp at this; omega
              have hval : (l ++ [p]).get i = p := by simp [List.get_eq_getElem, hieq]
              rw [hval]; exact (congrArg G.eK (beq_iff_eq.1 hc0)).trans G.eK_zero
          · simp only [hc0, Bool.false_eq_true, ↓reduceIte]
            set cur' : Fin S.d → Fin S.q := fun j => S.addT (cur j) (S.mulT (negFinQ S.addT S.zeroQ (cur p.1)) (p.2 j))
            have hcur'_eq : toK cur' = toK cur - (toK cur p.1) • toK p.2 := by
              funext j; simp only [toK, cur', G.eK_add, G.eK_mul, hneg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
              ring
            refine ⟨?_, fun i => ?_⟩
            · have hdiff : toK v - toK cur' = (toK v - toK cur) + (toK cur p.1) • toK p.2 := by
                rw [hcur'_eq]; abel
              rw [hdiff]
              exact Submodule.add_mem _ (hWl_le hsub_l) (Submodule.smul_mem _ _ hp_mem)
            · by_cases hil : i.1 < l.length
              · have hget : (l ++ [p]).get i = l.get ⟨i.1, hil⟩ := by
                  simp [List.get_eq_getElem, List.getElem_append_left hil]
                rw [hget, hcur'_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hzero_l ⟨i.1, hil⟩,
                  hp_zero ⟨i.1, hil⟩, mul_zero, sub_zero]
              · have hieq : i.1 = l.length := by have := i.2; simp at this; omega
                have hget : (l ++ [p]).get i = p := by simp [List.get_eq_getElem, hieq]
                rw [hget, hcur'_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hp_one, mul_one, sub_self]
      exact hfold pivs hech
    cases hfd : (List.finRange S.d).find? (fun j => red j != S.zeroQ) with
    | none =>
      dsimp only
      have hred0 : toK red = 0 := funext fun j => by
        have hn := List.find?_eq_none.1 hfd j (List.mem_finRange j)
        simp only [bne_iff_ne, ne_eq, not_not] at hn
        exact (congrArg G.eK hn).trans G.eK_zero
      simpa [hred0] using hred_props.1
    | some col =>
      dsimp only
      have hcol_ne : toK red col ≠ 0 := by
        have hs := List.find?_some hfd; simp only [bne_iff_ne, ne_eq] at hs
        exact fun h0 => hs (G.eK.injective (h0.trans G.eK_zero.symm))
      have hv_not : toK v ∉ W := by
        intro hvW
        have hredW : toK red ∈ W := by
          have := W.sub_mem hvW hred_props.1
          simpa using this
        have hrepr : ∃ c : Fin pivs.length → K, ∑ i : Fin pivs.length, c i • toK (pivs.get i).2 = toK red := by
          dsimp only [W] at hredW
          exact (Submodule.mem_span_range_iff_exists_fun K).1 hredW
        obtain ⟨c, hc⟩ := hrepr
        have hc0 : ∀ k : ℕ, ∀ i : Fin pivs.length, i.1 < k → c i = 0 := by
          intro k; induction k with
          | zero => intro i hi; omega
          | succ k ih =>
            intro i hi
            by_cases hik : i.1 < k
            · exact ih i hik
            · have hev := congrFun hc (pivs.get i).1
              rw [hred_props.2 i] at hev
              simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, List.get_eq_getElem] at hev
              rw [Finset.sum_eq_single i] at hev
              · have h1 := hech.1 ⟨i.1, by simp [toPivK]⟩
                simp only [toPivK, List.get_eq_getElem, List.getElem_map] at h1
                rw [h1, mul_one] at hev; exact hev
              · intro j _ hji
                by_cases hlt : j.1 < i.1
                · rw [ih j (by omega), zero_mul]
                · have hgt : i.1 < j.1 := by have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); omega
                  have h2 := hech.2 ⟨i.1, by simp [toPivK]⟩ ⟨j.1, by simp [toPivK]⟩ hgt
                  simp only [toPivK, List.get_eq_getElem, List.getElem_map] at h2
                  rw [h2, mul_zero]
              · intro h; exact absurd (Finset.mem_univ i) h
        have hred0 : toK red = 0 := by rw [← hc]; exact Finset.sum_eq_zero fun i _ => by rw [hc0 pivs.length i i.2, zero_smul]
        exact hcol_ne (congrFun hred0 col)
      set normRow : Fin S.d → Fin S.q := fun j => S.mulT (invFinQ S.mulT S.zeroQ S.oneQ (red col)) (red j)
      have hnorm_eq : toK normRow = (toK red col)⁻¹ • toK red := funext fun j => by
        simp only [toK, normRow, G.eK_mul, hinv (red col) hcol_ne, Pi.smul_apply, smul_eq_mul]
      refine ⟨hv_not, ?_, ?_⟩
      · refine ⟨fun i => ?_, fun i j hij => ?_⟩
        · by_cases hil : i.1 < pivs.length
          · have h1 := hech.1 ⟨i.1, by simp [toPivK]; exact hil⟩
            simp only [toPivK, List.get_eq_getElem, List.getElem_map] at h1 ⊢
            simp only [List.getElem_append_left hil]
            exact h1
          · have hieq : i.1 = pivs.length := by have := i.2; simp [toPivK] at this; omega
            simp only [toPivK, List.get_eq_getElem, List.getElem_map, hieq,
              List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
            rw [hnorm_eq, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hcol_ne]
        · by_cases hjl : j.1 < pivs.length
          · have h2 := hech.2 ⟨i.1, by simp [toPivK]; omega⟩ ⟨j.1, by simp [toPivK]; exact hjl⟩ hij
            simp only [toPivK, List.get_eq_getElem, List.getElem_map] at h2 ⊢
            simp only [List.getElem_append_left (by omega : i.1 < pivs.length),
              List.getElem_append_left hjl]
            exact h2
          · have hjeq : j.1 = pivs.length := by have := j.2; simp [toPivK] at this; omega
            have hil : i.1 < pivs.length := by omega
            simp only [toPivK, List.get_eq_getElem, List.getElem_map,
              List.getElem_append_left hil, hjeq, List.getElem_append_right le_rfl,
              Nat.sub_self, List.getElem_cons_zero]
            have hz := hred_props.2 ⟨i.1, hil⟩
            simp only [List.get_eq_getElem] at hz
            rw [hnorm_eq, Pi.smul_apply, smul_eq_mul, hz, mul_zero]
      · apply le_antisymm
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
          by_cases hil : i.1 < pivs.length
          · refine Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.1, hil⟩, ?_⟩)
            simp [List.get_eq_getElem, List.getElem_append_left hil]
          · have hieq : i.1 = pivs.length := by have := i.2; simp at this; omega
            have hget : ((pivs ++ [(col, normRow)]).get i).2 = normRow := by simp [List.get_eq_getElem, hieq]
            dsimp only
            rw [hget, hnorm_eq]
            refine Submodule.smul_mem _ _ ?_
            have hred_eq : toK red = toK v - (toK v - toK red) := by abel
            rw [hred_eq]
            exact Submodule.sub_mem _ (Submodule.mem_sup_right (Submodule.subset_span rfl))
              (Submodule.mem_sup_left hred_props.1)
        · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
          · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
            refine Submodule.subset_span ⟨⟨i.1, by simp⟩, ?_⟩
            simp [List.get_eq_getElem, List.getElem_append_left i.2]
          · have hW' : W ≤ Submodule.span K (Set.range fun i : Fin (pivs ++ [(col, normRow)]).length =>
                toK ((pivs ++ [(col, normRow)]).get i).2) := by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
              refine Submodule.subset_span ⟨⟨i.1, by simp⟩, ?_⟩
              simp [List.get_eq_getElem, List.getElem_append_left i.2]
            have hnr : toK normRow ∈ Submodule.span K (Set.range fun i : Fin (pivs ++ [(col, normRow)]).length =>
                toK ((pivs ++ [(col, normRow)]).get i).2) :=
              Submodule.subset_span ⟨⟨pivs.length, by simp⟩, by simp [List.get_eq_getElem]⟩
            have hv_eq : toK v = (toK v - toK red) + (toK red col) • toK normRow := by
              rw [hnorm_eq, smul_smul, mul_inv_cancel₀ hcol_ne, one_smul]; abel
            rw [hv_eq]
            exact Submodule.add_mem _ (hW' hred_props.1) (Submodule.smul_mem _ _ hnr)
  have hmain : ∀ (rs : List (Fin S.d → Fin S.q)),
      match rs.foldl (fun st v => st.bind (echelonInsertFin S.addT S.mulT S.zeroQ S.oneQ · v)) (some []) with
      | none => ¬ LinearIndependent K (fun i : Fin rs.length => toK (rs.get i))
      | some pivs =>
        LinearIndependent K (fun i : Fin rs.length => toK (rs.get i)) ∧
        IsEchelon (toPivK pivs) ∧
        Submodule.span K (Set.range fun i : Fin pivs.length => toK (pivs.get i).2) =
          Submodule.span K (Set.range fun i : Fin rs.length => toK (rs.get i)) := by
    intro rs
    induction rs using List.reverseRecOn with
    | nil =>
      have : IsEmpty (Fin ([] : List (Fin S.d → Fin S.q)).length) := Fin.isEmpty
      refine ⟨linearIndependent_empty_type, ⟨fun i => i.elim0, fun i => i.elim0⟩, by simp⟩
    | append_singleton rs v ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases hfold : rs.foldl _ (some []) with
      | none =>
        rw [hfold] at ih
        intro hli
        apply ih
        have h := hli.comp (fun i : Fin rs.length => (⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩ : Fin (rs ++ [v]).length))
          (fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab))
        convert h using 1; ext i; simp [List.get_eq_getElem, List.getElem_append_left i.2]
      | some pivs =>
        rw [hfold] at ih
        simp only [Option.bind_some]
        obtain ⟨hli_rs, hech_p, hspan_p⟩ := ih
        have hst := hstep pivs v hech_p
        cases hins : echelonInsertFin S.addT S.mulT S.zeroQ S.oneQ pivs v with
        | none =>
          rw [hins] at hst
          rw [hspan_p] at hst
          dsimp only
          intro hli
          have hmem : toK ((rs ++ [v]).get ⟨rs.length, by simp⟩) ∈
              Submodule.span K (Set.range fun i : Fin rs.length => toK (rs.get i)) := by
            simpa [List.get_eq_getElem] using hst
          obtain ⟨l, hl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
          let c : Fin (rs ++ [v]).length → K := fun i =>
            if hi : i.1 < rs.length then l ⟨i.1, hi⟩ else -1
          have hsum0 : ∑ i : Fin (rs ++ [v]).length, c i • toK ((rs ++ [v]).get i) = 0 := by
            have hlast := Finset.add_sum_erase Finset.univ
              (fun i : Fin (rs ++ [v]).length => c i • toK ((rs ++ [v]).get i))
              (Finset.mem_univ ⟨rs.length, by simp⟩)
            rw [← hlast]
            have h1 : c ⟨rs.length, by simp⟩ • toK ((rs ++ [v]).get ⟨rs.length, by simp⟩) = -toK v := by
              simp [c, List.get_eq_getElem]
            have h2 : ∑ i ∈ Finset.univ.erase ⟨rs.length, by simp⟩, c i • toK ((rs ++ [v]).get i) = toK v := by
              have hbij : ∑ i ∈ Finset.univ.erase ⟨rs.length, by simp⟩, c i • toK ((rs ++ [v]).get i) =
                  ∑ i : Fin rs.length, l i • toK (rs.get i) := by
                refine Finset.sum_bij (fun i hi => ⟨i.1, by
                  have hne : i ≠ ⟨rs.length, by simp⟩ := (Finset.mem_erase.1 hi).1
                  have := i.2; simp at this
                  have : i.1 ≠ rs.length := fun h => hne (Fin.ext h); omega⟩)
                  (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩, Finset.mem_erase.2
                    ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
                    Fin.ext rfl⟩)
                  (fun i hi => by
                    have hlt : i.1 < rs.length := by
                      have hne : i ≠ ⟨rs.length, by simp⟩ := (Finset.mem_erase.1 hi).1
                      have := i.2; simp at this
                      have : i.1 ≠ rs.length := fun h => hne (Fin.ext h); omega
                    simp [c, hlt, List.get_eq_getElem, List.getElem_append_left hlt])
              rw [hbij]
              simpa [List.get_eq_getElem] using hl
            rw [h1, h2, neg_add_cancel]
          have h0 := Fintype.linearIndependent_iff.1 hli c hsum0 ⟨rs.length, by simp⟩
          simp [c] at h0
        | some pivs' =>
          rw [hins] at hst
          dsimp only
          obtain ⟨hv_not, hech', hspan'⟩ := hst
          refine ⟨?_, hech', ?_⟩
          · rw [Fintype.linearIndependent_iff]
            intro c hc
            have hlast := Finset.add_sum_erase Finset.univ
              (fun i : Fin (rs ++ [v]).length => c i • toK ((rs ++ [v]).get i))
              (Finset.mem_univ ⟨rs.length, by simp⟩)
            rw [← hlast] at hc
            have hsumW : ∑ i ∈ Finset.univ.erase ⟨rs.length, by simp⟩,
                c i • toK ((rs ++ [v]).get i) ∈ Submodule.span K (Set.range fun i : Fin rs.length => toK (rs.get i)) :=
              Submodule.sum_mem _ fun i hi => by
                have hlt : i.1 < rs.length := by
                  have hne : i ≠ ⟨rs.length, by simp⟩ := (Finset.mem_erase.1 hi).1
                  have := i.2; simp at this
                  have : i.1 ≠ rs.length := fun h => hne (Fin.ext h); omega
                refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1, hlt⟩, ?_⟩)
                simp [List.get_eq_getElem, List.getElem_append_left hlt]
            have hclast : c ⟨rs.length, by simp⟩ = 0 := by
              by_contra hne
              apply hv_not
              rw [hspan_p]
              have hv_eq : toK v = (c ⟨rs.length, by simp⟩)⁻¹ •
                  -(∑ i ∈ Finset.univ.erase ⟨rs.length, by simp⟩, c i • toK ((rs ++ [v]).get i)) := by
                have hneg' := eq_neg_of_add_eq_zero_left hc
                have hget : toK ((rs ++ [v]).get ⟨rs.length, by simp⟩) = toK v := by simp [List.get_eq_getElem]
                rw [hget] at hneg'
                rw [← hneg', inv_smul_smul₀ hne]
              rw [hv_eq]
              exact Submodule.smul_mem _ _ (Submodule.neg_mem _ hsumW)
            rw [hclast, zero_smul, zero_add] at hc
            have hrest : ∑ j : Fin rs.length, c ⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩ • toK (rs.get j) = 0 := by
              rw [← hc]
              refine (Finset.sum_bij (fun i hi => (⟨i.1, by
                have hne : i ≠ ⟨rs.length, by simp⟩ := (Finset.mem_erase.1 hi).1
                have := i.2; simp at this
                have : i.1 ≠ rs.length := fun h => hne (Fin.ext h); omega⟩ : Fin rs.length))
                (fun _ _ => Finset.mem_univ _)
                (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                (fun j _ => ⟨⟨j.1, by simp [Nat.lt_succ_of_lt j.2]⟩, Finset.mem_erase.2
                  ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
                  Fin.ext rfl⟩)
                (fun i hi => by
                  have hlt : i.1 < rs.length := by
                    have hne : i ≠ ⟨rs.length, by simp⟩ := (Finset.mem_erase.1 hi).1
                    have := i.2; simp at this
                    have : i.1 ≠ rs.length := fun h => hne (Fin.ext h); omega
                  simp [List.get_eq_getElem, List.getElem_append_left hlt])).symm
            have h0 := Fintype.linearIndependent_iff.1 hli_rs _ hrest
            intro i
            by_cases hil : i.1 < rs.length
            · exact h0 ⟨i.1, hil⟩
            · have hieq : i = ⟨rs.length, by simp⟩ := Fin.ext (by have := i.2; simp at this; dsimp; omega)
              rw [hieq]; exact hclast
          · rw [hspan', hspan_p]
            apply le_antisymm
            · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
              · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
                exact Submodule.subset_span ⟨⟨i.1, by simp [Nat.lt_succ_of_lt i.2]⟩,
                  by simp [List.get_eq_getElem, List.getElem_append_left i.2]⟩
              · exact Submodule.subset_span ⟨⟨rs.length, by simp⟩, by simp [List.get_eq_getElem]⟩
            · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
              by_cases hil : i.1 < rs.length
              · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i.1, hil⟩,
                  by simp [List.get_eq_getElem, List.getElem_append_left hil]⟩)
              · have hieq : i.1 = rs.length := by have := i.2; simp at this; omega
                have hget : (rs ++ [v]).get i = v := by simp [List.get_eq_getElem, hieq]
                dsimp only; rw [hget]; exact Submodule.mem_sup_right (Submodule.subset_span rfl)
  unfold isLinIndepFin
  have hm := hmain rows
  cases hres : rows.foldl (fun st v => st.bind (echelonInsertFin S.addT S.mulT S.zeroQ S.oneQ · v)) (some []) with
  | none =>
    rw [hres] at hm; dsimp only at hm
    exact ⟨by simp, fun h => absurd h hm⟩
  | some pivs =>
    rw [hres] at hm; dsimp only at hm
    exact ⟨fun _ => hm.1, fun _ => rfl⟩

theorem enumIncTuples_spec (M : ℕ) : ∀ (r start : ℕ),
    (enumIncTuples M r start).Nodup ∧
    (enumIncTuples M r start).length ≤ M ^ r ∧
    ∀ l : List (Fin M), l ∈ enumIncTuples M r start ↔
      l.length = r ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, start ≤ x.1
  | 0, start => by
    refine ⟨List.nodup_singleton _, by simp [enumIncTuples], fun l => ?_⟩
    cases l <;> simp [enumIncTuples]
  | r + 1, start => by
    have ih := fun s => enumIncTuples_spec M r s
    unfold enumIncTuples
    have hmem : ∀ l : List (Fin M),
        l ∈ ((List.finRange M).filter fun x => decide (start ≤ x.1)).flatMap (fun x =>
          (enumIncTuples M r (x.1 + 1)).map (x :: ·)) ↔
        l.length = r + 1 ∧ l.Pairwise (· < ·) ∧ ∀ x ∈ l, start ≤ x.1 := fun l => by
      simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_map]
      constructor
      · rintro ⟨x, hx, t, ht, rfl⟩
        obtain ⟨htlen, htpw, htge⟩ := (ih (x.1 + 1)).2.2 t |>.1 ht
        refine ⟨by simp [htlen], List.pairwise_cons.2 ⟨fun y hy => ?_, htpw⟩, fun y hy => ?_⟩
        · have := htge y hy; exact Nat.lt_of_succ_le this
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · have := htge y hy; omega
      · rintro ⟨hlen, hpw, hge⟩
        cases l with
        | nil => simp at hlen
        | cons x t =>
          rw [List.pairwise_cons] at hpw
          refine ⟨x, hge x List.mem_cons_self, t, (ih (x.1 + 1)).2.2 t |>.2 ?_, rfl⟩
          exact ⟨by simpa using hlen, hpw.2, fun y hy => hpw.1 y hy⟩
    have hnd : (((List.finRange M).filter fun x => decide (start ≤ x.1)).flatMap fun x =>
        (enumIncTuples M r (x.1 + 1)).map (x :: ·)).Nodup := by
      refine List.nodup_flatMap.2 ⟨fun x _ => (ih (x.1 + 1)).1.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
      refine ((List.nodup_finRange M).filter _).imp_of_mem fun {x₁ x₂} _ _ hne l hl1 hl2 => ?_
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hl1
      obtain ⟨_, _, h2⟩ := List.mem_map.1 hl2
      exact hne (List.cons.inj h2).1.symm
    have hlen : (((List.finRange M).filter fun x => decide (start ≤ x.1)).flatMap fun x =>
        (enumIncTuples M r (x.1 + 1)).map (x :: ·)).length ≤ M ^ (r + 1) := by
      have hflat : ∀ (xs : List (Fin M)),
          (xs.flatMap fun x => (enumIncTuples M r (x.1 + 1)).map (x :: ·)).length ≤ xs.length * M ^ r := by
        intro xs; induction xs with
        | nil => simp
        | cons x xs ihxs =>
          simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
          have h1 := (ih (x.1 + 1)).2.1
          nlinarith
      refine (hflat _).trans ?_
      have hfl : ((List.finRange M).filter fun x => decide (start ≤ x.1)).length ≤ M :=
        (List.length_filter_le _ _).trans (by simp)
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ hfl
    exact ⟨hnd, hlen, hmem⟩

theorem enumSimplices_spec {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    (G : VerifiedProjGeom n Lb S) (m : ℕ) :
    letI := G.hp
    (enumSimplices S m).Nodup ∧
    (enumSimplices S m).length ≤ M ^ m ∧
    ∀ C : List (Fin M), C ∈ enumSimplices S m ↔
      C.length = m ∧ C.Pairwise (· < ·) ∧
        LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)) := by
  have := G.hp
  obtain ⟨hnd, hlen, hmem⟩ := enumIncTuples_spec M m 0
  refine ⟨hnd.filter _, (List.length_filter_le _ _).trans hlen, fun C => ?_⟩
  simp only [enumSimplices, List.mem_filter, hmem, Nat.zero_le, implies_true, and_true,
    isLinIndepFin_iff G]
  have hmap_li : LinearIndependent (GaloisField S.p S.e)
      (fun i : Fin (C.map S.cvec).length => fun j => G.eK ((C.map S.cvec).get i j)) ↔
      LinearIndependent (GaloisField S.p S.e)
        (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)) := by
    let e : Fin (C.map S.cvec).length ≃ Fin C.length := finCongr (List.length_map S.cvec)
    constructor
    · intro h
      have h1 := h.comp e.symm e.symm.injective
      convert h1 using 1; ext i j; simp [e, List.get_eq_getElem]
    · intro h
      have h1 := h.comp e e.injective
      convert h1 using 1; ext i j; simp [e, List.get_eq_getElem]
  rw [hmap_li, and_assoc]

/-! ## 3. Simplex linear form evaluation -/

theorem eval_sumSLPs {M : ℕ} (xs : List (SLP M)) (x : Fin M → ℂ) :
    (sumSLPs xs).eval x = ∑ j : Fin xs.length, (xs.get j).eval x := by
  unfold sumSLPs
  rw [ComplexA4Bridge.eval_vdmCurveAt]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Canonical `K`-vector representative `cvec_K(P)` (`= G.eK ∘ S.cvec (G.ι.symm P)`). -/
def cvecK {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime] (G : VerifiedProjGeom n Lb S)
    (P : ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) :
    Fin S.d → GaloisField S.p S.e :=
  fun j => G.eK (S.cvec (G.ι.symm P) j)

theorem cvecK_rep {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime] (G : VerifiedProjGeom n Lb S)
    (P : ℙ (GaloisField S.p S.e) (Fin S.d → GaloisField S.p S.e)) :
    ∃ h : cvecK G P ≠ 0, Projectivization.mk _ (cvecK G P) h = P := by
  unfold cvecK
  exact ⟨G.hcvec_ne (G.ι.symm P), by rw [← G.hι_mk (G.ι.symm P), G.ι.apply_symm_apply]⟩

/-- Symmetric `m`-simplex linear form `ℓ_C^{(θ)}(y)` evaluated on `y : Fin M → ℂ`. -/
def simplexLinVal {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime] (G : VerifiedProjGeom n Lb S) (θ : (GaloisField S.p S.e)ˣ →* ℂˣ)
    (m : ℕ) (C : List (Fin M)) (hC : C.length = m)
    (hli : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
    (y : Fin M → ℂ) : ℂ :=
  if hm : 0 < m then
    letI : DecidableEq (GaloisField S.p S.e) := Classical.decEq _
    letI : Fintype (GaloisField S.p S.e) := Fintype.ofFinite _
    ((S.q - 1 : ℂ)⁻¹) * ∑ c : Fin m → (GaloisField S.p S.e)ˣ,
      (((θ (∏ i : Fin m, c i))⁻¹ : ℂˣ) : ℂ) *
        y (G.ι.symm (Projectivization.mk _
          (∑ i : Fin m, (c i : GaloisField S.p S.e) • fun j => G.eK (S.cvec (C.get ⟨i.1, by omega⟩) j))
          (by
            intro h0
            have hzero := Fintype.linearIndependent_iff.1 hli
              (fun i : Fin C.length => (c ⟨i.1, by omega⟩ : GaloisField S.p S.e)) (by
                convert h0 using 1
                refine Finset.sum_bij (fun i _ => (⟨i.1, by omega⟩ : Fin m)) (fun _ _ => Finset.mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                  (fun _ _ => rfl))
            exact (c ⟨0, hm⟩).ne_zero (hzero ⟨0, by omega⟩))))
  else 0

/-- Relating `simplexFactorVdmSLP` at any `m`-th root `ζ` (`ζ ^ m = 1`) to `simplexLinVal` with
`θ = chiZeta primU _ ζ`. -/
theorem eval_simplexFactorVdmSLP {M n : ℕ} {Lb : Fin M → Fin M → Fin M → Bool} {S : ProjSpaceData M}
    [Fact S.p.Prime] (G : VerifiedProjGeom n Lb S) (hM : 0 < M) (m : ℕ) (hm : 1 ≤ m)
    (hmdvd : m ∣ S.q - 1) (ζ : ℂ) (hζ0 : ζ ≠ 0) (hζm : ζ ^ m = 1)
    (u w t : ℤ) (C : List (Fin M)) (hC : C.length = m)
    (hli : LinearIndependent (GaloisField S.p S.e) (fun i : Fin C.length => fun j => G.eK (S.cvec (C.get i) j)))
    (x : Fin M → ℂ) :
    let prim := findPrimElemFin S
    let hprim := findPrimElemFin_spec G
    let primU : (GaloisField S.p S.e)ˣ := Units.mk0 (G.eK prim) hprim.1
    have hprim_gen : Subgroup.zpowers primU = ⊤ := by
      have hcardK : Nat.card (GaloisField S.p S.e) = S.q := by
        rw [GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      have hcardU : Nat.card (GaloisField S.p S.e)ˣ = S.q - 1 := by rw [Nat.card_units, hcardK]
      rw [eq_top_iff]; intro u _
      have h1 : Nat.card (Subgroup.zpowers primU) = Nat.card (GaloisField S.p S.e)ˣ := by
        rw [Nat.card_zpowers, hprim.2, hcardU]
      have htop := Subgroup.eq_top_of_card_eq (Subgroup.zpowers primU) h1
      rw [htop]; trivial
    have hζq : ζ ^ Nat.card (GaloisField S.p S.e)ˣ = 1 := by
      have hcardU : Nat.card (GaloisField S.p S.e)ˣ = S.q - 1 := by
        rw [Nat.card_units, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
      rw [hcardU]; obtain ⟨k, hk⟩ := hmdvd; rw [hk, pow_mul, hζm, one_pow]
    let θ := ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq
    let y : Fin M → ℂ := fun P => (ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).eval x
    (∑ r : Fin m, ((simplexFactorVdmSLP S hM prim m u w t C).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) =
      simplexLinVal G θ m C hC hli y := by
  classical
  let K := GaloisField S.p S.e
  let _ : Fintype K := Fintype.ofFinite K
  intro prim hprim primU hprim_gen hζq θ y
  have hcardK : Fintype.card K = S.q := by
    rw [Fintype.card_eq_nat_card, GaloisField.card S.p S.e (by have := G.he; omega), G.hq]
  have hcardU : Fintype.card Kˣ = S.q - 1 := by rw [Fintype.card_units, hcardK]
  have hq2 : 2 ≤ S.q := by
    have hp2 : 2 ≤ S.p := G.hp.out.two_le
    rw [← G.hq]; exact hp2.trans (Nat.le_self_pow (by have := G.he; omega) S.p)
  set primPows := (List.range (S.q - 1)).map (powFinQ S.mulT S.oneQ prim)
  have hpp_len : primPows.length = S.q - 1 := by simp [primPows]
  have hpp_get : ∀ e : Fin (S.q - 1), G.eK (primPows.getD e.1 S.oneQ) = (primU : K) ^ e.1 := fun e => by
    rw [List.getD_eq_getElem _ _ (by rw [hpp_len]; exact e.2)]
    simp [primPows, powFinQ_spec G, primU]
  cases C with
  | nil => simp at hC; omega
  | cons p0 rest =>
    have hrest_len : rest.length = m - 1 := by simp at hC; omega
    set pairs := simplexCombAux S primPows m rest [(0, S.cvec p0)]
    have hm0 : m ≠ 0 := by omega
    have hLHS_pairs : (∑ r : Fin m, ((simplexFactorVdmSLP S hM prim m u w t (p0 :: rest)).getD r.1 ⟨[.const 0]⟩).eval x * ζ ^ r.1) =
        (pairs.map fun p => y (findPointOfVecFin S p.2 hM) * ζ ^ ((m - p.1 % m) % m)).sum := by
      have hterm_r : ∀ r : Fin m,
          ((simplexFactorVdmSLP S hM prim m u w t (p0 :: rest)).getD r.1 ⟨[.const 0]⟩).eval x =
            ((pairs.filter fun p => p.1 == (m - r.1) % m).map fun p => y (findPointOfVecFin S p.2 hM)).sum := fun r => by
        unfold simplexFactorVdmSLP simplexTerms
        rw [ite_eq_right hm0]
        dsimp only
        rw [List.getD_eq_getElem _ _ (by simp [r.2])]
        simp only [List.getElem_map, List.getElem_range]
        rw [eval_sumSLPs, ← List.sum_ofFn]
        have hmap_eq : List.ofFn (fun j : Fin (((pairs.filter fun p => p.1 == (m - r.1) % m).map
            fun p => findPointOfVecFin S p.2 hM).map fun P => ((List.finRange M).map
              fun P => ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).getD P.1 ⟨[.const 0]⟩).length =>
            ((((pairs.filter fun p => p.1 == (m - r.1) % m).map fun p => findPointOfVecFin S p.2 hM).map
              fun P => ((List.finRange M).map
                fun P => ComplexA4Bridge.vdmCurveAt (ComplexA4Bridge.powBase M P) u w t).getD P.1 ⟨[.const 0]⟩).get j).eval x) =
            (pairs.filter fun p => p.1 == (m - r.1) % m).map fun p => y (findPointOfVecFin S p.2 hM) := by
          apply List.ext_getElem (by simp)
          intro i h1 h2
          simp only [List.getElem_ofFn, List.get_eq_getElem, List.getElem_map]
          set P := findPointOfVecFin S ((pairs.filter fun p => p.1 == (m - r.1) % m)[i]'(by simpa using h2)).2 hM
          rw [List.getD_eq_getElem _ _ (by simp [P.2])]
          simp [y]
        rw [hmap_eq]
      simp_rw [hterm_r]
      have hp_lt : ∀ (l : List (Fin M)) (acc : List (ℕ × (Fin S.d → Fin S.q))),
          (∀ p ∈ acc, p.1 < m) → ∀ p ∈ simplexCombAux S primPows m l acc, p.1 < m := by
        intro l; induction l with
        | nil => intro acc h; exact h
        | cons q qs ih =>
          intro acc _
          refine ih _ fun p hp => ?_
          obtain ⟨a, _, hp'⟩ := List.mem_flatMap.1 hp
          rcases a with ⟨r0, v0⟩
          obtain ⟨e, _, rfl⟩ := List.mem_map.1 hp'
          exact Nat.mod_lt _ (by omega)
      have hp_lt' : ∀ p ∈ pairs, p.1 < m := hp_lt rest [(0, S.cvec p0)] (by simp; omega)
      have hmul_sum : ∀ (l : List (ℕ × (Fin S.d → Fin S.q))) (c : ℂ),
          (l.map fun p => y (findPointOfVecFin S p.2 hM)).sum * c =
            (l.map fun p => y (findPointOfVecFin S p.2 hM) * c).sum := by
        intro l c; induction l with | nil => simp | cons a t ih => simp [add_mul, ih]
      simp_rw [hmul_sum]
      have hswap : ∀ l : List (ℕ × (Fin S.d → Fin S.q)), (∀ p ∈ l, p.1 < m) →
          (∑ r : Fin m, ((l.filter fun p => p.1 == (m - r.1) % m).map
            fun p => y (findPointOfVecFin S p.2 hM) * ζ ^ r.1).sum) =
          (l.map fun p => y (findPointOfVecFin S p.2 hM) * ζ ^ ((m - p.1 % m) % m)).sum := by
        intro l hl; induction l with
        | nil => simp
        | cons p t ih =>
          have hp : p.1 < m := hl p List.mem_cons_self
          have iht := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
          simp only [List.filter_cons, List.map_cons, List.sum_cons, ← iht]
          have hsplit : ∀ r : Fin m,
              ((if (p.1 == (m - r.1) % m) = true then p :: t.filter fun p => p.1 == (m - r.1) % m
                else t.filter fun p => p.1 == (m - r.1) % m).map
                  fun q => y (findPointOfVecFin S q.2 hM) * ζ ^ r.1).sum =
              (if p.1 = (m - r.1) % m then y (findPointOfVecFin S p.2 hM) * ζ ^ r.1 else 0) +
              ((t.filter fun q => q.1 == (m - r.1) % m).map
                fun q => y (findPointOfVecFin S q.2 hM) * ζ ^ r.1).sum := fun r => by
            by_cases h : p.1 = (m - r.1) % m <;> simp [h]
          simp_rw [hsplit, Finset.sum_add_distrib]
          congr 1
          let r0 : Fin m := ⟨(m - p.1 % m) % m, Nat.mod_lt _ (by omega)⟩
          rw [Finset.sum_eq_single r0]
          · have hr0 : p.1 = (m - r0.1) % m := by
              dsimp only [r0]
              rw [Nat.mod_eq_of_lt hp]
              by_cases hp0 : p.1 = 0
              · rw [hp0]; simp
              · rw [Nat.mod_eq_of_lt (by omega : m - p.1 < m), show m - (m - p.1) = p.1 by omega,
                  Nat.mod_eq_of_lt hp]
            rw [ite_eq_left hr0]
          · intro r _ hne
            have hne' : p.1 ≠ (m - r.1) % m := fun heq => hne (Fin.ext (by
              dsimp only [r0]
              rw [Nat.mod_eq_of_lt hp, heq]
              by_cases hr0' : r.1 = 0
              · rw [hr0', Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
              · rw [Nat.mod_eq_of_lt (by omega : m - r.1 < m), show m - (m - r.1) = r.1 by omega,
                  Nat.mod_eq_of_lt r.2]))
            simp [hne']
          · intro h; exact absurd (Finset.mem_univ r0) h
      exact hswap pairs hp_lt'
    rw [hLHS_pairs]
    have haux_sum : ∀ (l : List (Fin M)) (acc : List (ℕ × (Fin S.d → Fin S.q)))
        (F : (ℕ × (Fin S.d → Fin S.q)) → ℂ),
        (∀ a ∈ acc, a.1 < m) →
        ((simplexCombAux S primPows m l acc).map F).sum =
          (acc.map fun a =>
            ∑ e : Fin l.length → Fin (S.q - 1),
              F ((a.1 + ∑ i : Fin l.length, (e i).1) % m,
                 fun j => (List.finRange l.length).foldl (fun accJ i =>
                   S.addT accJ (S.mulT (primPows.getD (e i).1 S.oneQ) (S.cvec (l.get i) j))) (a.2 j))).sum := by
      intro l
      induction l with
      | nil =>
        intro acc F hacc
        simp only [simplexCombAux]
        congr 1; refine List.map_congr_left fun a ha => ?_
        simp only [List.length_nil, Fintype.sum_unique, Finset.univ_eq_empty, Finset.sum_empty,
          add_zero, List.finRange_zero, List.foldl_nil, Nat.mod_eq_of_lt (hacc a ha)]
      | cons q qs ih =>
        intro acc F _
        simp only [simplexCombAux]
        have hsum_flatMap : ∀ {α : Type} (xs : List α) (g : α → List ℂ),
            (xs.flatMap g).sum = (xs.map fun a => (g a).sum).sum := by
          intro α xs g; induction xs with
          | nil => simp
          | cons a t iht => simp [List.flatMap_cons, List.sum_append, iht]
        rw [ih _ F (fun p hp => by
          obtain ⟨a, _, hp'⟩ := List.mem_flatMap.1 hp
          rcases a with ⟨r0, v0⟩
          obtain ⟨e, _, rfl⟩ := List.mem_map.1 hp'
          exact Nat.mod_lt _ (by omega)),
          List.map_flatMap, hsum_flatMap]
        congr 1; refine List.map_congr_left fun a _ => ?_
        have hofFn : ∀ (n : ℕ) (g : ℕ → ℂ), ((List.range n).map g).sum = ∑ i : Fin n, g i.1 := fun n g => by
          rw [← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp
        rw [List.map_map, hofFn]
        dsimp only [Function.comp_apply]
        rw [Fintype.sum_equiv (finCongr hpp_len)
          (fun e0 : Fin primPows.length => ∑ eRest : Fin qs.length → Fin (S.q - 1),
            F (((a.1 + e0.1) % m + ∑ i : Fin qs.length, (eRest i).1) % m,
              fun j => (List.finRange qs.length).foldl (fun accJ i =>
                S.addT accJ (S.mulT (primPows.getD (eRest i).1 S.oneQ) (S.cvec (qs.get i) j)))
                (S.addT (a.2 j) (S.mulT (primPows.getD e0.1 S.oneQ) (S.cvec q j)))))
          (fun e0 : Fin (S.q - 1) => ∑ eRest : Fin qs.length → Fin (S.q - 1),
            F (((a.1 + e0.1) % m + ∑ i : Fin qs.length, (eRest i).1) % m,
              fun j => (List.finRange qs.length).foldl (fun accJ i =>
                S.addT accJ (S.mulT (primPows.getD (eRest i).1 S.oneQ) (S.cvec (qs.get i) j)))
                (S.addT (a.2 j) (S.mulT (primPows.getD e0.1 S.oneQ) (S.cvec q j)))))
          (fun _ => rfl)]
        let eSplit : (Fin (q :: qs).length → Fin (S.q - 1)) ≃ (Fin (S.q - 1) × (Fin qs.length → Fin (S.q - 1))) :=
          { toFun := fun e => (e ⟨0, by simp⟩, fun i => e i.succ)
            invFun := fun p i => Fin.cases p.1 p.2 i
            left_inv := fun e => funext fun i => by cases i using Fin.cases <;> rfl
            right_inv := fun ⟨e0, eR⟩ => rfl }
        rw [← Fintype.sum_prod_type', Fintype.sum_equiv eSplit.symm _ _ fun ⟨e0, eR⟩ => ?_]
        congr 1; ext1
        · rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          apply congrArg (· % m); apply congrArg (a.1 + ·)
          change e0.1 + ∑ i : Fin qs.length, (eR i).1 =
            ∑ i : Fin (qs.length + 1), (Fin.cases (motive := fun _ => Fin (S.q - 1)) e0 eR i).1
          rw [Fin.sum_univ_succ]; rfl
        · funext j
          change (List.finRange qs.length).foldl _ _ =
            (List.finRange (qs.length + 1)).foldl
              (fun accJ i => S.addT accJ (S.mulT (primPows.getD (Fin.cases (motive := fun _ => Fin (S.q - 1)) e0 eR i).1 S.oneQ) (S.cvec ((q :: qs).get i) j)))
              (a.2 j)
          rw [List.finRange_succ, List.foldl_cons, List.foldl_map]
          rfl
    have hpow_neg : ∀ k : ℕ, ζ ^ ((m - k % m) % m) = (ζ ^ k)⁻¹ := fun k => by
      have hdiv : ζ ^ (k % m) = ζ ^ k := by
        have := Nat.div_add_mod k m
        calc ζ ^ (k % m) = (ζ ^ m) ^ (k / m) * ζ ^ (k % m) := by rw [hζm, one_pow, one_mul]
          _ = ζ ^ (m * (k / m) + k % m) := by rw [← pow_mul, ← pow_add]
          _ = ζ ^ k := by rw [this]
      rw [← hdiv]
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_add]
      by_cases hk0 : k % m = 0
      · simp [hk0]
      · have hlt : k % m < m := Nat.mod_lt k (by omega)
        rw [Nat.mod_eq_of_lt (by omega : m - k % m < m), show m - k % m + k % m = m by omega, hζm]
    rw [haux_sum rest [(0, S.cvec p0)] _ (by simp; omega)]
    simp only [List.map_singleton, List.sum_singleton, zero_add]
    have hfold_eK : ∀ (e : Fin rest.length → Fin (S.q - 1)) (j : Fin S.d),
        G.eK ((List.finRange rest.length).foldl (fun accJ i =>
          S.addT accJ (S.mulT (primPows.getD (e i).1 S.oneQ) (S.cvec (rest.get i) j))) (S.cvec p0 j)) =
        G.eK (S.cvec p0 j) + ∑ i : Fin rest.length, (primU : K) ^ (e i).1 * G.eK (S.cvec (rest.get i) j) := by
      intro e j
      have hgen : ∀ (idxs : List (Fin rest.length)) (init : Fin S.q),
          G.eK (idxs.foldl (fun accJ i =>
            S.addT accJ (S.mulT (primPows.getD (e i).1 S.oneQ) (S.cvec (rest.get i) j))) init) =
          G.eK init + (idxs.map fun i => (primU : K) ^ (e i).1 * G.eK (S.cvec (rest.get i) j)).sum := by
        intro idxs; induction idxs with
        | nil => intro init; simp
        | cons i is ih =>
          intro init
          simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, G.eK_add, G.eK_mul, hpp_get]
          ring
      rw [hgen, ← List.ofFn_eq_map, List.sum_ofFn]
    have hθ_pow : ∀ r : ℕ, (((θ (primU ^ r))⁻¹ : ℂˣ) : ℂ) = (ζ ^ r)⁻¹ := fun r => by
      rw [Units.val_inv_eq_inv_val]
      congr 1
      exact ComplexA4Bridge.chiZeta_apply_pow primU hprim_gen ζ hζ0 hζq r
    have hθ_m : ∀ u : Kˣ, θ (u ^ m) = 1 := fun u => by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hprim_gen ▸ Subgroup.mem_top u)
      apply Units.ext
      rw [← hk, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
      have h1 : θ (primU ^ m) = 1 := Units.ext (by
        change ((ComplexA4Bridge.chiZeta primU hprim_gen ζ hζ0 hζq (primU ^ m) : ℂˣ) : ℂ) = 1
        rw [ComplexA4Bridge.chiZeta_apply_pow]; exact hζm)
      rw [map_zpow, h1, one_zpow]
    unfold simplexLinVal
    rw [dite_eq_left (by omega : 0 < m)]
    let eU : Fin (S.q - 1) ≃ Kˣ :=
      Equiv.ofBijective (fun r : Fin (S.q - 1) => primU ^ r.1)
        (by
          rw [Fintype.bijective_iff_injective_and_card, Fintype.card_fin, hcardU]
          refine ⟨fun a b hab => ?_, rfl⟩
          dsimp only at hab
          have h2 : primU ^ ((a.1 : ℤ) - (b.1 : ℤ)) = 1 := by
            rw [zpow_sub, zpow_natCast, zpow_natCast, hab, mul_inv_cancel]
          obtain ⟨k, hk⟩ := orderOf_dvd_iff_zpow_eq_one.2 h2
          rw [hprim.2] at hk
          have ha := a.2; have hb := b.2
          have hk0 : k = 0 := by nlinarith
          subst hk0; simp at hk
          exact Fin.ext (by omega))
    let eC : (Fin m → Kˣ) ≃ (Kˣ × (Fin rest.length → Fin (S.q - 1))) :=
      { toFun := fun c => (c ⟨0, by omega⟩, fun i => eU.symm ((c ⟨0, by omega⟩)⁻¹ * c ⟨i.1 + 1, by omega⟩))
        invFun := fun p i =>
          if hi : i.1 = 0 then p.1 else p.1 * eU (p.2 ⟨i.1 - 1, by have := i.2; omega⟩)
        left_inv := fun c => funext fun i => by
          dsimp only; split_ifs with hi
          · have : i = ⟨0, by omega⟩ := Fin.ext hi; rw [this]
          · simp [show (⟨(i.1 - 1) + 1, by have := i.2; omega⟩ : Fin m) = i from Fin.ext (by dsimp; omega)]
        right_inv := fun ⟨c0, f⟩ => Prod.ext (by simp) (funext fun i => by simp) }
    rw [Fintype.sum_equiv eC _ (fun p =>
      (((θ (∏ i : Fin rest.length, primU ^ (p.2 i).1))⁻¹ : ℂˣ) : ℂ) *
        y (findPointOfVecFin S (fun j => (List.finRange rest.length).foldl (fun accJ i =>
          S.addT accJ (S.mulT (primPows.getD (p.2 i).1 S.oneQ) (S.cvec (rest.get i) j))) (S.cvec p0 j)) hM))
      fun c => ?_]
    · rw [Fintype.sum_prod_type]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, hcardU, nsmul_eq_mul, ← mul_assoc,
        Nat.cast_sub (by omega : 1 ≤ S.q), Nat.cast_one,
        inv_mul_cancel₀ (sub_ne_zero.2 (by exact_mod_cast (by omega : S.q ≠ 1))), one_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.prod_pow_eq_pow_sum, hθ_pow, Nat.mod_mod, hpow_neg, mul_comm]
    · dsimp only [eC]
      set c0 := c ⟨0, by omega⟩
      set e := fun i : Fin rest.length => eU.symm (c0⁻¹ * c ⟨i.1 + 1, by omega⟩)
      have he_val : ∀ i : Fin rest.length, primU ^ (e i).1 = c0⁻¹ * c ⟨i.1 + 1, by omega⟩ := fun i =>
        eU.apply_symm_apply _
      have hprod_c : θ (∏ i : Fin m, c i) = θ (∏ i : Fin rest.length, primU ^ (e i).1) := by
        have hsplit : (∏ i : Fin m, c i) = c0 ^ m * ∏ i : Fin rest.length, (c0⁻¹ * c ⟨i.1 + 1, by omega⟩) := by
          have hm1 : m = rest.length + 1 := by omega
          have h1 : (∏ i : Fin m, c i) = c0 * ∏ i : Fin rest.length, c ⟨i.1 + 1, by omega⟩ := by
            have := Finset.mul_prod_erase Finset.univ c (Finset.mem_univ ⟨0, by omega⟩)
            rw [← this]; congr 1
            refine Finset.prod_bij (fun i hi => ⟨i.1 - 1, by
              have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 hi).1
              have : i.1 ≠ 0 := fun h => hne (Fin.ext h); have := i.2; omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun i₁ h1 i₂ h2 h => by
                have h1' : i₁.1 ≠ 0 := fun hz => (Finset.mem_erase.1 h1).1 (Fin.ext hz)
                have h2' : i₂.1 ≠ 0 := fun hz => (Finset.mem_erase.1 h2).1 (Fin.ext hz)
                have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨j.1 + 1, by omega⟩, Finset.mem_erase.2
                ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
                Fin.ext (Nat.add_sub_cancel j.1 1)⟩)
              (fun i hi => by
                have h1' : i.1 ≠ 0 := fun hz => (Finset.mem_erase.1 hi).1 (Fin.ext hz)
                congr 1; exact Fin.ext (by dsimp; omega))
          rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            show c0 ^ m = c0 ^ (rest.length + 1) from congrArg (c0 ^ ·) hm1,
            pow_succ', mul_assoc, ← mul_assoc (c0 ^ rest.length), ← mul_pow, mul_inv_cancel,
            one_pow, one_mul]
        simp_rw [he_val]
        rw [hsplit, map_mul, hθ_m c0, one_mul]
      rw [hprod_c]
      congr 2
      apply G.ι.injective
      have hvec_ne : (fun j => G.eK ((List.finRange rest.length).foldl (fun accJ i =>
          S.addT accJ (S.mulT (primPows.getD (e i).1 S.oneQ) (S.cvec (rest.get i) j))) (S.cvec p0 j))) ≠ 0 := by
        intro h0
        have hsum0 : (1 : K) • (fun j => G.eK (S.cvec p0 j)) +
            ∑ i : Fin rest.length, ((primU : K) ^ (e i).1) • (fun j => G.eK (S.cvec (rest.get i) j)) = 0 := by
          funext j; have := congrFun h0 j; rw [hfold_eK e j] at this
          simpa [Finset.sum_apply] using this
        have hcoeff0 := Fintype.linearIndependent_iff.1 hli
            (fun i : Fin (p0 :: rest).length => if hi : i.1 = 0 then 1 else (primU : K) ^ (e ⟨i.1 - 1, by have := i.2; simp at this; omega⟩).1)
            (by
              change (∑ i : Fin (rest.length + 1), _) = 0
              rw [Fin.sum_univ_succ]
              simpa [List.get_eq_getElem] using hsum0) ⟨0, by simp⟩
        simp at hcoeff0
      rw [G.ι.apply_symm_apply]
      change Projectivization.mk _ _ _ = G.ι (findPointOfVecFin S (fun j =>
        (List.finRange rest.length).foldl (fun accJ i =>
          S.addT accJ (S.mulT (primPows.getD (e i).1 S.oneQ) (S.cvec (rest.get i) j))) (S.cvec p0 j)) hM)
      rw [findPointOfVecFin_spec G _ hvec_ne hM, Projectivization.mk_eq_mk_iff]
      refine ⟨c0, funext fun j => ?_⟩
      rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, hfold_eK e j, Finset.sum_apply]
      have hsplit_s : (∑ i : Fin m, (c i : K) * G.eK (S.cvec ((p0 :: rest).get ⟨i.1, by omega⟩) j)) =
          (c0 : K) * G.eK (S.cvec p0 j) +
            ∑ i : Fin rest.length, (c ⟨i.1 + 1, by omega⟩ : K) * G.eK (S.cvec (rest.get i) j) := by
        have := Finset.add_sum_erase Finset.univ
          (fun i : Fin m => (c i : K) * G.eK (S.cvec ((p0 :: rest).get ⟨i.1, by omega⟩) j))
          (Finset.mem_univ ⟨0, by omega⟩)
        rw [← this]; congr 1
        refine Finset.sum_bij (fun i hi => ⟨i.1 - 1, by
          have hne : i ≠ ⟨0, by omega⟩ := (Finset.mem_erase.1 hi).1
          have : i.1 ≠ 0 := fun h => hne (Fin.ext h); have := i.2; omega⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun i₁ h1 i₂ h2 h => by
            have h1' : i₁.1 ≠ 0 := fun hz => (Finset.mem_erase.1 h1).1 (Fin.ext hz)
            have h2' : i₂.1 ≠ 0 := fun hz => (Finset.mem_erase.1 h2).1 (Fin.ext hz)
            have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
          (fun k _ => ⟨⟨k.1 + 1, by omega⟩, Finset.mem_erase.2
            ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Finset.mem_univ _⟩,
            Fin.ext (Nat.add_sub_cancel k.1 1)⟩)
          (fun i hi => by
            have h1' : i.1 ≠ 0 := fun hz => (Finset.mem_erase.1 hi).1 (Fin.ext hz)
            have hi1 : (⟨(i.1 - 1) + 1, by have := i.2; omega⟩ : Fin m) = i := Fin.ext (by dsimp; omega)
            have hget : (p0 :: rest).get ⟨i.1, by omega⟩ = rest.get ⟨i.1 - 1, by have := i.2; omega⟩ := by
              have hfin : (⟨i.1, by omega⟩ : Fin (p0 :: rest).length) =
                  (⟨i.1 - 1, by have := i.2; omega⟩ : Fin rest.length).succ := Fin.ext (by dsimp; omega)
              rw [hfin]; rfl
            rw [hi1, hget])
      have he_valK : ∀ i : Fin rest.length, (c0 : K) * (primU : K) ^ (e i).1 = (c ⟨i.1 + 1, by omega⟩ : K) := fun i => by
        have h := congrArg Units.val (he_val i)
        simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val] at h
        rw [h, mul_inv_cancel_left₀ c0.ne_zero]
      rw [mul_add, Finset.mul_sum]
      simp_rw [← mul_assoc, he_valK]
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hsplit_s.symm

end SimplexEnumProofs

end GaloisGroups.E2E.Primitive

import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Defs
import GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Geom
import GaloisGroups.E2E.Geometry.YSymp

/-!
# Family `G5` Symplectic Coordinatization Completeness (`GaloisGroups.E2E.Primitive.PhaseD_AS.G5.Coord`)

Proves completeness of the greedy symplectic frame finder `findSympPairs?` (via `Geometry.YSymp`)
and the projective + Gram-diagonalized coordinatization `buildSympSpaceData?` (via
`Geometry.coord_complete` and `Geometry.labelOf_spec`), showing that any genuine symplectic polar
space `(Fin M, perp, line)` over `GaloisField 2 f` (`2 ≤ f`, `5 ≤ m`, `M ≤ n`) produces
`buildSympSpaceData? perp line = some S` with `verifySympSpaceB n M perp line S = true`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

/-! ## 1. Completeness of `findSympPairs?` -/

/-- Helper extracting the `i`-th (`1`-indexed) representative vector from a list of pairs. -/
private noncomputable def vecOfPairs {f m M : ℕ}
    (φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (L : List (Fin M × Fin M)) (i : ℕ) : Fin (2 * m) → GaloisField 2 f :=
  if h : (i - 1) / 2 < L.length then
    let pq := L.get ⟨(i - 1) / 2, h⟩
    (φ (if (i - 1) % 2 = 0 then pq.1 else pq.2)).rep
  else 0

private theorem vecOfPairs_eq_of_lt {f m M : ℕ}
    (φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (L : List (Fin M × Fin M)) (pq : Fin M × Fin M) {i : ℕ}
    (hi : 1 ≤ i) (hle : i ≤ 2 * L.length) :
    vecOfPairs φ (L ++ [pq]) i = vecOfPairs φ L i := by
  have hdiv : (i - 1) / 2 < L.length := by omega
  have hdiv' : (i - 1) / 2 < (L ++ [pq]).length := by simp; omega
  simp only [vecOfPairs, dif_pos hdiv, dif_pos hdiv', List.get_eq_getElem,
    List.getElem_append_left hdiv]

private theorem vecOfPairs_last_fst {f m M : ℕ}
    (φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (L : List (Fin M × Fin M)) (pq : Fin M × Fin M) :
    vecOfPairs φ (L ++ [pq]) (2 * L.length + 1) = (φ pq.1).rep := by
  have hdiv : (2 * L.length + 1 - 1) / 2 = L.length := by omega
  have hlt : (2 * L.length + 1 - 1) / 2 < (L ++ [pq]).length := by simp
  have hmod : (2 * L.length + 1 - 1) % 2 = 0 := by omega
  simp only [vecOfPairs, dite_eq_left, hlt, List.get_eq_getElem, hmod, ↓reduceIte]
  have heq : (L ++ [pq])[(2 * L.length + 1 - 1) / 2]'hlt = pq := by
    simp [hdiv]
  rw [heq]

private theorem vecOfPairs_last_snd {f m M : ℕ}
    (φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (L : List (Fin M × Fin M)) (pq : Fin M × Fin M) :
    vecOfPairs φ (L ++ [pq]) (2 * L.length + 2) = (φ pq.2).rep := by
  have hdiv : (2 * L.length + 2 - 1) / 2 = L.length := by omega
  have hlt : (2 * L.length + 2 - 1) / 2 < (L ++ [pq]).length := by simp; omega
  have hmod : ¬ (2 * L.length + 2 - 1) % 2 = 0 := by omega
  simp only [vecOfPairs, dite_eq_left, hlt, List.get_eq_getElem, if_neg hmod]
  have heq : (L ++ [pq])[(2 * L.length + 2 - 1) / 2]'hlt = pq := by
    trans (L ++ [pq])[L.length]'(by simp)
    · congr 1
    · simp
  rw [heq]

private theorem partialSymp_congr {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} {w₁ w₂ : ℕ → V} {t : ℕ}
    (h : Geometry.PartialSymp B w₁ t) (heq : ∀ i, 1 ≤ i → i ≤ t → w₁ i = w₂ i) :
    Geometry.PartialSymp B w₂ t :=
  ⟨fun i hi hit => by rw [← heq i hi hit]; exact h.1 i hi hit,
   fun i j hi hij hjt hnp => by rw [← heq i hi (by omega), ← heq j (by omega) hjt]; exact h.2.1 i j hi hij hjt hnp,
   fun i hi ho hit => by rw [← heq i hi (by omega), ← heq (i + 1) (by omega) hit]; exact h.2.2 i hi ho hit⟩

/-- `findSympPairs?` succeeds on any symplectic polar space of rank `m ≥ 1` and returns
`m` mutually orthogonal hyperbolic pairs forming a complete `Geometry.PartialSymp` family. -/
theorem findSympPairs?_spec {f m M : ℕ} (hm : 1 ≤ m)
    {perp : Fin M → Fin M → Bool}
    (φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (hperp : ∀ x y : Fin M, perp x y = true ↔
      stdSympEven (GaloisField 2 f) m (φ x).rep (φ y).rep = 0) :
    ∃ pairs : List (Fin M × Fin M),
      findSympPairs? perp = some pairs ∧
      pairs.length = m ∧
      Geometry.PartialSymp (stdSympEven (GaloisField 2 f) m) (vecOfPairs φ pairs) (2 * m) := by
  classical
  let K := GaloisField 2 f
  let B := stdSympEven K m
  have hB_alt : B.IsAlt := stdSympEven_isAlt K m
  have hB_nd : B.Nondegenerate := stdSympEven_nondeg K m
  have hM_ge : 2 * m ≤ M := by
    let emb : Fin (2 * m) → Fin M := fun j =>
      φ.symm (Projectivization.mk K (Pi.single j (1 : K)) (by
        intro h0; have := congrFun h0 j; simp at this))
    have hinj : Function.Injective emb := fun a b hab => by
      have hmk := φ.symm.injective hab
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk
      have ha := congrFun hc a
      simp only [Units.smul_def, Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_true, mul_one] at ha
      by_contra hne
      rw [if_neg hne] at ha
      simp at ha
    have hcard := Fintype.card_le_of_injective emb hinj
    simpa using hcard
  have hloop : ∀ fuel (acc : List (Fin M × Fin M)),
      acc.length ≤ m → m - acc.length < fuel →
      Geometry.PartialSymp B (vecOfPairs φ acc.reverse) (2 * acc.length) →
      ∃ pairs : List (Fin M × Fin M),
        findSympPairsLoop perp fuel acc = some pairs ∧
        pairs.length = m ∧
        Geometry.PartialSymp B (vecOfPairs φ pairs) (2 * m) := by
    intro fuel
    induction fuel with
    | zero => intro acc _ hfuel _; omega
    | succ fuel ih =>
      intro acc hlen hfuel hPS
      let orthAll : Fin M → Bool := fun w => acc.all fun pq => perp pq.1 w && perp pq.2 w
      have horth_iff : ∀ w : Fin M, orthAll w = true ↔
          ∀ i, 1 ≤ i → i ≤ 2 * acc.length → B (vecOfPairs φ acc.reverse i) (φ w).rep = 0 := by
        intro w
        simp only [orthAll, List.all_eq_true, Bool.and_eq_true, hperp]
        constructor
        · intro h i hi hit
          have hdiv : (i - 1) / 2 < acc.reverse.length := by simp; omega
          simp only [vecOfPairs, dif_pos hdiv]
          have hmem : acc.reverse.get ⟨(i - 1) / 2, hdiv⟩ ∈ acc := by
            rw [← List.mem_reverse]; exact List.get_mem _ _
          have hpq := h _ hmem
          split_ifs
          · exact hpq.1
          · exact hpq.2
        · intro h pq hpq
          have hmem : pq ∈ acc.reverse := List.mem_reverse.2 hpq
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
          have hj_len : j < acc.length := by simpa using hj
          have h1 := h (2 * j + 1) (by omega) (by omega)
          have h2 := h (2 * j + 2) (by omega) (by omega)
          have hdiv1 : (2 * j + 1 - 1) / 2 = j := by omega
          have hdiv2 : (2 * j + 1) / 2 = j := by omega
          have hmod1 : (2 * j + 1 - 1) % 2 = 0 := by omega
          have hmod2 : ¬ (2 * j + 2 - 1) % 2 = 0 := by omega
          simp only [vecOfPairs, dite_eq_left, (by omega : (2 * j + 1 - 1) / 2 < acc.reverse.length),
            List.get_eq_getElem, hmod1, ↓reduceIte] at h1
          simp only [vecOfPairs, dite_eq_left, (by omega : (2 * j + 2 - 1) / 2 < acc.reverse.length),
            List.get_eq_getElem, if_neg hmod2] at h2
          have h1' : B (φ acc.reverse[j].1).rep (φ w).rep = 0 := by simpa [hdiv1] using h1
          have h2' : B (φ acc.reverse[j].2).rep (φ w).rep = 0 := by simpa [hdiv2] using h2
          rw [hget] at h1' h2'
          exact ⟨h1', h2'⟩
      by_cases heq : acc.length = m
      · have hnone : (List.finRange M).find? orthAll = none := by
          rw [List.find?_eq_none]
          intro w _ hw
          have hall := (horth_iff w).1 hw
          rw [heq] at hall hPS
          have hli := Geometry.li_of_partial hB_alt hPS
          haveI : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
          have hspan : Submodule.span K (Set.range fun i : Fin (2 * m) =>
              vecOfPairs φ acc.reverse (i.1 + 1)) = ⊤ :=
            hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, Module.finrank_fin_fun])
          have hzero : (φ w).rep = 0 := by
            apply hB_nd.1
            intro u
            have hu : u ∈ Submodule.span K (Set.range fun i : Fin (2 * m) =>
                vecOfPairs φ acc.reverse (i.1 + 1)) := by rw [hspan]; trivial
            rw [Geometry.B_swap hB_alt]
            refine neg_eq_zero.2 (Submodule.span_induction
              (p := fun u _ => B u (φ w).rep = 0) ?_ ?_ ?_ ?_ hu)
            · rintro _ ⟨i, rfl⟩
              exact hall (i.1 + 1) (by omega) (by omega)
            · exact LinearMap.BilinForm.zero_left _
            · intro x y _ _ hx hy; rw [LinearMap.BilinForm.add_left, hx, hy, add_zero]
            · intro a x _ hx; rw [LinearMap.BilinForm.smul_left, hx, mul_zero]
          exact (φ w).rep_ne_zero hzero
        have hne_empty : acc.isEmpty = false := by
          cases acc with
          | nil => simp at heq; omega
          | cons _ _ => rfl
        refine ⟨acc.reverse, ?_, by simp [heq], by rwa [heq] at hPS⟩
        simp only [findSympPairsLoop]
        change (match (List.finRange M).find? orthAll with | none => _ | some _ => _) = _
        rw [hnone, hne_empty]
        rfl
      · have hlt : acc.length < m := lt_of_le_of_ne hlen heq
        obtain ⟨v, hv0, hv_orth⟩ := Geometry.ext_odd hB_alt hB_nd hPS
          (by rw [Module.finrank_fin_fun]; omega)
        let w₀ : Fin M := φ.symm (Projectivization.mk K v hv0)
        have hw₀_orth : orthAll w₀ = true := by
          rw [horth_iff]
          intro i hi hit
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (φ w₀).rep v (φ w₀).rep_ne_zero hv0).1
            (by rw [Projectivization.mk_rep]; exact φ.apply_symm_apply _)
          rw [← hc, Units.smul_def, LinearMap.BilinForm.smul_right, hv_orth i hi hit, mul_zero]
        rcases hf1 : (List.finRange M).find? orthAll with _ | pi
        · exfalso; exact absurd hw₀_orth (List.find?_eq_none.1 hf1 w₀ (List.mem_finRange w₀))
        · have hpi_orth : orthAll pi = true := List.find?_some (p := orthAll) hf1
          let w₁ : ℕ → (Fin (2 * m) → K) :=
            Function.update (vecOfPairs φ acc.reverse) (2 * acc.length + 1) (φ pi).rep
          have hPS1 : Geometry.PartialSymp B w₁ (2 * acc.length + 1) :=
            Geometry.partial_step hPS (Or.inl ⟨by omega, (φ pi).rep_ne_zero, (horth_iff pi).1 hpi_orth⟩)
          obtain ⟨v', hv'_orth, hv'_ne⟩ := Geometry.ext_even hB_alt hB_nd hPS1 (by omega)
            (by rw [Module.finrank_fin_fun]; omega)
          have hv'0 : v' ≠ 0 := fun h0 => hv'_ne (by rw [h0, map_zero])
          let w' : Fin M := φ.symm (Projectivization.mk K v' hv'0)
          obtain ⟨c', hc'⟩ := (Projectivization.mk_eq_mk_iff K (φ w').rep v' (φ w').rep_ne_zero hv'0).1
            (by rw [Projectivization.mk_rep]; exact φ.apply_symm_apply _)
          have hw'_orth : orthAll w' = true := by
            rw [horth_iff]
            intro i hi hit
            have hw1i : w₁ i = vecOfPairs φ acc.reverse i :=
              Function.update_of_ne (by omega) _ _
            rw [← hc', Units.smul_def, LinearMap.BilinForm.smul_right, ← hw1i,
              hv'_orth i hi (by omega), mul_zero]
          have hw'_nperp : perp pi w' = false := by
            rw [Bool.eq_false_iff, ne_eq, hperp]
            intro h0
            rw [← hc', Units.smul_def, LinearMap.BilinForm.smul_right] at h0
            have hbv : B (φ pi).rep v' = 0 := (mul_eq_zero.1 h0).resolve_left c'.ne_zero
            have hw1p : w₁ (2 * acc.length + 1) = (φ pi).rep := Function.update_self _ _ _
            exact hv'_ne (by rw [hw1p]; exact hbv)
          rcases hf2 : (List.finRange M).find? (fun qi => orthAll qi && !perp pi qi) with _ | qi
          · exfalso
            have := List.find?_eq_none.1 hf2 w' (List.mem_finRange w')
            simp [hw'_orth, hw'_nperp] at this
          · have hqi_spec := List.find?_some (p := fun qi => orthAll qi && !perp pi qi) hf2
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hperp] at hqi_spec
            obtain ⟨hqi_orth, hqi_nperp⟩ := hqi_spec
            let w₂ := Function.update w₁ (2 * acc.length + 2) (φ qi).rep
            have hPS2_upd : Geometry.PartialSymp B w₂ (2 * acc.length + 2) :=
              Geometry.partial_step hPS1 (Or.inr ⟨by omega, fun i hi hit => by
                have hw1i : w₁ i = vecOfPairs φ acc.reverse i := Function.update_of_ne (by omega) _ _
                rw [hw1i]; exact (horth_iff qi).1 hqi_orth i hi (by omega),
                by simpa [w₁] using hqi_nperp⟩)
            have hPS2 : Geometry.PartialSymp B (vecOfPairs φ ((pi, qi) :: acc).reverse)
                (2 * ((pi, qi) :: acc).length) := by
              refine partialSymp_congr hPS2_upd fun i hi hit => ?_
              rw [List.reverse_cons]
              by_cases h2 : i = 2 * acc.length + 2
              · subst h2
                rw [show w₂ (2 * acc.length + 2) = (φ qi).rep from Function.update_self _ _ _,
                  show 2 * acc.length + 2 = 2 * acc.reverse.length + 2 by simp,
                  vecOfPairs_last_snd]
              · by_cases h1 : i = 2 * acc.length + 1
                · subst h1
                  rw [show w₂ (2 * acc.length + 1) = w₁ (2 * acc.length + 1) from
                      Function.update_of_ne (by omega) _ _,
                    show w₁ (2 * acc.length + 1) = (φ pi).rep from Function.update_self _ _ _,
                    show 2 * acc.length + 1 = 2 * acc.reverse.length + 1 by simp,
                    vecOfPairs_last_fst]
                · have hlen_rev : acc.reverse.length = acc.length := List.length_reverse
                  have hit' : i ≤ 2 * acc.length := by simp at hit; omega
                  rw [show w₂ i = w₁ i from Function.update_of_ne (by omega) _ _,
                    show w₁ i = vecOfPairs φ acc.reverse i from Function.update_of_ne (by omega) _ _,
                    vecOfPairs_eq_of_lt φ acc.reverse (pi, qi) hi (by omega)]
            obtain ⟨pairs, hpairs_eq, hpairs_len, hpairs_PS⟩ :=
              ih ((pi, qi) :: acc) (by simp; omega) (by simp; omega) hPS2
            refine ⟨pairs, ?_, hpairs_len, hpairs_PS⟩
            simp only [findSympPairsLoop]
            change (match (List.finRange M).find? orthAll with
              | none => _
              | some pi => match (List.finRange M).find? (fun qi => orthAll qi && !perp pi qi) with
                | none => none
                | some qi => findSympPairsLoop perp fuel ((pi, qi) :: acc)) = _
            rw [hf1]; dsimp only; rw [hf2]
            exact hpairs_eq
  have hPS0 : Geometry.PartialSymp B (vecOfPairs φ ([] : List (Fin M × Fin M)).reverse) (2 * 0) :=
    ⟨fun _ hi hit => by omega, fun _ _ _ _ hjt _ => by omega, fun _ _ _ hit => by omega⟩
  exact hloop M [] (by simp) (by simp only [List.length_nil, Nat.sub_zero]; omega) hPS0

/-! ## 2. Transport helpers for `collinFin`, `stdSympFin`, `onLineFin` -/

private theorem collinFin_iff_of_equiv {q d : ℕ} {K : Type*} [Field K]
    {addT mulT : Fin q → Fin q → Fin q} {zeroQ : Fin q}
    (eQ : Fin q ≃ K) (hzero : eQ zeroQ = 0)
    (hmul : ∀ a b, eQ (mulT a b) = eQ a * eQ b)
    (u v : Fin d → Fin q) (hu : ∃ i, u i ≠ zeroQ) :
    collinFin addT mulT zeroQ u v = true ↔
      ∃ c : K, c ≠ 0 ∧ (fun k => eQ (v k)) = c • (fun k => eQ (u k)) := by
  have heq0 : ∀ a : Fin q, eQ a = 0 ↔ a = zeroQ := fun a =>
    ⟨fun h => eQ.injective (h.trans hzero.symm), fun h => h ▸ hzero⟩
  unfold collinFin
  rcases hf : (List.finRange d).find? fun i => u i != zeroQ with _ | i0
  · exfalso
    obtain ⟨i, hi⟩ := hu
    have := List.find?_eq_none.1 hf i (List.mem_finRange i)
    simp [hi] at this
  · have hi0 : u i0 ≠ zeroQ := by
      have := List.find?_some (p := fun i => u i != zeroQ) hf
      simpa using this
    have hui0 : eQ (u i0) ≠ 0 := fun h => hi0 ((heq0 _).1 h)
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
      true_implies, beq_iff_eq]
    constructor
    · rintro ⟨hvi0, hall⟩
      have hvi0' : eQ (v i0) ≠ 0 := fun h => hvi0 ((heq0 _).1 h)
      refine ⟨eQ (v i0) / eQ (u i0), div_ne_zero hvi0' hui0, ?_⟩
      ext k
      have hk := congrArg eQ (hall k)
      rw [hmul, hmul] at hk
      change eQ (v k) = (eQ (v i0) / eQ (u i0)) * eQ (u k)
      field_simp [hui0]
      linear_combination -hk
    · rintro ⟨c, hc, hvec⟩
      have hvi0 : eQ (v i0) = c * eQ (u i0) := congrFun hvec i0
      refine ⟨fun h0 => mul_ne_zero hc hui0 (by rw [← hvi0, h0, hzero]), fun k => ?_⟩
      apply eQ.injective
      rw [hmul, hmul, hvi0, congrFun hvec k]
      change (c * eQ (u i0)) * eQ (u k) = eQ (u i0) * (c * eQ (u k))
      ring

private theorem stdSympFin_eval_of_equiv {q m : ℕ} {K : Type*} [Field K] [CharP K 2]
    {addT mulT : Fin q → Fin q → Fin q} {zeroQ : Fin q}
    (eQ : Fin q ≃ K) (hzero : eQ zeroQ = 0)
    (hadd : ∀ a b, eQ (addT a b) = eQ a + eQ b)
    (hmul : ∀ a b, eQ (mulT a b) = eQ a * eQ b)
    (u v : Fin (2 * m) → Fin q) :
    eQ (stdSympFin addT mulT zeroQ m u v) =
      stdSympEven K m (fun k => eQ (u k)) (fun k => eQ (v k)) := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := fun a => by
    have : a + a = 0 := by rw [← two_mul, h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left this).symm
  unfold stdSympFin stdSympEven
  simp only [LinearMap.mk₂_apply]
  have hfold : ∀ (l : List (Fin m)) (acc : Fin q),
      eQ (l.foldl (fun acc i =>
        addT acc (addT (mulT (u ⟨2 * i.1, by omega⟩) (v ⟨2 * i.1 + 1, by omega⟩))
          (mulT (u ⟨2 * i.1 + 1, by omega⟩) (v ⟨2 * i.1, by omega⟩)))) acc) =
      eQ acc + (l.map fun i : Fin m =>
        eQ (u ⟨2 * i.1, by omega⟩) * eQ (v ⟨2 * i.1 + 1, by omega⟩) -
        eQ (u ⟨2 * i.1 + 1, by omega⟩) * eQ (v ⟨2 * i.1, by omega⟩)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons,
        hadd, hadd, hmul, hmul, sub_eq_add_neg, hneg]
      ring
  rw [hfold (List.finRange m) zeroQ, hzero, zero_add, ← Fin.sum_univ_def]

/-! ## 3. Completeness of `buildSympSpaceData?` -/

/-- If `(Fin M, perp, line)` is isomorphic to the symplectic polar space `PG(2m-1, 2^f)`
(`2 ≤ f`, `5 ≤ m`, `M ≤ n`), then `buildSympSpaceData? perp line` succeeds and passes
`verifySympSpaceB`. -/
theorem buildSympSpaceData?_complete {n M f m : ℕ} (hf : 2 ≤ f) (hm : 5 ≤ m) (hMn : M ≤ n)
    {perp : Fin M → Fin M → Bool} {line : Fin M → Fin M → Fin M → Bool}
    (φ : Fin M ≃ ℙ (GaloisField 2 f) (Fin (2 * m) → GaloisField 2 f))
    (hperp : ∀ x y : Fin M, perp x y = true ↔
      stdSympEven (GaloisField 2 f) m (φ x).rep (φ y).rep = 0)
    (hline : ∀ x y z : Fin M, line x y z = true ↔ OnLine (φ x) (φ y) (φ z)) :
    ∃ S : SympSpaceData M,
      buildSympSpaceData? perp line = some S ∧
      verifySympSpaceB n M perp line S = true := by
  classical
  let K := GaloisField 2 f
  let _ : Fintype K := Fintype.ofFinite K
  let _ : Fintype (ℙ K (Fin (2 * m) → K)) := Fintype.ofFinite _
  have hcardK : Fintype.card K = 2 ^ f := by
    haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact Nat.card_eq_fintype_card.symm.trans (GaloisField.card 2 f (by omega))
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg : ∀ a : K, -a = a := fun a => by
    have : a + a = 0 := by rw [← two_mul, h2, zero_mul]
    exact (eq_neg_of_add_eq_zero_left this).symm
  have hM_ne : M ≠ 0 := by
    intro h0
    have := Fintype.card_congr φ
    rw [Fintype.card_fin, h0] at this
    have hne : Nonempty (ℙ K (Fin (2 * m) → K)) :=
      ⟨Projectivization.mk K (Pi.single ⟨0, by omega⟩ (1 : K)) (by
        intro hz; have := congrFun hz ⟨0, by omega⟩; simp at this)⟩
    exact absurd this.symm (ne_of_gt Fintype.card_pos)
  haveI : NeZero M := ⟨hM_ne⟩
  obtain ⟨pairs, hpairs_eq, hpairs_len, hPS⟩ := findSympPairs?_spec (by omega : 1 ≤ m) φ hperp
  have hm5 : 5 ≤ pairs.length := by omega
  let k : ℕ := 2 * pairs.length - 3
  have hk_dim : k + 3 = 2 * m := by omega
  let F : Geometry.FrameC M k := sympFrameOfPairs line pairs hm5
  -- Transport `φ` along `Fin (2 * m) ≃ Fin (k + 3)`.
  let castVec : (Fin (2 * m) → K) ≃ₗ[K] (Fin (k + 3) → K) :=
    LinearEquiv.funCongrLeft K K (finCongr hk_dim)
  let castProj : ℙ K (Fin (2 * m) → K) ≃ ℙ K (Fin (k + 3) → K) :=
    { toFun := Projectivization.map castVec.toLinearMap castVec.injective
      invFun := Projectivization.map castVec.symm.toLinearMap castVec.symm.injective
      left_inv := fun p => by
        induction p using Projectivization.ind with
        | h v hv =>
          simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      right_inv := fun p => by
        induction p using Projectivization.ind with
        | h v hv =>
          simp only [Projectivization.map_mk, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] }
  let ψ : Fin M ≃ ℙ K (Fin (k + 3) → K) := φ.trans castProj
  have hψ : Geometry.IsLineIso (Geometry.LR line) OnLine ψ := by
    intro x y z _
    change line x y z = true ↔ OnLine (castProj (φ x)) (castProj (φ y)) (castProj (φ z))
    rw [hline x y z]
    have hmk_eq : ∀ p : ℙ K (Fin (2 * m) → K),
        castProj p = Projectivization.mk K (castVec p.rep) (castVec.map_ne_zero_iff.2 p.rep_ne_zero) := by
      intro p
      conv_lhs => rw [← Projectivization.mk_rep p]
      rfl
    rw [← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ y),
      ← Projectivization.mk_rep (φ z)]
    change OnLine (Projectivization.mk K (φ x).rep _) (Projectivization.mk K (φ y).rep _)
        (Projectivization.mk K (φ z).rep _) ↔
      OnLine (Projectivization.mk K (castVec (φ x).rep) _)
        (Projectivization.mk K (castVec (φ y).rep) _)
        (Projectivization.mk K (castVec (φ z).rep) _)
    rw [onLine_mk_iff, onLine_mk_iff]
    constructor
    · rintro ⟨s, t, hst⟩
      exact ⟨s, t, by rw [← map_smul, ← map_smul, ← map_add, hst]⟩
    · rintro ⟨s, t, hst⟩
      exact ⟨s, t, castVec.injective (by rw [map_add, map_smul, map_smul, hst])⟩
  -- `F.e` is linearly independent since `vecOfPairs φ pairs` is a `PartialSymp` family.
  have hFe_vec : ∀ j : Fin (k + 3), (φ (F.e j)).rep = vecOfPairs φ pairs (j.1 + 1) := by
    intro j
    have hdiv : j.1 / 2 < pairs.length := by omega
    simp only [F, sympFrameOfPairs, vecOfPairs, Nat.add_sub_cancel, dif_pos hdiv]
  have hli_Fe : LinearIndependent K (fun j : Fin (k + 3) => (ψ (F.e j)).rep) := by
    have hli0 := Geometry.li_of_partial (stdSympEven_isAlt K m) hPS
    have hli1 : LinearIndependent K (fun j : Fin (k + 3) => castVec ((φ (F.e j)).rep)) := by
      have hcomp : (fun j : Fin (k + 3) => castVec ((φ (F.e j)).rep)) =
          (castVec : (Fin (2 * m) → K) →ₗ[K] (Fin (k + 3) → K)) ∘
            ((fun i : Fin (2 * m) => vecOfPairs φ pairs (i.1 + 1)) ∘ finCongr hk_dim) := by
        funext j; simp [hFe_vec, finCongr]
      rw [hcomp]
      exact (hli0.comp _ (finCongr hk_dim).injective).map' _ (LinearMap.ker_eq_bot.2 castVec.injective)
    have hsc : ∀ j : Fin (k + 3), ∃ c : Kˣ, (ψ (F.e j)).rep = c • castVec ((φ (F.e j)).rep) := by
      intro j
      have hmk : Projectivization.mk K (ψ (F.e j)).rep (ψ (F.e j)).rep_ne_zero =
          Projectivization.mk K (castVec (φ (F.e j)).rep) (castVec.map_ne_zero_iff.2 (φ (F.e j)).rep_ne_zero) := by
        rw [Projectivization.mk_rep]
        change castProj (φ (F.e j)) = _
        conv_lhs => rw [← Projectivization.mk_rep (φ (F.e j))]
        rfl
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk
      exact ⟨c, hc.symm⟩
    choose c hc using hsc
    rw [Fintype.linearIndependent_iff] at hli1 ⊢
    intro a ha
    have ha' : ∑ j : Fin (k + 3), (a j * (c j : K)) • castVec ((φ (F.e j)).rep) = 0 := by
      simpa only [hc, Units.smul_def, smul_smul] using ha
    intro j
    exact (mul_eq_zero.1 (hli1 _ ha' j)).resolve_right (c j).ne_zero
  -- Hence `(F.e, F.u)` is a frame and `F.yf` are valid third points.
  have hfr : Geometry.IsFrame (Geometry.LR line) F.e F.u := by
    refine ⟨fun i hi => ?_, by
      change Geometry.frameU line F.e (Geometry.i0 k) = F.e (Geometry.i0 k)
      simp [Geometry.frameU], fun j hj => ?_⟩
    · have h1 := (Geometry.mem_span_rep_iff line hψ _ _).1 hi
      rw [Set.image_image] at h1
      exact hli_Fe.notMem_span_image (s := {j | j ≠ i}) (x := i) (by simp) (by simpa using h1)
    · have hinj : Function.Injective F.e := fun a b hab =>
        hli_Fe.injective (by simp [hab])
      have hne : F.e (Geometry.i0 k) ≠ F.e j := fun h => hj (hinj h).symm
      have h3 := Geometry.thirdOf_spec line (Geometry.thirdOf_exists line hψ hne)
      change Geometry.OnJ (Geometry.LR line) (F.e (Geometry.i0 k)) (F.e j)
          (Geometry.frameU line F.e j) ∧
        Geometry.frameU line F.e j ≠ F.e (Geometry.i0 k) ∧
        Geometry.frameU line F.e j ≠ F.e j
      simpa only [Geometry.frameU, if_neg hj] using h3
  have hyf : Geometry.ThirdPts (Geometry.LR line) F.e F.yf := by
    intro x hx
    have hne : F.e (Geometry.i0 k) ≠ x := fun h => hfr.indep (Geometry.i0 k) (h ▸ hx)
    exact Geometry.thirdOf_spec line (Geometry.thirdOf_exists line hψ hne)
  -- Run `Geometry.coord_complete` to obtain `ψ' = (projPerm g)⁻¹ ∘ ψ` mapping `F.e` to `stdE`.
  obtain ⟨ψ', hψ', ⟨g, hg⟩, hE, hU, hadd_vs, hmul_vs, hcoord⟩ :=
    Geometry.coord_complete ψ hψ hfr hyf
  let τ : K → Fin M := fun t => ψ'.symm (Geometry.stdP K k t)
  have hτB : ∀ t, Geometry.OnBase (Geometry.LR line) F.e (τ t) := fun t =>
    (Geometry.onBase_iff hψ' hE _).2 ⟨t, rfl⟩
  have hτinj : Function.Injective τ := fun s t h => Geometry.stdP_injective (ψ'.symm.injective h)
  let σ : Fin M → K := fun z => if h : ∃ t, z = τ t then h.choose else 0
  have hστ : ∀ t, σ (τ t) = t := fun t => by
    have h : ∃ t', τ t = τ t' := ⟨t, rfl⟩
    simp only [σ, dif_pos h]
    exact hτinj h.choose_spec.symm
  have hσ_inj : ∀ s t, Geometry.OnBase (Geometry.LR line) F.e s →
      Geometry.OnBase (Geometry.LR line) F.e t → σ s = σ t → s = t := by
    intro s t hs ht hst
    obtain ⟨a, rfl⟩ := (Geometry.onBase_iff hψ' hE s).1 hs
    obtain ⟨b, rfl⟩ := (Geometry.onBase_iff hψ' hE t).1 ht
    rw [hστ, hστ] at hst; rw [hst]
  have he0_τ : F.e (Geometry.i0 k) = τ 0 := by
    apply ψ'.injective; rw [hE]; simp only [τ, Equiv.apply_symm_apply]; exact Geometry.stdE0
  have hu1_τ : F.u (Geometry.i1 k) = τ 1 := by
    apply ψ'.injective; rw [hU]; simp only [τ, Equiv.apply_symm_apply]
    unfold Geometry.stdU Geometry.stdP Geometry.pt
    congr 1; simp [Geometry.vec, Geometry.ev, (Geometry.i01 k).symm]
  -- Assemble `Geometry.PData line F σ ψ'`.
  have hD : Geometry.PData line F σ ψ' :=
    { base := fun x i => by
        obtain ⟨c, -, -, hci⟩ := hcoord x
        rw [Geometry.cvec, Geometry.coordWithC_eq, hci]; exact hτB (c i)
      closed := fun a b ha hb => by
        obtain ⟨s, rfl⟩ := (Geometry.onBase_iff hψ' hE a).1 ha
        obtain ⟨t, rfl⟩ := (Geometry.onBase_iff hψ' hE b).1 hb
        rw [Geometry.addP, Geometry.vsAddC_eq, Geometry.mulP, Geometry.vsMulC_eq, hadd_vs, hmul_vs]
        exact ⟨hτB _, hτB _⟩
      add := fun a b ha hb => by
        obtain ⟨s, rfl⟩ := (Geometry.onBase_iff hψ' hE a).1 ha
        obtain ⟨t, rfl⟩ := (Geometry.onBase_iff hψ' hE b).1 hb
        rw [Geometry.addP, Geometry.vsAddC_eq, hadd_vs, hστ, hστ, hστ]
      mul := fun a b ha hb => by
        obtain ⟨s, rfl⟩ := (Geometry.onBase_iff hψ' hE a).1 ha
        obtain ⟨t, rfl⟩ := (Geometry.onBase_iff hψ' hE b).1 hb
        rw [Geometry.mulP, Geometry.vsMulC_eq, hmul_vs, hστ, hστ, hστ]
      zero := by show σ (F.e (Geometry.i0 k)) = 0; rw [he0_τ, hστ]
      zeroB := by show Geometry.OnBase (Geometry.LR line) F.e (F.e (Geometry.i0 k)); rw [he0_τ]; exact hτB 0
      one := by show σ (F.u (Geometry.i1 k)) = 1; rw [hu1_τ, hστ]
      oneB := by show Geometry.OnBase (Geometry.LR line) F.e (F.u (Geometry.i1 k)); rw [hu1_τ]; exact hτB 1
      inj := hσ_inj
      surj := fun c => ⟨τ c, hτB c, hστ c⟩
      coord := fun x => by
        obtain ⟨c, hc, hcx, hci⟩ := hcoord x
        have hsv : Geometry.sv σ (Geometry.cvec line F x) = c := by
          funext i
          show σ (Geometry.coordWithC line F.e F.u F.yf x i) = c i
          rw [Geometry.coordWithC_eq, hci, hστ]
        refine ⟨by rw [hsv]; exact hc, ?_⟩
        rw [← hcx]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨1, by rw [one_smul, hsv]⟩ }
  -- Identify `baseL` with `K` via `eQ : Fin q ≃ K`.
  let baseL := Geometry.baseList line F
  let q := baseL.length
  have hbaseL_nd : baseL.Nodup := (List.nodup_finRange M).filter _
  have hbaseL_mem : ∀ z, z ∈ baseL ↔ Geometry.OnBase (Geometry.LR line) F.e z :=
    fun z => Geometry.mem_baseList line F
  have hq_eq : q = 2 ^ f := by
    have hbij : Function.Bijective (fun c : Fin q => σ (baseL.get c)) := by
      constructor
      · intro a b hab
        have ha := (hbaseL_mem _).1 (List.get_mem baseL a)
        have hb := (hbaseL_mem _).1 (List.get_mem baseL b)
        exact (List.nodup_iff_injective_get.1 hbaseL_nd) (hσ_inj _ _ ha hb hab)
      · intro t
        have hmem : τ t ∈ baseL := (hbaseL_mem _).2 (hτB t)
        obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hmem
        exact ⟨⟨idx, hidx⟩, by simp [hget, hστ]⟩
    have hcard := Fintype.card_of_bijective hbij
    rw [Fintype.card_fin, hcardK] at hcard
    exact hcard
  have hq4 : ¬ q < 4 := by
    have : 2 ^ 2 ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
    omega
  -- Extract the exact `S` returned by `buildSympSpaceData? perp line`.
  have hbuild_eq : buildSympSpaceData? perp line = buildSympFromPairs perp line pairs hm5 := by
    unfold buildSympSpaceData?
    rw [dif_neg hM_ne, hpairs_eq]
    dsimp only
    rw [dif_pos hm5]
  -- Mirror the local definitions of `buildSympFromPairs`.
  let idxOfBase : Fin M → Fin q := fun z =>
    match baseL.findIdx? (fun w => w == z) with
    | some idx => if h : idx < q then ⟨idx, h⟩ else ⟨0, by omega⟩
    | none => ⟨0, by omega⟩
  let ptOfBase : Fin q → Fin M := fun c => baseL.get c
  let zeroQ : Fin q := idxOfBase (Geometry.zeroP F)
  let oneQ : Fin q := idxOfBase (Geometry.oneP F)
  let addT : Fin q → Fin q → Fin q := fun a b => idxOfBase (Geometry.addP line F (ptOfBase a) (ptOfBase b))
  let mulT : Fin q → Fin q → Fin q := fun a b => idxOfBase (Geometry.mulP line F (ptOfBase a) (ptOfBase b))
  let invQ : Fin q → Fin q := fun c => ((List.finRange q).find? fun d => mulT c d == oneQ).getD oneQ
  let invC : Fin pairs.length → Fin q := fun i =>
    if i.1 = 0 then oneQ
    else
      let vEven : Fin (k + 3) → Fin M := fun j =>
        if j.1 = 0 ∨ j.1 = 2 * i.1 then Geometry.oneP F else Geometry.zeroP F
      let ptEven := Geometry.labelOf line F vEven
      match (List.finRange q).find? fun c =>
        c != zeroQ &&
        let vOdd : Fin (k + 3) → Fin M := fun j =>
          if j.1 = 1 then Geometry.oneP F
          else if j.1 = 2 * i.1 + 1 then ptOfBase c
          else Geometry.zeroP F
        perp ptEven (Geometry.labelOf line F vOdd) with
      | some c => invQ c
      | none => oneQ
  let cvecS : Fin M → Fin (2 * pairs.length) → Fin q := fun x j =>
    let j' : Fin (k + 3) := ⟨j.1, by omega⟩
    let raw := idxOfBase (Geometry.cvec line F x j')
    if j.1 % 2 = 0 then raw else mulT (invC ⟨j.1 / 2, by omega⟩) raw
  let S : SympSpaceData M :=
    ⟨q, pairs.length, addT, mulT, zeroQ, oneQ, cvecS,
      F.e ⟨0, by omega⟩, F.e ⟨1, by omega⟩, Geometry.oneP F⟩
  have hS_eq : buildSympSpaceData? perp line = some S := by
    rw [hbuild_eq]
    unfold buildSympFromPairs
    dsimp only
    rw [dif_neg hq4]
    rfl
  -- Bijection `eQ : Fin q ≃ K` and its compatibility with `idxOfBase`, `addT`, `mulT`, `invQ`.
  have heQ_bij : Function.Bijective (fun c : Fin q => σ (ptOfBase c)) := by
    constructor
    · intro a b hab
      exact (List.nodup_iff_injective_get.1 hbaseL_nd)
        (hσ_inj _ _ ((hbaseL_mem _).1 (List.get_mem baseL a))
          ((hbaseL_mem _).1 (List.get_mem baseL b)) hab)
    · intro t
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ((hbaseL_mem _).2 (hτB t))
      exact ⟨⟨idx, hidx⟩, by simp [ptOfBase, hget, hστ]⟩
  let eQ : Fin q ≃ K := Equiv.ofBijective (fun c : Fin q => σ (ptOfBase c)) heQ_bij
  have hpt_idx : ∀ z : Fin M, Geometry.OnBase (Geometry.LR line) F.e z →
      ptOfBase (idxOfBase z) = z := by
    intro z hz
    have hmem : z ∈ baseL := (hbaseL_mem z).2 hz
    rcases hfind : baseL.findIdx? (fun w => w == z) with _ | idx
    · exfalso
      have hnone := List.findIdx?_eq_none_iff.1 hfind z hmem
      simp at hnone
    · obtain ⟨hlt, hget, _⟩ := List.findIdx?_eq_some_iff_getElem.1 hfind
      have hlt' : idx < q := hlt
      simp only [idxOfBase, hfind, dite_eq_left, hlt', ptOfBase, List.get_eq_getElem]
      exact beq_iff_eq.1 hget
  have heQ_idx : ∀ z : Fin M, Geometry.OnBase (Geometry.LR line) F.e z →
      eQ (idxOfBase z) = σ z := fun z hz => by
    change σ (ptOfBase (idxOfBase z)) = σ z
    rw [hpt_idx z hz]
  have heQ_zero : eQ zeroQ = 0 := (heQ_idx _ hD.zeroB).trans hD.zero
  have heQ_one : eQ oneQ = 1 := (heQ_idx _ hD.oneB).trans hD.one
  have heQ_add : ∀ a b : Fin q, eQ (addT a b) = eQ a + eQ b := fun a b => by
    have ha := (hbaseL_mem _).1 (List.get_mem baseL a)
    have hb := (hbaseL_mem _).1 (List.get_mem baseL b)
    exact (heQ_idx _ (hD.closed _ _ ha hb).1).trans (hD.add _ _ ha hb)
  have heQ_mul : ∀ a b : Fin q, eQ (mulT a b) = eQ a * eQ b := fun a b => by
    have ha := (hbaseL_mem _).1 (List.get_mem baseL a)
    have hb := (hbaseL_mem _).1 (List.get_mem baseL b)
    exact (heQ_idx _ (hD.closed _ _ ha hb).2).trans (hD.mul _ _ ha hb)
  have heQ_inv : ∀ c : Fin q, c ≠ zeroQ → eQ (invQ c) = (eQ c)⁻¹ := by
    intro c hc
    have hcK : eQ c ≠ 0 := fun h0 => hc (eQ.injective (h0.trans heQ_zero.symm))
    let d₀ : Fin q := eQ.symm (eQ c)⁻¹
    have hd₀ : mulT c d₀ = oneQ := eQ.injective (by
      rw [heQ_mul, Equiv.apply_symm_apply, mul_inv_cancel₀ hcK, heQ_one])
    unfold invQ
    rcases hfind : (List.finRange q).find? fun d => mulT c d == oneQ with _ | d
    · exfalso
      have := List.find?_eq_none.1 hfind d₀ (List.mem_finRange d₀)
      simp [hd₀] at this
    · have hd := beq_iff_eq.1 (List.find?_some (p := fun d => mulT c d == oneQ) hfind)
      have hmul1 : eQ c * eQ d = 1 := by rw [← heQ_mul, hd, heQ_one]
      exact (inv_eq_of_mul_eq_one_right hmul1).symm
  -- Pull back `stdSympEven K m` to `Fin (k + 3) → K` via `L = castVec.symm ∘ g`.
  let L : (Fin (k + 3) → K) ≃ₗ[K] (Fin (2 * m) → K) := g.trans castVec.symm
  let B' : LinearMap.BilinForm K (Fin (k + 3) → K) :=
    (stdSympEven K m).comp L.toLinearMap L.toLinearMap
  have hB'_apply : ∀ u w, B' u w = stdSympEven K m (L u) (L w) := fun _ _ => rfl
  have hφ_of_ψ' : ∀ (x : Fin M) (u : Fin (k + 3) → K) (hu : u ≠ 0),
      ψ' x = Projectivization.mk K u hu →
      ∃ s : Kˣ, (φ x).rep = s • L u := by
    intro x u hu hψ'x
    have hψx : ψ x = Projectivization.mk K (g u) (g.map_ne_zero_iff.2 hu) := by
      have h1 : Geometry.projPerm g (ψ' x) = ψ x := by
        rw [hg]; exact (Geometry.projPerm g).apply_symm_apply (ψ x)
      rw [← h1, hψ'x]; rfl
    have hφx : φ x = Projectivization.mk K (L u) (L.map_ne_zero_iff.2 hu) := by
      have h1 : castProj.symm (ψ x) = φ x := castProj.symm_apply_apply (φ x)
      rw [← h1, hψx]; rfl
    have hmk : Projectivization.mk K (φ x).rep (φ x).rep_ne_zero =
        Projectivization.mk K (L u) (L.map_ne_zero_iff.2 hu) := by
      rw [Projectivization.mk_rep, hφx]
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk
    exact ⟨c, hc.symm⟩
  have hperp_B' : ∀ (x y : Fin M) (u w : Fin (k + 3) → K) (hu : u ≠ 0) (hw : w ≠ 0),
      ψ' x = Projectivization.mk K u hu → ψ' y = Projectivization.mk K w hw →
      (perp x y = true ↔ B' u w = 0) := by
    intro x y u w hu hw hx hy
    obtain ⟨sx, hsx⟩ := hφ_of_ψ' x u hu hx
    obtain ⟨sy, hsy⟩ := hφ_of_ψ' y w hw hy
    rw [hperp, hsx, hsy, Units.smul_def, Units.smul_def,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hB'_apply]
    exact ⟨fun h => (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left sx.ne_zero)).resolve_left sy.ne_zero,
      fun h => by rw [h, mul_zero, mul_zero]⟩
  -- Evaluate `B'` on standard basis vectors `ev j = Pi.single j 1`.
  let evK : Fin (k + 3) → (Fin (k + 3) → K) := fun j => Pi.single j (1 : K)
  have hev_nz : ∀ j, evK j ≠ 0 := fun j h0 => by
    have := congrFun h0 j; simp [evK] at this
  have hL_ev : ∀ j : Fin (k + 3), ∃ s : Kˣ, (φ (F.e j)).rep = s • L (evK j) := fun j =>
    hφ_of_ψ' (F.e j) (evK j) (hev_nz j) (by
      rw [hE j]; rfl)
  let β : Fin pairs.length → K := fun a =>
    B' (evK ⟨2 * a.1, by omega⟩) (evK ⟨2 * a.1 + 1, by omega⟩)
  have hβ_ne : ∀ a : Fin pairs.length, β a ≠ 0 := by
    intro a h0
    obtain ⟨s0, hs0⟩ := hL_ev ⟨2 * a.1, by omega⟩
    obtain ⟨s1, hs1⟩ := hL_ev ⟨2 * a.1 + 1, by omega⟩
    have hpair := Geometry.partial_pair (stdSympEven_isAlt K m) hPS
      (j := 2 * a.1 + 1) (by omega) (by omega) (by unfold Geometry.partner; rw [if_pos (by omega)]; omega)
    have hp : Geometry.partner (2 * a.1 + 1) = 2 * a.1 + 2 := by
      unfold Geometry.partner; rw [if_pos (by omega)]
    rw [hp, ← hFe_vec ⟨2 * a.1, by omega⟩, ← hFe_vec ⟨2 * a.1 + 1, by omega⟩,
      hs0, hs1, Units.smul_def, Units.smul_def,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at hpair
    exact hpair (by change (s0 : K) * ((s1 : K) * β a) = 0; rw [h0, mul_zero, mul_zero])
  have hB'_basis : ∀ i j : Fin (k + 3),
      B' (evK i) (evK j) =
        if i.1 / 2 = j.1 / 2 ∧ i.1 ≠ j.1 then β ⟨i.1 / 2, by omega⟩ else 0 := by
    intro i j
    by_cases hij : i.1 / 2 = j.1 / 2 ∧ i.1 ≠ j.1
    · rw [if_pos hij]
      have ha_lt : i.1 / 2 < pairs.length := by omega
      let a : Fin pairs.length := ⟨i.1 / 2, ha_lt⟩
      rcases Nat.mod_two_eq_zero_or_one i.1 with hi0 | hi1
      · have hi_eq : i = ⟨2 * a.1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
        have hj_eq : j = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
        conv_lhs => rw [hi_eq, hj_eq]
      · have hi_eq : i = ⟨2 * a.1 + 1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
        have hj_eq : j = ⟨2 * a.1, by omega⟩ := Fin.ext (by dsimp [a]; omega)
        conv_lhs => rw [hi_eq, hj_eq]
        rw [hB'_apply, Geometry.B_swap (stdSympEven_isAlt K m), hneg]
        rfl
    · rw [if_neg hij]
      by_cases heq : i = j
      · subst heq; exact stdSympEven_isAlt K m _
      · obtain ⟨si, hsi⟩ := hL_ev i
        obtain ⟨sj, hsj⟩ := hL_ev j
        have horth := Geometry.partial_ortho (stdSympEven_isAlt K m) hPS
          (i := i.1 + 1) (j := j.1 + 1) (by omega) (by omega) (by omega) (by omega)
          (by intro h; exact heq (Fin.ext (by omega)))
          (by
            unfold Geometry.partner
            split_ifs with ho <;> intro h <;> exact hij ⟨by omega, by omega⟩)
        rw [← hFe_vec i, ← hFe_vec j, hsi, hsj, Units.smul_def, Units.smul_def,
          LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right] at horth
        exact (mul_eq_zero.1 ((mul_eq_zero.1 horth).resolve_left si.ne_zero)).resolve_left sj.ne_zero
  have hB'_formula : ∀ u w : Fin (k + 3) → K,
      B' u w = ∑ a : Fin pairs.length,
        β a * (u ⟨2 * a.1, by omega⟩ * w ⟨2 * a.1 + 1, by omega⟩ +
               u ⟨2 * a.1 + 1, by omega⟩ * w ⟨2 * a.1, by omega⟩) := by
    intro u w
    have hk_even : k + 3 = 2 * pairs.length := by omega
    have hu_exp : u = ∑ i : Fin (k + 3), u i • evK i := by
      ext j; simp [evK, Pi.single_apply]
    have hw_exp : w = ∑ j : Fin (k + 3), w j • evK j := by
      ext j; simp [evK, Pi.single_apply]
    conv_lhs => rw [hu_exp, hw_exp]
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_sum, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
      hB'_basis]
    have hinner : ∀ i : Fin (k + 3),
        (∑ j : Fin (k + 3), u i * (w j *
          if i.1 / 2 = j.1 / 2 ∧ i.1 ≠ j.1 then β ⟨i.1 / 2, by omega⟩ else 0)) =
        u i * (w ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩ *
          β ⟨i.1 / 2, by omega⟩) := by
      intro i
      let p : Fin (k + 3) := ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
      rw [Finset.sum_eq_single p]
      · rw [if_pos (by dsimp [p]; split_ifs <;> omega)]
      · intro j _ hjp
        rw [if_neg (by
          rintro ⟨hdiv, hne⟩
          apply hjp; apply Fin.ext; dsimp [p]; split_ifs <;> omega), mul_zero, mul_zero]
      · intro hp; exact absurd (Finset.mem_univ p) hp
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i _ => hinner i]
    let ePair : Fin pairs.length × Fin 2 ≃ Fin (k + 3) :=
      { toFun := fun ⟨a, b⟩ => ⟨2 * a.1 + b.1, by omega⟩
        invFun := fun i => (⟨i.1 / 2, by omega⟩, ⟨i.1 % 2, Nat.mod_lt _ (by omega)⟩)
        left_inv := fun ⟨a, b⟩ => by
          ext <;> simp only [Fin.eta] <;> omega
        right_inv := fun i => by apply Fin.ext; dsimp; omega }
    rw [← Equiv.sum_comp ePair, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fin.sum_univ_two]
    dsimp [ePair]
    have h0mod : (2 * a.1) % 2 = 0 := by omega
    have h1mod : ¬ (2 * a.1 + 1) % 2 = 0 := by omega
    have h0div : (2 * a.1) / 2 = a.1 := by omega
    have h1div : (2 * a.1 + 1) / 2 = a.1 := by omega
    simp only [Nat.add_zero, h0mod, h1mod, ↓reduceIte, h0div, h1div, Nat.add_sub_cancel]
    ring
  -- Show `eQ (invC a) = β a / β 0` for every `a : Fin pairs.length`.
  have hinvC_eq : ∀ a : Fin pairs.length, eQ (invC a) = β a / β ⟨0, by omega⟩ := by
    intro a
    by_cases ha0 : a.1 = 0
    · have ha : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [ha]
      simp only [invC, ↓reduceIte, heQ_one, div_self (hβ_ne ⟨0, by omega⟩)]
    · let vEven : Fin (k + 3) → Fin M := fun j =>
        if j.1 = 0 ∨ j.1 = 2 * a.1 then Geometry.oneP F else Geometry.zeroP F
      have hvEven_B : ∀ j, Geometry.OnBase (Geometry.LR line) F.e (vEven j) := fun j => by
        dsimp [vEven]; split_ifs <;> [exact hD.oneB; exact hD.zeroB]
      have hsv_Even : Geometry.sv σ vEven = fun j => if j.1 = 0 ∨ j.1 = 2 * a.1 then (1 : K) else 0 := by
        funext j; dsimp [Geometry.sv, vEven]; split_ifs <;> [exact hD.one; exact hD.zero]
      have hsv_Even_nz : Geometry.sv σ vEven ≠ 0 := fun h0 => by
        have := congrFun (hsv_Even.symm.trans h0) ⟨0, by omega⟩; simp at this
      have hptEven : ψ' (Geometry.labelOf line F vEven) =
          Projectivization.mk K (Geometry.sv σ vEven) hsv_Even_nz :=
        Geometry.labelOf_spec hD hvEven_B hsv_Even_nz
      have hpred_iff : ∀ c : Fin q,
          (c != zeroQ &&
            perp (Geometry.labelOf line F vEven) (Geometry.labelOf line F (fun j =>
              if j.1 = 1 then Geometry.oneP F
              else if j.1 = 2 * a.1 + 1 then ptOfBase c
              else Geometry.zeroP F))) = true ↔ eQ c = β ⟨0, by omega⟩ / β a := by
        intro c
        let vOdd : Fin (k + 3) → Fin M := fun j =>
          if j.1 = 1 then Geometry.oneP F
          else if j.1 = 2 * a.1 + 1 then ptOfBase c
          else Geometry.zeroP F
        have hvOdd_B : ∀ j, Geometry.OnBase (Geometry.LR line) F.e (vOdd j) := fun j => by
          dsimp [vOdd]; split_ifs
          · exact hD.oneB
          · exact (hbaseL_mem _).1 (List.get_mem baseL c)
          · exact hD.zeroB
        have hsv_Odd : Geometry.sv σ vOdd = fun j =>
            if j.1 = 1 then (1 : K) else if j.1 = 2 * a.1 + 1 then eQ c else 0 := by
          funext j; dsimp [Geometry.sv, vOdd]
          split_ifs <;> [exact hD.one; rfl; exact hD.zero]
        have hsv_Odd_nz : Geometry.sv σ vOdd ≠ 0 := fun h0 => by
          have := congrFun (hsv_Odd.symm.trans h0) ⟨1, by omega⟩; simp at this
        have hptOdd : ψ' (Geometry.labelOf line F vOdd) =
            Projectivization.mk K (Geometry.sv σ vOdd) hsv_Odd_nz :=
          Geometry.labelOf_spec hD hvOdd_B hsv_Odd_nz
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        rw [hperp_B' _ _ _ _ hsv_Even_nz hsv_Odd_nz hptEven hptOdd, hB'_formula, hsv_Even, hsv_Odd]
        have hsum_eq : (∑ b : Fin pairs.length,
            β b * ((if 2 * b.1 = 0 ∨ 2 * b.1 = 2 * a.1 then (1 : K) else 0) *
                   (if 2 * b.1 + 1 = 1 then 1 else if 2 * b.1 + 1 = 2 * a.1 + 1 then eQ c else 0) +
                   (if 2 * b.1 + 1 = 0 ∨ 2 * b.1 + 1 = 2 * a.1 then 1 else 0) *
                   (if 2 * b.1 = 1 then 1 else if 2 * b.1 = 2 * a.1 + 1 then eQ c else 0))) =
            β ⟨0, by omega⟩ + β a * eQ c := by
          have h0_ne_a : (⟨0, by omega⟩ : Fin pairs.length) ≠ a := fun h => ha0 (congrArg Fin.val h).symm
          have hzero_other : ∀ b : Fin pairs.length, b ≠ ⟨0, by omega⟩ → b ≠ a →
              β b * ((if 2 * b.1 = 0 ∨ 2 * b.1 = 2 * a.1 then (1 : K) else 0) *
                     (if 2 * b.1 + 1 = 1 then 1 else if 2 * b.1 + 1 = 2 * a.1 + 1 then eQ c else 0) +
                     (if 2 * b.1 + 1 = 0 ∨ 2 * b.1 + 1 = 2 * a.1 then 1 else 0) *
                     (if 2 * b.1 = 1 then 1 else if 2 * b.1 = 2 * a.1 + 1 then eQ c else 0)) = 0 := by
            intro b hb0 hba
            have h1 : ¬ (2 * b.1 = 0 ∨ 2 * b.1 = 2 * a.1) := by
              rintro (h | h)
              · exact hb0 (Fin.ext (by dsimp; omega))
              · exact hba (Fin.ext (by omega))
            have h2 : ¬ (2 * b.1 + 1 = 0 ∨ 2 * b.1 + 1 = 2 * a.1) := by omega
            rw [if_neg h1, if_neg h2]; ring
          rw [Finset.sum_eq_add ⟨0, by omega⟩ a h0_ne_a
            (fun b _ hb => hzero_other b hb.1 hb.2)
            (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h)]
          have ha_pos : 2 * a.1 + 1 ≠ 1 := by omega
          have ha_odd : ¬ (2 * a.1 + 1 = 0 ∨ 2 * a.1 + 1 = 2 * a.1) := by omega
          have h0_odd : ¬ (2 * 0 + 1 = 0 ∨ 2 * 0 + 1 = 2 * a.1) := by omega
          dsimp only
          rw [if_pos (Or.inl rfl), if_pos rfl, if_neg h0_odd,
            if_pos (Or.inr rfl), if_neg ha_pos, if_pos rfl, if_neg ha_odd]
          ring
        rw [hsum_eq]
        constructor
        · rintro ⟨_, h0⟩
          have heq : β a * eQ c = β ⟨0, by omega⟩ := by
            have := eq_neg_of_add_eq_zero_right h0
            rwa [hneg] at this
          exact (eq_div_iff (hβ_ne a)).2 (by rw [mul_comm]; exact heq)
        · intro heq
          refine ⟨fun hc0 => ?_, ?_⟩
          · rw [hc0, heQ_zero] at heq
            exact div_ne_zero (hβ_ne ⟨0, by omega⟩) (hβ_ne a) heq.symm
          · rw [heq, mul_div_cancel₀ _ (hβ_ne a)]
            have : β ⟨0, by omega⟩ + β ⟨0, by omega⟩ = 2 * β ⟨0, by omega⟩ := by ring
            rw [this, h2, zero_mul]
      let c₀ : Fin q := eQ.symm (β ⟨0, by omega⟩ / β a)
      have hc₀_pred := (hpred_iff c₀).2 (eQ.apply_symm_apply _)
      dsimp only [invC]
      rw [if_neg ha0]
      rcases hfind : (List.finRange q).find? (fun c =>
          c != zeroQ &&
          perp (Geometry.labelOf line F vEven) (Geometry.labelOf line F (fun j =>
            if j.1 = 1 then Geometry.oneP F
            else if j.1 = 2 * a.1 + 1 then ptOfBase c
            else Geometry.zeroP F))) with _ | c
      · exfalso
        exact absurd hc₀_pred (List.find?_eq_none.1 hfind c₀ (List.mem_finRange c₀))
      · have hc_pred := List.find?_some hfind
        have hc_eq : eQ c = β ⟨0, by omega⟩ / β a := (hpred_iff c).1 hc_pred
        have hc_nz : c ≠ zeroQ := fun h0 =>
          div_ne_zero (hβ_ne ⟨0, by omega⟩) (hβ_ne a) (by rw [← hc_eq, h0, heQ_zero])
        rw [heQ_inv c hc_nz, hc_eq, inv_div]
  -- Define the invertible diagonal map `D_diag : (Fin (k + 3) → K) ≃ₗ[K] (Fin (2 * pairs.length) → K)`.
  let scaleAt : Fin (2 * pairs.length) → K := fun j =>
    if j.1 % 2 = 0 then 1 else β ⟨j.1 / 2, by omega⟩ / β ⟨0, by omega⟩
  have hscale_ne : ∀ j, scaleAt j ≠ 0 := fun j => by
    dsimp [scaleAt]; split_ifs
    · exact one_ne_zero
    · exact div_ne_zero (hβ_ne _) (hβ_ne _)
  let D_diag : (Fin (k + 3) → K) ≃ₗ[K] (Fin (2 * pairs.length) → K) :=
    { toFun := fun v j => scaleAt j * v ⟨j.1, by omega⟩
      invFun := fun v j => (scaleAt ⟨j.1, by omega⟩)⁻¹ * v ⟨j.1, by omega⟩
      map_add' := fun u v => by ext j; simp [mul_add]
      map_smul' := fun c v => by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
      left_inv := fun v => by
        ext j; dsimp; rw [← mul_assoc, inv_mul_cancel₀ (hscale_ne _), one_mul]
      right_inv := fun v => by
        ext j; dsimp; rw [← mul_assoc, mul_inv_cancel₀ (hscale_ne _), one_mul] }
  have hvec_eq : ∀ x : Fin M, (fun j : Fin (2 * pairs.length) => eQ (cvecS x j)) =
      D_diag (Geometry.sv σ (Geometry.cvec line F x)) := by
    intro x; ext j
    dsimp only [cvecS, D_diag, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, scaleAt,
      Geometry.sv]
    split_ifs
    · rw [one_mul, heQ_idx _ (hD.base x _)]
    · rw [heQ_mul, hinvC_eq, heQ_idx _ (hD.base x _)]
  have hB'_diag : ∀ u w : Fin (k + 3) → K,
      stdSympEven K pairs.length (D_diag u) (D_diag w) = (β ⟨0, by omega⟩)⁻¹ * B' u w := by
    intro u w
    rw [hB'_formula, Finset.mul_sum]
    unfold stdSympEven
    simp only [LinearMap.mk₂_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [D_diag, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, scaleAt]
    have h0m : (2 * a.1) % 2 = 0 := by omega
    have h1m : ¬ (2 * a.1 + 1) % 2 = 0 := by omega
    have h1d : (2 * a.1 + 1) / 2 = a.1 := by omega
    simp only [h0m, h1m, ↓reduceIte, h1d, one_mul, sub_eq_add_neg, hneg]
    ring
  -- Check all conjuncts of `verifySympSpaceB n M perp line S = true`.
  refine ⟨S, hS_eq, ?_⟩
  have hM_card : M = (q ^ (2 * pairs.length) - 1) / (q - 1) := by
    have hproj := card_projectivization_mul K (2 * m)
    have hcard_M : M = Fintype.card (ℙ K (Fin (2 * m) → K)) := by
      simpa using Fintype.card_congr φ
    have hq_sub : 0 < q - 1 := by omega
    rw [Nat.card_eq_fintype_card, ← hcard_M, hcardK, ← hq_eq, ← hpairs_len] at hproj
    exact Nat.eq_div_of_mul_eq_left (by omega) hproj
  have hverifyField : verifyFieldTableB q addT mulT zeroQ oneQ = true := by
    have hlog : Nat.log 2 q = f := by rw [hq_eq]; exact Nat.log_pow (by norm_num) f
    unfold verifyFieldTableB
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
      List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq, Bool.or_eq_true,
      List.any_eq_true, true_and]
    refine ⟨⟨⟨⟨⟨⟨by omega, by rw [hlog, hq_eq]⟩, by rw [hlog]; exact hf⟩,
      fun h01 => zero_ne_one (by rw [← heQ_zero, ← heQ_one, h01])⟩, fun a => ?_⟩,
      fun a b => ?_⟩, fun a b c => ?_⟩
    · refine ⟨⟨⟨⟨⟨⟨⟨eQ.injective (by rw [heQ_add, heQ_zero, add_zero]),
        eQ.injective (by rw [heQ_add, heQ_zero, zero_add])⟩,
        eQ.injective (by rw [heQ_add, heQ_zero]; exact CharTwo.add_self_eq_zero (eQ a))⟩,
        eQ.injective (by rw [heQ_mul, heQ_one, mul_one])⟩,
        eQ.injective (by rw [heQ_mul, heQ_one, one_mul])⟩,
        eQ.injective (by rw [heQ_mul, heQ_zero, mul_zero])⟩,
        eQ.injective (by rw [heQ_mul, heQ_zero, zero_mul])⟩, ?_⟩
      rcases eq_or_ne a zeroQ with rfl | ha0
      · exact Or.inl rfl
      · right
        have haK : eQ a ≠ 0 := fun h => ha0 (eQ.injective (h.trans heQ_zero.symm))
        refine ⟨eQ.symm (eQ a)⁻¹, eQ.injective (by rw [heQ_mul, Equiv.apply_symm_apply, mul_inv_cancel₀ haK, heQ_one]),
          eQ.injective (by rw [heQ_mul, Equiv.apply_symm_apply, inv_mul_cancel₀ haK, heQ_one])⟩
    · exact ⟨eQ.injective (by rw [heQ_add, heQ_add, add_comm]),
        eQ.injective (by rw [heQ_mul, heQ_mul, mul_comm])⟩
    · exact ⟨⟨eQ.injective (by simp only [heQ_add, add_assoc]),
        eQ.injective (by simp only [heQ_mul, mul_assoc])⟩,
        eQ.injective (by simp only [heQ_mul, heQ_add, mul_add])⟩
  have hcvec_nz : ∀ x : Fin M, ∃ i : Fin (2 * pairs.length), cvecS x i ≠ zeroQ := by
    intro x
    obtain ⟨hc, _⟩ := hD.coord x
    have hnz : D_diag (Geometry.sv σ (Geometry.cvec line F x)) ≠ 0 :=
      D_diag.map_ne_zero_iff.2 hc
    rw [← hvec_eq x] at hnz
    exact Classical.byContradiction fun hall => by
      push Not at hall
      exact hnz (funext fun i => by rw [hall i, heQ_zero]; rfl)
  have hcollin_xy : ∀ x y : Fin M,
      collinFin addT mulT zeroQ (cvecS x) (cvecS y) = true ↔ x = y := by
    intro x y
    rw [collinFin_iff_of_equiv eQ heQ_zero heQ_mul _ _ (hcvec_nz x), hvec_eq x, hvec_eq y]
    obtain ⟨hcx, hψx⟩ := hD.coord x
    obtain ⟨hcy, hψy⟩ := hD.coord y
    constructor
    · rintro ⟨c, hc, hlin⟩
      have hlin' : Geometry.sv σ (Geometry.cvec line F y) =
          c • Geometry.sv σ (Geometry.cvec line F x) :=
        D_diag.injective (by rw [map_smul, hlin])
      have hmk : ψ' x = ψ' y := by
        rw [hψx, hψy]
        exact (Projectivization.mk_eq_mk_iff K _ _ hcx hcy).2
          ⟨(Units.mk0 c hc)⁻¹, by
            simp only [Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, hlin',
              smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
      exact ψ'.injective hmk
    · rintro rfl
      exact ⟨1, one_ne_zero, (one_smul K _).symm⟩
  have hcollin_e0 : collinFin addT mulT zeroQ (cvecS S.p0)
      (fun j => if j.1 = 0 then oneQ else zeroQ) = true := by
    rw [collinFin_iff_of_equiv eQ heQ_zero heQ_mul _ _ (hcvec_nz S.p0), hvec_eq S.p0]
    obtain ⟨hc, hψ0⟩ := hD.coord S.p0
    have hE0 : ψ' S.p0 = Projectivization.mk K (evK ⟨0, by omega⟩) (hev_nz ⟨0, by omega⟩) := by
      exact hE ⟨0, by omega⟩
    obtain ⟨c, hc_eq⟩ := (Projectivization.mk_eq_mk_iff K _ _ hc (hev_nz ⟨0, by omega⟩)).1
      (hψ0.symm.trans hE0)
    refine ⟨(c⁻¹ : Kˣ), (c⁻¹ : Kˣ).ne_zero, ?_⟩
    have hD_ev0 : D_diag (evK ⟨0, by omega⟩) = fun j : Fin (2 * pairs.length) =>
        if j.1 = 0 then (1 : K) else 0 := by
      ext j
      dsimp only [D_diag, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, evK, scaleAt]
      by_cases hj : j.1 = 0
      · simp [hj, Pi.single_apply]
      · simp [hj, Pi.single_apply, Fin.ext_iff]
    have hlhs : (fun j : Fin (2 * pairs.length) => eQ (if j.1 = 0 then oneQ else zeroQ)) =
        D_diag (evK ⟨0, by omega⟩) := by
      rw [hD_ev0]; ext j; split_ifs <;> [exact heQ_one; exact heQ_zero]
    rw [hlhs, ← hc_eq, Units.smul_def, map_smul, smul_smul, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ c.ne_zero, one_smul]
  have hcollin_e1 : collinFin addT mulT zeroQ (cvecS S.q0)
      (fun j => if j.1 = 1 then oneQ else zeroQ) = true := by
    rw [collinFin_iff_of_equiv eQ heQ_zero heQ_mul _ _ (hcvec_nz S.q0), hvec_eq S.q0]
    obtain ⟨hc, hψ1⟩ := hD.coord S.q0
    have hE1 : ψ' S.q0 = Projectivization.mk K (evK ⟨1, by omega⟩) (hev_nz ⟨1, by omega⟩) := by
      exact hE ⟨1, by omega⟩
    obtain ⟨c, hc_eq⟩ := (Projectivization.mk_eq_mk_iff K _ _ hc (hev_nz ⟨1, by omega⟩)).1
      (hψ1.symm.trans hE1)
    refine ⟨(c⁻¹ : Kˣ), (c⁻¹ : Kˣ).ne_zero, ?_⟩
    have hD_ev1 : D_diag (evK ⟨1, by omega⟩) = fun j : Fin (2 * pairs.length) =>
        if j.1 = 1 then (1 : K) else 0 := by
      ext j
      dsimp only [D_diag, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, evK, scaleAt]
      by_cases hj : j.1 = 1
      · have h1d : (1 : ℕ) / 2 = 0 := rfl
        simp [hj, Pi.single_apply, h1d, div_self (hβ_ne ⟨0, by omega⟩)]
      · simp [hj, Pi.single_apply, Fin.ext_iff]
    have hlhs : (fun j : Fin (2 * pairs.length) => eQ (if j.1 = 1 then oneQ else zeroQ)) =
        D_diag (evK ⟨1, by omega⟩) := by
      rw [hD_ev1]; ext j; split_ifs <;> [exact heQ_one; exact heQ_zero]
    rw [hlhs, ← hc_eq, Units.smul_def, map_smul, smul_smul, Units.val_inv_eq_inv_val,
      inv_mul_cancel₀ c.ne_zero, one_smul]
  have hperp_check : ∀ x y : Fin M,
      perp x y = (stdSympFin addT mulT zeroQ pairs.length (cvecS x) (cvecS y) == zeroQ) := by
    intro x y
    obtain ⟨hcx, hψx⟩ := hD.coord x
    obtain ⟨hcy, hψy⟩ := hD.coord y
    apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, hperp_B' x y _ _ hcx hcy hψx hψy]
    have hzeq : stdSympFin addT mulT zeroQ pairs.length (cvecS x) (cvecS y) = zeroQ ↔
        eQ (stdSympFin addT mulT zeroQ pairs.length (cvecS x) (cvecS y)) = 0 :=
      ⟨fun h => by rw [h, heQ_zero], fun h => eQ.injective (h.trans heQ_zero.symm)⟩
    rw [hzeq, stdSympFin_eval_of_equiv eQ heQ_zero heQ_add heQ_mul, hvec_eq x, hvec_eq y, hB'_diag]
    exact ⟨fun h => by rw [h, mul_zero],
      fun h => (mul_eq_zero.1 h).resolve_left (inv_ne_zero (hβ_ne ⟨0, by omega⟩))⟩
  have hline_check : ∀ x y z : Fin M,
      line x y z = onLineFin addT mulT zeroQ (cvecS x) (cvecS y) (cvecS z) := by
    intro x y z
    obtain ⟨hcx, hψx⟩ := hD.coord x
    obtain ⟨hcy, hψy⟩ := hD.coord y
    obtain ⟨hcz, hψz⟩ := hD.coord z
    apply Bool.eq_iff_iff.2
    have hl_iff : line x y z = true ↔
        ∃ s t : K, Geometry.sv σ (Geometry.cvec line F z) =
          s • Geometry.sv σ (Geometry.cvec line F x) + t • Geometry.sv σ (Geometry.cvec line F y) := by
      have hon : line x y z = true ↔ OnLine (ψ' x) (ψ' y) (ψ' z) := by
        by_cases hxy : x = y
        · subst hxy
          rw [hline x x z]
          have h1 : OnLine (φ x) (φ x) (φ z) ↔ z = x := by
            simp only [OnLine, sup_idem]
            exact ⟨fun h => φ.injective (Projectivization.submodule_injective
              (Submodule.eq_of_le_of_finrank_eq h (by rw [Projectivization.finrank_submodule, Projectivization.finrank_submodule]))),
              fun h => h ▸ le_rfl⟩
          have h2 : OnLine (ψ' x) (ψ' x) (ψ' z) ↔ z = x := by
            simp only [OnLine, sup_idem]
            exact ⟨fun h => ψ'.injective (Projectivization.submodule_injective
              (Submodule.eq_of_le_of_finrank_eq h (by rw [Projectivization.finrank_submodule, Projectivization.finrank_submodule]))),
              fun h => h ▸ le_rfl⟩
          rw [h1, h2]
        · exact hψ' x y z hxy
      rw [hon, hψx, hψy, hψz, onLine_mk_iff]
      exact ⟨fun ⟨s, t, h⟩ => ⟨s, t, h.symm⟩, fun ⟨s, t, h⟩ => ⟨s, t, h.symm⟩⟩
    rw [hl_iff]
    simp only [onLineFin, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      collinFin_iff_of_equiv eQ heQ_zero heQ_mul _ _ (hcvec_nz z), hvec_eq]
    constructor
    · rintro ⟨s, t, hst⟩
      by_cases hs : s = 0
      · subst hs; rw [zero_smul, zero_add] at hst
        have ht : t ≠ 0 := fun h => hcz (by rw [hst, h, zero_smul])
        exact Or.inl (Or.inr ⟨t⁻¹, inv_ne_zero ht, by
          rw [hst, map_smul, smul_smul, inv_mul_cancel₀ ht, one_smul]⟩)
      · by_cases ht : t = 0
        · subst ht; rw [zero_smul, add_zero] at hst
          exact Or.inl (Or.inl ⟨s⁻¹, inv_ne_zero hs, by
            rw [hst, map_smul, smul_smul, inv_mul_cancel₀ hs, one_smul]⟩)
        · right
          let u : Fin q := eQ.symm (t / s)
          refine ⟨u, s⁻¹, inv_ne_zero hs, ?_⟩
          have heu : eQ u = t / s := eQ.apply_symm_apply _
          have hlin : D_diag (Geometry.sv σ (Geometry.cvec line F x)) +
              (t / s) • D_diag (Geometry.sv σ (Geometry.cvec line F y)) =
              s⁻¹ • D_diag (Geometry.sv σ (Geometry.cvec line F z)) := by
            rw [hst, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul,
              inv_mul_cancel₀ hs, one_smul, div_eq_inv_mul]
          ext j
          have hj := congrFun hlin j
          change eQ (addT (cvecS x j) (mulT u (cvecS y j))) =
            s⁻¹ * D_diag (Geometry.sv σ (Geometry.cvec line F z)) j
          rw [heQ_add, heQ_mul, heu,
            show eQ (cvecS x j) = D_diag (Geometry.sv σ (Geometry.cvec line F x)) j from congrFun (hvec_eq x) j,
            show eQ (cvecS y j) = D_diag (Geometry.sv σ (Geometry.cvec line F y)) j from congrFun (hvec_eq y) j]
          exact hj
    · rintro ((⟨c, hc, hlin⟩ | ⟨c, hc, hlin⟩) | ⟨u, c, hc, hlin⟩)
      · refine ⟨c⁻¹, 0, D_diag.injective ?_⟩
        rw [zero_smul, add_zero, map_smul, hlin, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · refine ⟨0, c⁻¹, D_diag.injective ?_⟩
        rw [zero_smul, zero_add, map_smul, hlin, smul_smul, inv_mul_cancel₀ hc, one_smul]
      · refine ⟨c⁻¹, c⁻¹ * eQ u, D_diag.injective ?_⟩
        rw [map_add, map_smul, map_smul]
        have hsum : D_diag (Geometry.sv σ (Geometry.cvec line F x)) +
            eQ u • D_diag (Geometry.sv σ (Geometry.cvec line F y)) =
            c • D_diag (Geometry.sv σ (Geometry.cvec line F z)) := by
          ext j
          have hj := congrFun hlin j
          change D_diag (Geometry.sv σ (Geometry.cvec line F x)) j +
              eQ u * D_diag (Geometry.sv σ (Geometry.cvec line F y)) j =
              c * D_diag (Geometry.sv σ (Geometry.cvec line F z)) j
          rw [← congrFun (hvec_eq x) j, ← congrFun (hvec_eq y) j, ← heQ_mul, ← heQ_add]
          exact hj
        calc D_diag (Geometry.sv σ (Geometry.cvec line F z))
            = c⁻¹ • (c • D_diag (Geometry.sv σ (Geometry.cvec line F z))) := by
              rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
          _ = c⁻¹ • (D_diag (Geometry.sv σ (Geometry.cvec line F x)) +
                eQ u • D_diag (Geometry.sv σ (Geometry.cvec line F y))) := by rw [hsum]
          _ = c⁻¹ • D_diag (Geometry.sv σ (Geometry.cvec line F x)) +
                (c⁻¹ * eQ u) • D_diag (Geometry.sv σ (Geometry.cvec line F y)) := by
              rw [smul_add, smul_smul]
  unfold verifySympSpaceB
  simp only [S, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, List.any_eq_true, true_and, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm5, hMn⟩, hM_card⟩, hverifyField⟩, hcollin_e0⟩, hcollin_e1⟩, hcvec_nz⟩,
    fun x y => Bool.eq_iff_iff.2 (by rw [beq_iff_eq, hcollin_xy])⟩, hperp_check⟩, hline_check⟩

end GaloisGroups.E2E.Primitive

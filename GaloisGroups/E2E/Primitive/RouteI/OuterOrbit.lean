import GaloisGroups.E2E.Primitive.PhaseD_AS.CoreHelpers
import GaloisGroups.E2E.Primitive.ComplexA4Bridge.P1Vandermonde
import GaloisGroups.E2E.Primitive.WreathLift.GiantCoreHelpers
import GaloisGroups.E2E.Interface.Contracts2

/-!
# Route I outer orbit step (`GaloisGroups.E2E.Primitive.RouteI.OuterOrbit`)

The outer step of Route I recovers `G` from a `V`-invariant separator `θ` on a coset transversal
`cosets` of `V` in `A`, where `V ≤ T ≤ G ≤ A` and `genGroup tGens = T`. Unlike the `P_1^{(m)}`
outer step, `V` is not assumed normal in `A`, so the quotient `A/V` is not a group and no Landau
call is available. Instead the values `θ(c_j)` are separated by a labelled resolvent
(`Core.labResP`), whose irreducible factors are the orbits of `G` on the transversal
(`factorOrbitsOfP`).

`routeIOuterOrbitP` factors the resolvent, keeps the blocks that contain the coset of `1`, dedups
the union of those blocks, and outputs `tGens ++ {c_j}`. Block membership is exactly membership in
the `G`-orbit of the coset of `1` (`factorOrbitsP_spec`), so the returned coset representatives are
the elements of `G/V`, and since `V ≤ genGroup tGens` they suffice together with `tGens`.

Contents:
* `cosetIndexOfOne`, `cosetIndexOfOne_eq_some`: the index of the coset `1`.
* `orbitBlockOf`, `mem_orbitBlockOf`, `length_orbitBlockOf_le`: union of the blocks through `i0`.
* `routeIOuterOrbitP`, `routeIOuterOrbitP_spec`, `routeIOuterOrbitP_cost`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.RouteI

open Polynomial Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E

/-! ## 1. Index of the coset `1` -/

section CosetIndex

variable {n : ℕ}

/-- The index of the coset `1` in a transversal `cosets`, if `1` occurs in it. -/
def cosetIndexOfOne (cosets : List (Perm (Fin n))) : Option (Fin cosets.length) :=
  (List.finRange cosets.length).find? fun i => decide (cosets.get i = 1)

/-- A transversal containing `1` has a computable index whose coset is `1`. -/
theorem cosetIndexOfOne_eq_some (cosets : List (Perm (Fin n)))
    (h : (1 : Perm (Fin n)) ∈ cosets) :
    ∃ i : Fin cosets.length, cosetIndexOfOne cosets = some i ∧ cosets.get i = 1 := by
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 h
  have hmem : ∃ i : Fin cosets.length, cosets.get i = 1 := ⟨⟨k, hk⟩, hget⟩
  cases hf : cosetIndexOfOne cosets with
  | none =>
    exfalso
    obtain ⟨i, hi⟩ := hmem
    have hno := List.find?_eq_none.1 hf i (List.mem_finRange i)
    simp only [decide_eq_true_eq] at hno
    exact hno hi
  | some j =>
    refine ⟨j, rfl, ?_⟩
    have hit := List.find?_some hf
    simpa using hit

end CosetIndex

/-! ## 2. Union of the blocks through a fixed index -/

section OrbitBlock

variable {N : ℕ}

/-- The union of the blocks of `blocks` that contain `i0`, without repetitions. -/
def orbitBlockOf (blocks : List (List (Fin N))) (i0 : Fin N) : List (Fin N) :=
  ((blocks.filter fun B => decide (i0 ∈ B)).flatMap id).dedup

/-- Membership in `orbitBlockOf blocks i0`: belonging to a block that contains `i0`. -/
theorem mem_orbitBlockOf {blocks : List (List (Fin N))} {i0 j : Fin N} :
    j ∈ orbitBlockOf blocks i0 ↔ ∃ B ∈ blocks, i0 ∈ B ∧ j ∈ B := by
  unfold orbitBlockOf
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨B, hB, hj⟩
    obtain ⟨hBmem, hi0⟩ := List.mem_filter.1 hB
    exact ⟨B, hBmem, by simpa using hi0, hj⟩
  · rintro ⟨B, hB, hi0, hj⟩
    exact ⟨B, List.mem_filter.2 ⟨hB, by simpa using hi0⟩, hj⟩

/-- The union of blocks through `i0` has at most `N` entries. -/
theorem length_orbitBlockOf_le (blocks : List (List (Fin N))) (i0 : Fin N) :
    (orbitBlockOf blocks i0).length ≤ N := by
  have h := List.Nodup.length_le_card (List.nodup_dedup (l := (blocks.filter
    fun B => decide (i0 ∈ B)).flatMap id))
  simpa [orbitBlockOf] using h

end OrbitBlock

/-! ## 3. The outer orbit program -/

/-- Outer step of Route I: factor the labelled resolvent of the separator values `θ(c_j)`, keep the
blocks through the coset of `1`, and return `tGens` together with the corresponding coset
representatives.

Uncharged local steps: `cosetIndexOfOne` (one `O(|cosets|)` lookup), `orbitBlockOf`
(`O(|cosets|²)` list operations) and the final list concatenation. -/
def routeIOuterOrbitP (f : ℤ[X]) (a : List (ℚ × ℚ))
    (tGens cosets : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  match cosetIndexOfOne cosets with
  | none => pure none
  | some i0 =>
    if _hne : 0 < cosets.length then
      let res ← Core.labResP f a cosets.length (fun i => theta.relabel (cosets.get i))
      match res with
      | none => pure none
      | some (H, b) =>
        if _hdeg : H.natDegree = cosets.length then
          let blocks ← factorOrbitsOfP cosets.length H b
          Core.stepsP (cosets.length + tGens.length + 1)
          pure (some (tGens ++ (orbitBlockOf blocks i0).map fun j => cosets.get j))
        else pure none
    else pure none

/-! ## 4. Correctness -/

/-- **Correctness of `routeIOuterOrbitP`.** Let `V ≤ T ≤ G ≤ A`, `genGroup tGens = T`, `cosets` a
transversal of `V` in `A` containing `1`, and `θ` a `V`-invariant separator on `cosets` whose values
are pairwise distinct. Then the program returns generators of `G = GalLab f ℓ` of length at most
`|tGens| + |cosets|`. -/
theorem routeIOuterOrbitP_spec {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (V T A : Subgroup (Perm (Fin f.natDegree)))
    {tGens : List (Perm (Fin f.natDegree))} (hT : genGroup tGens = T)
    (hVT : V ≤ T) (hTG : T ≤ GalLab f ℓ) (hGA : GalLab f ℓ ≤ A)
    (cosets : List (Perm (Fin f.natDegree)))
    (_hcosA : ∀ j : Fin cosets.length, cosets.get j ∈ A)
    (hc1 : (1 : Perm (Fin f.natDegree)) ∈ cosets)
    (hcos : ∀ c ∈ A, ∀ j : Fin cosets.length,
      ∃ j' : Fin cosets.length, ∃ s ∈ V, c * cosets.get j = cosets.get j' * s)
    (hcos_uniq : ∀ j₁ j₂ : Fin cosets.length, ∀ s ∈ V,
      cosets.get j₁ = cosets.get j₂ * s → j₁ = j₂)
    (theta : SLP f.natDegree)
    (htheta_inv : ∀ s ∈ V, ∀ x : Fin f.natDegree → ℂ, (theta.relabel s).eval x = theta.eval x)
    (htheta_inj : Function.Injective fun j => slpVal ℓ (theta.relabel (cosets.get j))) :
    ∃ gens, (routeIOuterOrbitP f a tGens cosets theta).run O = some gens ∧
      genGroup gens = GalLab f ℓ ∧ gens.length ≤ tGens.length + cosets.length := by
  classical
  have hne : 0 < cosets.length := List.length_pos_of_mem hc1
  -- 1. Labelled resolvent over the coset transversal.
  have hstab : ∀ π ∈ GalLab f ℓ,
      (Finset.univ.val.map fun j => slpVal ℓ ((theta.relabel (cosets.get j)).relabel ⇑π)) =
        Finset.univ.val.map fun j => slpVal ℓ (theta.relabel (cosets.get j)) :=
    fun π hπ => ComplexA4Bridge.slp_cosets_stable ℓ V A hGA cosets hcos hcos_uniq theta
      htheta_inv π hπ
  have hlab := Core.labRes_spec hO hg cosets.length
    (fun i => theta.relabel (cosets.get i)) hstab
  have hsome : (Core.labResP f a cosets.length
      (fun i => theta.relabel (cosets.get i))).run O ≠ none :=
    fun h0 => hlab.1.1 h0 htheta_inj
  obtain ⟨⟨H, b⟩, hres⟩ := Option.ne_none_iff_exists'.1 hsome
  obtain ⟨hH_prod, hb_app⟩ := hlab.2 H b hres
  have hdeg : H.natDegree = cosets.length := natDegree_of_prod hH_prod
  -- 2. The action of `A` on the coset indices.
  let stepA : Perm (Fin f.natDegree) → Fin cosets.length → Fin cosets.length := fun c idx =>
    if ha : c ∈ A then Classical.choose (hcos c ha idx) else idx
  have hstep_spec : ∀ c (hc : c ∈ A) idx,
      ∃ s ∈ V, c * cosets.get idx = cosets.get (stepA c idx) * s := fun c hc idx => by
    simp only [stepA, dite_eq_left hc]
    exact Classical.choose_spec (hcos c hc idx)
  have hval : ∀ (c : Perm (Fin f.natDegree)), c ∈ GalLab f ℓ → ∀ j : Fin cosets.length,
      slpVal ℓ ((theta.relabel (cosets.get j)).relabel c) =
        slpVal ℓ (theta.relabel (cosets.get (stepA c j))) := by
    intro c hc j
    obtain ⟨s, hs, hsc⟩ := hstep_spec c (hGA hc) j
    simp only [slpVal]
    rw [slp_relabel_comp theta c (cosets.get j), hsc,
      ← slp_relabel_comp theta (cosets.get (stepA c j)) s]
    rw [SLP.eval_relabel (theta.relabel s) (cosets.get (stepA c j)), htheta_inv s hs,
      ← SLP.eval_relabel theta (cosets.get (stepA c j))]
  have heq : Core.Equivariant ℓ stepA
      (fun j : Fin cosets.length => (theta.relabel (cosets.get j)).toMvPolynomial) := by
    intro c hc j
    rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal, hval c hc j, slpVal_eq_exprVal]
  -- 3. The blocks of the resolvent factorisation.
  have horb := factorOrbitsP_spec (O := O) hO (N := cosets.length) (H := H) (b := b)
    (fun i => theta.relabel (cosets.get i)) stepA heq htheta_inj hH_prod hb_app
  obtain ⟨_, hiff, _⟩ := horb
  obtain ⟨i0, hi0, hi0get⟩ := cosetIndexOfOne_eq_some cosets hc1
  let blocks : List (List (Fin cosets.length)) :=
    (factorOrbitsOfP cosets.length H b).run O
  have hblocks : (factorOrbitsOfP cosets.length H b).run O = blocks := rfl
  let reps : List (Fin cosets.length) := orbitBlockOf blocks i0
  have hreps : orbitBlockOf blocks i0 = reps := rfl
  rw [hblocks] at hiff
  -- 4. Every index of a block through `i0` is in the `G`-orbit of `i0`.
  have hreps_orbit : ∀ j ∈ reps, ∃ c ∈ GalLab f ℓ, stepA c i0 = j := fun j hj =>
    (hiff i0 j).1 (mem_orbitBlockOf.1 hj)
  -- 5. The corresponding coset representatives lie in `G`.
  have hreps_mem : ∀ j ∈ reps, cosets.get j ∈ GalLab f ℓ := by
    intro j hj
    obtain ⟨c, hc, hstep⟩ := hreps_orbit j hj
    obtain ⟨s, hs, hsc⟩ := hstep_spec c (hGA hc) i0
    have hc_eq : c = cosets.get j * s := by
      rw [hstep] at hsc
      rwa [hi0get, mul_one] at hsc
    have hconj : cosets.get j = c * s⁻¹ := by rw [hc_eq]; group
    rw [hconj]
    exact (GalLab f ℓ).mul_mem hc ((GalLab f ℓ).inv_mem (hTG (hVT hs)))
  -- 6. Every `g ∈ G` has its coset index in the block of `i0`.
  have hstep_mem : ∀ c ∈ GalLab f ℓ, stepA c i0 ∈ reps := fun c hc =>
    mem_orbitBlockOf.2 ((hiff i0 (stepA c i0)).2 ⟨c, hc, rfl⟩)
  -- 7. Generation.
  have hgen_le : genGroup (tGens ++ reps.map fun j => cosets.get j) ≤ GalLab f ℓ := by
    refine (Subgroup.closure_le _).2 ?_
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have hxT : x ∈ T := by rw [← hT]; exact Subgroup.subset_closure hx
      exact hTG hxT
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact hreps_mem j hj
  have hgen_ge : GalLab f ℓ ≤ genGroup (tGens ++ reps.map fun j => cosets.get j) := by
    intro c hc
    obtain ⟨s, hs, hsc⟩ := hstep_spec c (hGA hc) i0
    have hcs : c = cosets.get (stepA c i0) * s := by
      have h := hsc
      rwa [hi0get, mul_one] at h
    have h1 : cosets.get (stepA c i0) ∈ genGroup (tGens ++ reps.map fun j => cosets.get j) :=
      Subgroup.subset_closure (List.mem_append.2 (Or.inr
        (List.mem_map.2 ⟨stepA c i0, hstep_mem c hc, rfl⟩)))
    have h2 : s ∈ genGroup (tGens ++ reps.map fun j => cosets.get j) := by
      have hsT : s ∈ genGroup tGens := by rw [hT]; exact hVT hs
      exact Subgroup.closure_mono (List.subset_append_left tGens _) hsT
    rw [hcs]
    exact (genGroup _).mul_mem h1 h2
  have hlen : (tGens ++ reps.map fun j => cosets.get j).length ≤
      tGens.length + cosets.length := by
    simp only [List.length_append, List.length_map]
    have h : reps.length ≤ cosets.length := length_orbitBlockOf_le blocks i0
    omega
  refine ⟨tGens ++ reps.map fun j => cosets.get j, ?_, le_antisymm hgen_le hgen_ge, hlen⟩
  simp only [routeIOuterOrbitP, hi0, hne, ↓reduceDIte, Prog.run_bind, hres, hdeg,
    Prog.run_pure', hblocks, hreps]

/-! ## 5. Cost -/

/-- **Cost of `routeIOuterOrbitP`**: polynomial in `deg f`, the input size, `|tGens|`, `|cosets|`
and `slpMeasure θ`. -/
theorem routeIOuterOrbitP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ))
      (tGens cosets : List (Perm (Fin f.natDegree))) (theta : SLP f.natDegree),
      (routeIOuterOrbitP f a tGens cosets theta).cost O ≤
        K * (f.natDegree + inSize f a + tGens.length + cosets.length + slpMeasure theta + 2) ^ K := by
  obtain ⟨Kl, hKl⟩ := Core.labRes_cost hO hA
  obtain ⟨Kf, hKf⟩ := factorOrbitsOfP_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Xfn : ℕ → ℕ := fun Y => Y + Y * Y
  let G : ℕ → ℕ := fun Y =>
    Kl * (Xfn Y + 2) ^ Kl +
      (Kf * (Kl * (Xfn Y + 2) ^ Kl + 2) ^ Kf + (Y + 1) * (K₀ * 3 ^ K₀))
  have hXfn : Core.PolyB Xfn := Core.polyB_add Core.polyB_id
    (Core.polyB_mul Core.polyB_id Core.polyB_id)
  have hResB : Core.PolyB fun Y => Kl * (Xfn Y + 2) ^ Kl :=
    Core.polyB_mul (Core.polyB_const Kl)
      (Core.polyB_pow (Core.polyB_add hXfn (Core.polyB_const 2)) Kl)
  have hG : Core.PolyB G := Core.polyB_add hResB (Core.polyB_add
    (Core.polyB_mul (Core.polyB_const Kf)
      (Core.polyB_pow (Core.polyB_add hResB (Core.polyB_const 2)) Kf))
    (Core.polyB_mul (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) (Core.polyB_const _)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a tGens cosets theta => le_trans ?_ (hK _)⟩
  set Y := f.natDegree + inSize f a + tGens.length + cosets.length + slpMeasure theta
  unfold routeIOuterOrbitP
  cases hindex : cosetIndexOfOne cosets with
  | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
  | some i0 =>
    split_ifs with hne
    · rw [Prog.cost_bind]
      have hsumE : ∑ j : Fin cosets.length, slpMeasure (theta.relabel (cosets.get j))
          = cosets.length * slpMeasure theta := by
        simp only [ComplexA4Bridge.slpMeasure_relabel, Finset.sum_const, Finset.card_fin,
          smul_eq_mul]
      have hXbd : f.natDegree + inSize f a + cosets.length +
          ∑ j, slpMeasure (theta.relabel (cosets.get j)) ≤ Xfn Y := by
        rw [hsumE]
        have hmul : cosets.length * slpMeasure theta ≤ Y * Y :=
          Nat.mul_le_mul (by omega) (by omega)
        simp only [Xfn]; omega
      obtain ⟨hsz, hc1⟩ := hKl f a cosets.length (fun i => theta.relabel (cosets.get i))
      have hc1' : (Core.labResP f a cosets.length
          (fun i => theta.relabel (cosets.get i))).cost O ≤ Kl * (Xfn Y + 2) ^ Kl :=
        hc1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
      cases hres : (Core.labResP f a cosets.length
          (fun i => theta.relabel (cosets.get i))).run O with
      | none =>
        simp only [Prog.cost_pure', add_zero]
        exact hc1'.trans (by simp only [G]; omega)
      | some p =>
        rcases p with ⟨H, b⟩
        dsimp only
        split_ifs with hdeg
        · rw [Prog.cost_bind]
          have hszH : polySize H + approxListSize b ≤ Kl * (Xfn Y + 2) ^ Kl :=
            (hsz H b hres).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
          have hfc : (factorOrbitsOfP cosets.length H b).cost O ≤
              Kf * (Kl * (Xfn Y + 2) ^ Kl + 2) ^ Kf :=
            (hKf cosets.length H b).trans (Nat.mul_le_mul_left _
              (Nat.pow_le_pow_left (by omega) _))
          simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
          have hst : (Core.stepsP (cosets.length + tGens.length + 1)).cost O ≤
              (Y + 1) * (K₀ * 3 ^ K₀) :=
            (Core.cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ (by omega))
          have htot := Nat.add_le_add hc1' (Nat.add_le_add hfc hst)
          refine htot.trans ?_
          simp only [G]; omega
        · simp only [Prog.cost_pure', add_zero]
          exact hc1'.trans (by simp only [G]; omega)
    · simp only [Prog.cost_pure']
      exact Nat.zero_le _

#assert_computable routeIOuterOrbitP

end GaloisGroups.E2E.Primitive.RouteI

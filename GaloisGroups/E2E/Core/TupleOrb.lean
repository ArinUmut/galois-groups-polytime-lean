import Mathlib
import GaloisGroups.E2E.Core.TransCost

/-!
# Orbits on injective tuples (Lemma 2.5, tuples)

For a constant `c` with injective tuple values `θ_x = Σ_i c^i α_{x_i}` (found by the search of
`transP`), `orbitsWithP` factors the resolvent `R = ∏_x (X - θ_x)` over `ℚ`, approximates the
roots of each factor `h` to `K + 2` bits and returns, for each `h`, the block of tuples `y` whose
approximate value `θ̃_y` lies within `2^{-K}` of an approximate root of `h`.

* `mem_block_iff`: `y` lies in the block of `h` iff `h(θ_y) = 0`; the margin comes from the
  separation `|θ_x - θ_y| ≥ 2 · 2^{-K}` (`tuple_sep`).
* `orbitsWith_spec`, `tupleOrb_spec`: the blocks are the orbits of `G` on tuples.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

noncomputable section

variable {O : GOracle}

/-- Some approximate root `r ∈ rs` has `abs(r - v)² ≤ θ`.

Uncharged local steps: the Boolean `or` per element; each element is charged by its queries. -/
def closeP (θ : ℚ) (v : ℚ × ℚ) (rs : List (ℚ × ℚ)) : GProg Bool :=
  rs.foldlM (fun b r => do
    let d ← distSqP r v
    let le ← qleP d θ
    pure (b || le)) false

theorem run_closeP (hO : Level0Spec O) (θ : ℚ) (v : ℚ × ℚ) (rs : List (ℚ × ℚ)) :
    (closeP θ v rs).run O = true ↔ ∃ r ∈ rs, distSq r v ≤ θ := by
  have key : ∀ (l : List (ℚ × ℚ)) (b : Bool), l.foldl (fun b r => b || decide (distSq r v ≤ θ)) b
      = true ↔ b = true ∨ ∃ r ∈ l, distSq r v ≤ θ := by
    intro l
    induction l with
    | nil => intro b; simp
    | cons r l ih =>
      intro b
      rw [List.foldl_cons, ih]
      simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, exists_eq_or_imp]
      tauto
  rw [closeP, run_foldlM]
  have : (fun b r => ((do
      let d ← distSqP r v
      let le ← qleP d θ
      pure (b || le) : GProg Bool)).run O) = fun b r => b || decide (distSq r v ≤ θ) := by
    funext b r
    simp [run_distSqP hO, run_qleP hO]
  rw [this, key]
  simp

/-- The block of tuples attached to a factor `h`.

Uncharged local steps: `Ωl.zip vals`, the filter and the projection: `O(N)` list cells; the `N` proximity tests are charged by their queries. -/
def blockP {t n : ℕ} (θ : ℚ) (P : ℕ) (Ωl : List (Fin t ↪ Fin n)) (vals : List (ℚ × ℚ))
    (h : ℤ[X]) : GProg (List (Fin t ↪ Fin n)) := do
  let rs ← approxP h P
  let flags ← (Ωl.zip vals).mapM fun p => do
    let b ← closeP θ p.2 rs
    pure (p.1, b)
  pure ((flags.filter (·.2)).map (·.1))

theorem zip_map_self {α β : Type*} (l : List α) (g : α → β) :
    l.zip (l.map g) = l.map fun x => (x, g x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem mem_run_blockP (hO : Level0Spec O) {t n : ℕ} (θ : ℚ) (P : ℕ) (Ωl : List (Fin t ↪ Fin n))
    (g : (Fin t ↪ Fin n) → ℚ × ℚ) (h : ℤ[X]) (y : Fin t ↪ Fin n) :
    y ∈ (blockP θ P Ωl (Ωl.map g) h).run O ↔
      y ∈ Ωl ∧ ∃ r ∈ ansRoots O h P, distSq r (g y) ≤ θ := by
  simp only [blockP, Prog.run_bind, Prog.run_mapM, Prog.run_pure', zip_map_self, List.map_map]
  change y ∈ ((List.map (fun x => (x, (closeP θ (g x) (ansRoots O h P)).run O)) Ωl).filter
    (·.2)).map (·.1) ↔ _
  rw [← run_closeP hO θ (g y)]
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨y', b⟩, ⟨⟨x, hx, hxe⟩, hb⟩, rfl⟩
    simp only [Prod.mk.injEq] at hxe
    obtain ⟨rfl, rfl⟩ := hxe
    exact ⟨hx, hb⟩
  · rintro ⟨hy, hc⟩
    exact ⟨(y, true), ⟨⟨y, hy, by rw [hc]⟩, rfl⟩, rfl⟩

/-- The approximate value of the tuple `y` used by the test for `c`. -/
def tupVal (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (t c : ℕ) (y : Fin t ↪ Fin f.natDegree) :
    ℚ × ℚ :=
  (tupleSLP c y).evalApprox (tP f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
    (labPts O f a (tP f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c))

theorem tupVal_err (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (t c : ℕ) (y : Fin t ↪ Fin f.natDegree) :
    ‖toC (tupVal O f a t c y) - exprVal ℓ (tupleExpr c y)‖ ≤
      ((2 : ℝ) ^ tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)⁻¹ / 4 := by
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  refine (tupleVal_err hO hg c y (by simp only [tP]; omega)).trans (le_of_eq ?_)
  simp only [tP]
  rw [pow_add, pow_add, mul_inv, mul_inv]
  field_simp
  ring

theorem quarter_pow_cast (K : ℕ) : (((1 / 4 : ℚ) ^ K : ℚ) : ℝ) = (((2 : ℝ) ^ K)⁻¹) ^ 2 := by
  push_cast; rw [inv_pow, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [one_div, inv_pow]

/-- **The block of a factor**: for monic irreducible `h` whose roots are tuple values, `y` passes
the test iff `h(θ_y) = 0`. -/
theorem mem_block_iff (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {t c : ℕ} (hc : 1 ≤ c)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x))
    {h : ℤ[X]} (hmon : h.Monic) (hirr : Irreducible h)
    (hroots : ∀ z : ℂ, aeval z h = 0 → ∃ x : Fin t ↪ Fin f.natDegree, z = exprVal ℓ (tupleExpr c x))
    (y : Fin t ↪ Fin f.natDegree) :
    (∃ r ∈ ansRoots O h (tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c + 2),
        distSq r (tupVal O f a t c y) ≤ (1 / 4) ^ tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c) ↔
      aeval (exprVal ℓ (tupleExpr c y)) h = 0 := by
  have ⟨hm, _, _, _⟩ := hg
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set K := tK f t N c
  set u : ℝ := ((2 : ℝ) ^ K)⁻¹
  have hu : 0 < u := by positivity
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
  have hε : ∀ y, ‖toC (tupVal O f a t c y) - v y‖ ≤ u / 4 := fun y => tupVal_err hO hg t c y
  have hsepQ : (fQ h).Separable := (irreducible_map_rat hmon.isPrimitive hirr).separable
  set rs := ansRoots O h (K + 2)
  obtain ⟨e, he⟩ : ∃ e : Fin rs.length ≃ (fQ h).rootSet ℂ,
      ∀ i, ‖toC (rs.get i) - e i‖ < (2 : ℝ) ^ (-((K + 2 : ℕ) : ℤ)) := hO.pan h (K + 2) hmon hsepQ
  have h2 : (2 : ℝ) ^ (-((K + 2 : ℕ) : ℤ)) = u / 4 := by
    rw [zpow_neg, zpow_natCast, pow_add, mul_inv]; ring
  constructor
  · rintro ⟨r, hr, hd⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hr
    have hei := he i
    rw [h2] at hei
    have hρ := (e i).2
    rw [mem_rootSet] at hρ
    have hρh : aeval (e i : ℂ) h = 0 := by rw [← aeval_fQ]; exact hρ.2
    obtain ⟨x, hx⟩ := hroots _ hρh
    rw [← Rat.cast_le (K := ℝ), distSq_cast, quarter_pow_cast] at hd
    have hd' : ‖toC (rs.get i) - toC (tupVal O f a t c y)‖ ≤ u := by
      by_contra hlt
      push_neg at hlt
      have := pow_lt_pow_left₀ hlt hu.le two_ne_zero
      linarith
    have hxy : x = y := by
      by_contra hne
      have hs := tuple_sep hm ℓ hc hinj hne
      change 2 * u ≤ ‖v x - v y‖ at hs
      have tri : ‖v x - v y‖ ≤ ‖v x - toC (rs.get i)‖ +
          ‖toC (rs.get i) - toC (tupVal O f a t c y)‖ + ‖toC (tupVal O f a t c y) - v y‖ := by
        calc ‖v x - v y‖ = ‖(v x - toC (rs.get i)) +
              (toC (rs.get i) - toC (tupVal O f a t c y)) + (toC (tupVal O f a t c y) - v y)‖ := by
              congr 1; ring
          _ ≤ _ := norm_add₃_le
      have e1 : ‖v x - toC (rs.get i)‖ < u / 4 := by
        rw [norm_sub_rev]
        show ‖toC (rs.get i) - exprVal ℓ (tupleExpr c x)‖ < u / 4
        rw [← hx]; exact hei
      have e2 := hε y
      linarith
    rw [← hxy]
    show aeval (exprVal ℓ (tupleExpr c x)) h = 0
    rw [← hx]
    exact hρh
  · intro hy
    have hmem : v y ∈ (fQ h).rootSet ℂ :=
      (mem_rootSet).2 ⟨(hmon.map _).ne_zero, by rw [aeval_fQ]; exact hy⟩
    set i := e.symm ⟨v y, hmem⟩
    refine ⟨rs.get i, List.get_mem _ _, ?_⟩
    have hei := he i
    rw [h2] at hei
    have hei' : ‖toC (rs.get i) - v y‖ < u / 4 := by
      have : (e i : ℂ) = v y := by simp [i]
      rwa [this] at hei
    have hd : ‖toC (rs.get i) - toC (tupVal O f a t c y)‖ ≤ u / 2 := by
      have := norm_sub_le_norm_sub_add_norm_sub (toC (rs.get i)) (v y) (toC (tupVal O f a t c y))
      rw [norm_sub_rev (v y)] at this
      linarith [hε y]
    rw [← Rat.cast_le (K := ℝ), distSq_cast, quarter_pow_cast]
    have := pow_le_pow_left₀ (norm_nonneg _) hd 2
    nlinarith

/-- The orbits for a constant `c` with injective tuple values.

Uncharged local steps: building the `N` tuple programs `tupleSLP c x` (`4t + 1` gates each, as in `resolventTestP`); the rest is charged by `valsS`, `symPolySLPP`, `factorQP` and `blockP`. -/
def orbitsWithP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t c : ℕ) :
    GProg (List (List (Fin t ↪ Fin f.natDegree))) := do
  let N := (tupleList t f.natDegree).length
  let θ ← powQP (1 / 4) (tK f t N c)
  let vals ← valsS f a (tP f t N c) ((tupleList t f.natDegree).map (tupleSLP c))
  let R ← symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))
  let F ← factorQP R
  F.mapM (blockP θ (tK f t N c + 2) (tupleList t f.natDegree) vals)

/-- **Correctness of `orbitsWithP`.** -/
theorem orbitsWith_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {t c : ℕ} (hc : 1 ≤ c)
    (hinj : Function.Injective fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) :
    (∀ x : Fin t ↪ Fin f.natDegree, ∃ B ∈ (orbitsWithP f a t c).run O, x ∈ B) ∧
      ∀ x y : Fin t ↪ Fin f.natDegree, ((∃ B ∈ (orbitsWithP f a t c).run O, x ∈ B ∧ y ∈ B) ↔
        ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y) := by
  have ⟨hm, _, _, _⟩ := hg
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set K := tK f t N c
  set Ωl := tupleList t f.natDegree
  set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
  set R := (symPolySLPP f a (Ωl.map (tupleSLP c))).run O
  have hR := symPolySLP_spec hO hg _ (tuple_stable_slp ℓ t c)
  rw [prod_tupleList_slp] at hR
  change R.map (Int.castRingHom ℂ) = ∏ x, (X - C (v x)) at hR
  have hRm : R.Monic := by
    refine monic_of_injective (Int.castRingHom ℂ).injective_int ?_
    rw [hR]
    exact monic_prod_of_monic _ _ fun x _ => monic_X_sub_C _
  obtain ⟨hF1, hF2⟩ := hO.lll R hRm
  set F := ansFactorQ O R
  set blk : ℤ[X] → List (Fin t ↪ Fin f.natDegree) := fun h =>
    (blockP ((1 / 4) ^ K) (K + 2) Ωl (Ωl.map (tupVal O f a t c)) h).run O
  have hrun : (orbitsWithP f a t c).run O = F.map blk := by
    simp only [orbitsWithP, Prog.run_bind, run_powQP hO, run_valsS, List.map_map, Prog.run_mapM,
      run_factorQP, length_tupleList]
    rfl
  have haevalR : ∀ z : ℂ, aeval z R = ∏ x, (z - v x) := by
    intro z
    rw [aeval_def, eval₂_eq_eval_map, algebraMap_int_eq, hR, eval_prod]
    simp
  have hroots : ∀ h ∈ F, ∀ z : ℂ, aeval z h = 0 → ∃ x, z = v x := by
    intro h hh z hz
    obtain ⟨q, hq⟩ : h ∣ R := hF2 ▸ List.dvd_prod hh
    have h0 : aeval z R = 0 := by rw [hq, map_mul, hz, zero_mul]
    rw [haevalR] at h0
    obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
    exact ⟨x, sub_eq_zero.1 hx⟩
  have hcover : ∀ x, ∃ h ∈ F, aeval (v x) h = 0 := by
    intro x
    have h0 : aeval (v x) R = 0 := by
      rw [haevalR]; exact Finset.prod_eq_zero (Finset.mem_univ x) (sub_self _)
    rw [← hF2, map_list_prod, List.prod_eq_zero_iff, List.mem_map] at h0
    obtain ⟨h, hh, h0⟩ := h0
    exact ⟨h, hh, h0⟩
  have hmemB : ∀ h ∈ F, ∀ y, y ∈ blk h ↔ aeval (v y) h = 0 := by
    intro h hh y
    simp only [blk]
    rw [mem_run_blockP hO, mem_block_iff hO hg hc hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) y]
    simp only [Ωl, mem_tupleList, true_and]
    rfl
  rw [hrun]
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · obtain ⟨h, hh, hx⟩ := hcover x
    exact ⟨blk h, List.mem_map.2 ⟨h, hh, rfl⟩, (hmemB h hh x).2 hx⟩
  · constructor
    · rintro ⟨B, hB, hxB, hyB⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
      obtain ⟨π, hπ, he⟩ := orbit_of_factor ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c)
        hinj (hF1 h hh).1 (hF1 h hh).2 ((hmemB h hh x).1 hxB) ((hmemB h hh y).1 hyB)
      exact ⟨π, hπ, he⟩
    · rintro ⟨π, hπ, he⟩
      obtain ⟨h, hh, hx⟩ := hcover x
      exact ⟨blk h, List.mem_map.2 ⟨h, hh, rfl⟩, (hmemB h hh x).2 hx, (hmemB h hh y).2
        (factor_of_orbit ℓ tupleAct (tupleExpr c) (tupleExpr_equivariant ℓ t c) hinj
          ⟨π, hπ, he⟩ hx)⟩

/-- **The orbits of `G` on injective `t`-tuples.**

Uncharged local steps: as `transP`: `tupleList t n` charged by `stepsP (N (t + 1))` and the scan `cands.find?` charged by `stepsP (t N² + 1)`. -/
def tupleOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) :
    GProg (List (List (Fin t ↪ Fin f.natDegree))) := do
  let N := (tupleList t f.natDegree).length
  stepsP (N * (t + 1))
  let cands ← candsP f a t
  stepsP (t * N ^ 2 + 1)
  match cands.find? (·.2) with
  | none => pure []
  | some p => orbitsWithP f a t p.1

/-- **Correctness of `tupleOrbP`.** -/
theorem tupleOrb_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (t : ℕ) :
    (∀ x : Fin t ↪ Fin f.natDegree, ∃ B ∈ (tupleOrbP f a t).run O, x ∈ B) ∧
      ∀ x y : Fin t ↪ Fin f.natDegree, ((∃ B ∈ (tupleOrbP f a t).run O, x ∈ B ∧ y ∈ B) ↔
        ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y) := by
  set cands := (candsP f a t).run O
  have hcands : cands = (List.range (t * Fintype.card (Fin t ↪ Fin f.natDegree) ^ 2 + 1)).map
      fun k => (k + 1, (injCheckP f a t (k + 1)).run O) := by
    simp only [cands, candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := exists_tuple_injective ℓ t
  have hsome : (cands.find? (fun p : ℕ × Bool => p.2)).isSome := by
    rw [List.find?_isSome]
    refine ⟨(c₀, true), ?_, rfl⟩
    rw [hcands, List.mem_map]
    exact ⟨c₀ - 1, List.mem_range.2 (by omega), by
      rw [Nat.sub_add_cancel hc₀1, (injCheck_spec hO hg t c₀ hc₀1).2 hc₀]⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hsome
  have hp2 : p.2 = true := List.find?_some hp
  have hpmem : p ∈ cands := List.mem_of_find?_eq_some hp
  rw [hcands, List.mem_map] at hpmem
  obtain ⟨k, -, rfl⟩ := hpmem
  have hinj := (injCheck_spec hO hg t (k + 1) (by omega)).1 hp2
  have hrun : (tupleOrbP f a t).run O = (orbitsWithP f a t (k + 1)).run O := by
    simp only [tupleOrbP, Prog.run_bind]
    change (match cands.find? (fun p : ℕ × Bool => p.2) with
      | none => pure []
      | some p => orbitsWithP f a t p.1).run O = _
    rw [hp]
  rw [hrun]
  exact orbitsWith_spec hO hg (by omega) hinj

/-! ### Cost -/

/-- **Size of the approximate tuple values.** -/
theorem tupVal_size (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c (y : Fin t ↪ Fin f.natDegree), approxSize (tupVal O f a t c y) ≤
      K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + 2) ^ K := by
  obtain ⟨KA, hKA⟩ := hA
  let KB : ℕ → ℕ := fun Y => (Y * (Y + 1) + Y + Y + 2) * (Y ^ 2 + 1) ^ 2 + 1
  let SZ : ℕ → ℕ := fun Y => 4 * Y + 2 + Y * (Y * (Y + 1) + 2)
  let ΔT : ℕ → ℕ := fun Y => (SZ Y + 1) ^ 2 * (Y + 3) + 1
  let PB : ℕ → ℕ := fun Y => KB Y + 2 + ΔT Y * (Y + 4)
  let E' : ℕ → ℕ := fun Y => (Y + PB Y) + matchExp (Y + PB Y) (Y + PB Y + 2) + 2
  let W : ℕ → ℕ := fun Y => KA * (Y + E' Y + 2) ^ KA + 12
  let AV : ℕ → ℕ := fun Y => 2 * ((SZ Y + W Y + 2) * (Y + 2) + 2 * PB Y + 4)
  have hKB : PolyB KB := polyB_add (polyB_mul (polyB_add (polyB_add (polyB_add
    (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id) polyB_id) (polyB_const 2))
    (polyB_pow (polyB_add (polyB_pow polyB_id 2) (polyB_const 1)) 2)) (polyB_const 1)
  have hSZ : PolyB SZ := polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id) (polyB_const 2))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
      (polyB_const 2)))
  have hΔT : PolyB ΔT := polyB_add (polyB_mul (polyB_pow (polyB_add hSZ (polyB_const 1)) 2)
    (polyB_add polyB_id (polyB_const 3))) (polyB_const 1)
  have hPB : PolyB PB := polyB_add (polyB_add hKB (polyB_const 2))
    (polyB_mul hΔT (polyB_add polyB_id (polyB_const 4)))
  have hXP : PolyB fun Y => Y + PB Y := polyB_add polyB_id hPB
  have hE' : PolyB E' := polyB_add (polyB_add hXP (polyB_comp (h := fun Y => matchExp Y (Y + 2))
    (g := fun Y => Y + PB Y) polyB_matchExp hXP)) (polyB_const 2)
  have hW : PolyB W := polyB_add (polyB_mul (polyB_const KA)
    (polyB_pow (polyB_add (polyB_add polyB_id hE') (polyB_const 2)) KA)) (polyB_const 12)
  have hAV : PolyB AV := polyB_mul (polyB_const 2) (polyB_add (polyB_add
    (polyB_mul (polyB_add (polyB_add hSZ hW) (polyB_const 2)) (polyB_add polyB_id (polyB_const 2)))
    (polyB_mul (polyB_const 2) hPB)) (polyB_const 4))
  obtain ⟨K, hK⟩ := hAV
  refine ⟨K, fun f a t c y => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t
  have hps : polySize f ≤ Y := by simp only [Y, inSize]; omega
  have hKc : tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤ KB Y :=
    tK_le_of f t _ c Y (by omega) hps (by omega) (by omega)
  have hΔc : tΔ t c ≤ ΔT Y := tΔ_le_of t c Y (by omega) (by omega)
  have hPc : tP f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤ PB Y := by
    simp only [tP, PB]
    have := Nat.mul_le_mul hΔc (by omega : polySize f + 4 ≤ Y + 4)
    omega
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set P := tP f t N c
  set P' := matchPrec f a P
  have hP' : P' ≤ E' Y := by
    have h1 := matchPrec_le f a P
    have h2 := matchExp_mono (n := inSize f a + P) (n' := Y + PB Y)
      (T := inSize f a + P + 2) (T' := Y + PB Y + 2) (by omega) (by omega)
    simp only [E']; omega
  have hcw : ∀ w ∈ (labApproxP f a P).run O, approxSize w ≤ KA * (Y + E' Y + 2) ^ KA + 6 := by
    intro w hw
    rcases labApprox_mem hO hw with hw | rfl
    · have h1 : approxSize w ≤ approxListSize (ansRoots O f P') := approxSize_le_of_mem hw
      have h2 := hKA (.approxRoots f P')
      change approxListSize (ansRoots O f P') ≤ KA * (polySize f + P' + 2) ^ KA at h2
      have h3 : KA * (polySize f + P' + 2) ^ KA ≤ KA * (Y + E' Y + 2) ^ KA :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      omega
    · rw [approxSize_zero]; omega
  have hy : ∀ i : Fin f.natDegree, approxSize (labPts O f a P i) ≤ W Y := fun i =>
    (approxSize_getD_le hcw i).trans (by simp only [W]; omega)
  have hD0 : 0 < 2 ^ P := by positivity
  have hs := cSmall_evalApprox (tupleSLP c y) P (labPts O f a P) hy
    ((size_tupleSLP_le c y).trans (tSZ_le_of t c Y (by omega) (by omega)))
    ((deg_tupleSLP_le c y).trans (by omega : t + 2 ≤ Y + 2))
  have h1 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.1
  have h2 := ratSize_le_of_small hD0 (le_refl (2 ^ P)) hs.2
  have hm : (SZ Y + W Y + 2) * (Y + 2) = (4 * Y + 2 + Y * (Y * (Y + 1) + 2) + W Y + 2) * (Y + 2) :=
    rfl
  change approxSize ((tupleSLP c y).evalApprox P (labPts O f a P)) ≤ _
  unfold approxSize
  simp only [AV]
  omega
/-- **Cost of one proximity test.** -/
theorem closeP_cost {K₀ : ℕ} (hO : Level0Spec O)
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀) (θ : ℚ) (v : ℚ × ℚ)
    (rs : List (ℚ × ℚ)) {A : ℕ} (hr : ∀ r ∈ rs, approxSize r ≤ A) (hv : approxSize v ≤ A) :
    (closeP θ v rs).cost O ≤ (rs.length * 6) * (K₀ * (16 * A + ratSize θ + 2) ^ K₀) := by
  refine (cost_le_of_allQ_size O hK₀ _ ?_).trans (Nat.mul_le_mul_right _ ?_)
  · rw [closeP]
    refine allQ_foldlM O _ _ _ fun b r hr' => ?_
    simp only [allQ_bind, allQ_qleP, allQ_pure, and_true, run_distSqP hO]
    refine ⟨allQ_mono O (fun q hq => ?_) _ (allQ_distSqP hO _ _), ?_⟩
    · have := hr r hr'; omega
    · simp only [Query.size, PrimOp.size]
      have := ratSize_distSq_le r v
      have := hr r hr'
      omega
  · rw [closeP]
    exact queries_foldlM_le O _ _ _ fun b r _ => by simp [queries_distSqP]

theorem one_le_polySize (p : ℤ[X]) : 1 ≤ polySize p := by
  unfold polySize
  have h0 : 0 ∈ Finset.range (p.natDegree + 1) := by simp
  have := Finset.single_le_sum (f := fun k => bitLen (p.coeff k)) (fun _ _ => Nat.zero_le _) h0
  have : 1 ≤ bitLen (p.coeff 0) := by unfold bitLen; omega
  omega

/-- The size of the resolvent of the tuples. -/
theorem resolvent_size (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c, polySize ((symPolySLPP f a ((tupleList t f.natDegree).map
      (tupleSLP c))).run O) ≤ K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + 2) ^ K := by
  obtain ⟨Ks, hKs⟩ := symPolySLP_cost hO hA
  let SZ : ℕ → ℕ := fun Y => 4 * Y + 2 + Y * (Y * (Y + 1) + 2)
  let MS : ℕ → ℕ := fun Y => Y + Y + Y + Y * (SZ Y + (Y + 2))
  have hSZ : PolyB SZ := polyB_add (polyB_add (polyB_mul (polyB_const 4) polyB_id) (polyB_const 2))
    (polyB_mul polyB_id (polyB_add (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1)))
      (polyB_const 2)))
  have hMS : PolyB MS := polyB_add (polyB_add (polyB_add polyB_id polyB_id) polyB_id)
    (polyB_mul polyB_id (polyB_add hSZ (polyB_add polyB_id (polyB_const 2))))
  obtain ⟨K, hK⟩ := polyB_mul (polyB_const Ks) (polyB_pow (polyB_add hMS (polyB_const 2)) Ks)
  refine ⟨K, fun f a t c => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t
  set E := (tupleList t f.natDegree).map (tupleSLP c)
  have hn : f.natDegree ≤ Y := by
    have := natDegree_le_polySize f; simp only [Y, inSize]; omega
  have hE : E.length ≤ Y := by
    simp only [E, List.length_map, length_tupleList, Y]; omega
  have hmeas : (E.map slpMeasure).sum ≤ Y * (SZ Y + (Y + 2)) := by
    rw [List.map_map]
    have h := List.sum_le_length_nsmul ((tupleList t f.natDegree).map (slpMeasure ∘ tupleSLP c))
      (SZ Y + (Y + 2)) fun d hd => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hd
        exact (slpMeasure_tupleSLP_le c y).trans (Nat.add_le_add
          (tSZ_le_of t c Y (by omega) (by omega)) (by omega))
    rw [List.length_map, length_tupleList, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (by omega))
  exact (hKs f a E).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp only [MS]; omega) _))

/-- **Cost of `orbitsWithP`.** -/
theorem orbitsWith_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c, (orbitsWithP f a t c).cost O ≤
      K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + 2) ^ K := by
  obtain ⟨Ki, hKi⟩ := injCheck_cost hO hA
  obtain ⟨Kr, hKr⟩ := resolventTest_cost hO hA
  obtain ⟨Kz, hKz⟩ := resolvent_size hO hA
  obtain ⟨Kt, hKt⟩ := tupVal_size hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  let KB : ℕ → ℕ := fun Y => (Y * (Y + 1) + Y + Y + 2) * (Y ^ 2 + 1) ^ 2 + 1
  let HB : ℕ → ℕ := fun Y => KA * (Kz * (Y + 2) ^ Kz + 2) ^ KA
  let QB : ℕ → ℕ := fun Y => HB Y + KB Y + 2
  let AB : ℕ → ℕ := fun Y => KA * (QB Y + 2) ^ KA + Kt * (Y + 2) ^ Kt + 6
  let SB : ℕ → ℕ := fun Y => 16 * AB Y + (4 * KB Y + 4)
  let BB : ℕ → ℕ := fun Y => K₀ * (QB Y + 2) ^ K₀ + Y * ((AB Y * 6) * (K₀ * (SB Y + 2) ^ K₀))
  let G : ℕ → ℕ := fun Y => Ki * (Y + 2) ^ Ki + Kr * (Y + 2) ^ Kr + HB Y * BB Y
  have hKB : PolyB KB := polyB_add (polyB_mul (polyB_add (polyB_add (polyB_add
    (polyB_mul polyB_id (polyB_add polyB_id (polyB_const 1))) polyB_id) polyB_id) (polyB_const 2))
    (polyB_pow (polyB_add (polyB_pow polyB_id 2) (polyB_const 1)) 2)) (polyB_const 1)
  have hHB : PolyB HB := polyB_mul (polyB_const KA) (polyB_pow (polyB_add (polyB_mul
    (polyB_const Kz) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kz)) (polyB_const 2)) KA)
  have hQB : PolyB QB := polyB_add (polyB_add hHB hKB) (polyB_const 2)
  have hAB : PolyB AB := polyB_add (polyB_add (polyB_mul (polyB_const KA) (polyB_pow
    (polyB_add hQB (polyB_const 2)) KA)) (polyB_mul (polyB_const Kt) (polyB_pow (polyB_add
      polyB_id (polyB_const 2)) Kt))) (polyB_const 6)
  have hSB : PolyB SB := polyB_add (polyB_mul (polyB_const 16) hAB)
    (polyB_add (polyB_mul (polyB_const 4) hKB) (polyB_const 4))
  have hBB : PolyB BB := polyB_add (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hQB
    (polyB_const 2)) K₀)) (polyB_mul polyB_id (polyB_mul (polyB_mul hAB (polyB_const 6))
      (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add hSB (polyB_const 2)) K₀))))
  have hG : PolyB G := polyB_add (polyB_add (polyB_mul (polyB_const Ki) (polyB_pow (polyB_add
    polyB_id (polyB_const 2)) Ki)) (polyB_mul (polyB_const Kr) (polyB_pow (polyB_add polyB_id
      (polyB_const 2)) Kr))) (polyB_mul hHB hBB)
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a t c => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t
  have hps : polySize f ≤ Y := by simp only [Y, inSize]; omega
  have hKc : tK f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤ KB Y :=
    tK_le_of f t _ c Y (by omega) hps (by omega) (by omega)
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  set Kc := tK f t N c
  set P := tP f t N c
  set Ωl := tupleList t f.natDegree
  set E := Ωl.map (tupleSLP c)
  set R := (symPolySLPP f a E).run O
  set F := ansFactorQ O R
  have hR : polySize R ≤ Kz * (Y + 2) ^ Kz := hKz f a t c
  have hF : (F.map polySize).sum + 1 ≤ HB Y := by
    have h := hKA (.factorQ R)
    change (F.map polySize).sum + 1 ≤ KA * (polySize R + 2) ^ KA at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hFlen : F.length ≤ HB Y := by
    have := List.length_le_sum_of_one_le (F.map polySize) fun i hi => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi; exact one_le_polySize h
    rw [List.length_map] at this
    omega
  set vals := Ωl.map (tupVal O f a t c)
  have hvals : ∀ v ∈ vals, approxSize v ≤ AB Y := by
    intro v hv
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv
    have : approxSize (tupVal O f a t c x) ≤ Kt * (Y + 2) ^ Kt := hKt f a t c x
    simp only [AB]; omega
  have hblock : ∀ h ∈ F, (blockP ((1 / 4) ^ Kc) (Kc + 2) Ωl vals h).cost O ≤ BB Y := by
    intro h hh
    have hh' : polySize h ≤ HB Y := by
      have := List.le_sum_of_mem (List.mem_map_of_mem (f := polySize) hh); omega
    have hq : (Query.approxRoots h (Kc + 2)).size ≤ QB Y := by
      simp only [Query.size, QB]; omega
    set rs := ansRoots O h (Kc + 2)
    have hrs : approxListSize rs ≤ KA * (QB Y + 2) ^ KA :=
      (hKA (.approxRoots h (Kc + 2))).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hrA : ∀ r ∈ rs, approxSize r ≤ AB Y := fun r hr => by
      have := approxSize_le_of_mem hr; simp only [AB]; omega
    have hrlen : rs.length ≤ AB Y := by
      have := length_le_approxListSize rs; simp only [AB]; omega
    have hθ : ratSize ((1 / 4 : ℚ) ^ Kc) ≤ 4 * KB Y + 4 := (ratSize_quarter_pow Kc).trans (by omega)
    have hc1 : (approxP h (Kc + 2)).cost O ≤ K₀ * (QB Y + 2) ^ K₀ := by
      change O.cost (.approxRoots h (Kc + 2)) + 0 ≤ _
      rw [add_zero]
      exact (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hc2 : ((Ωl.zip vals).mapM fun (p : (Fin t ↪ Fin f.natDegree) × (ℚ × ℚ)) => do
        let b ← closeP ((1 / 4) ^ Kc) p.2 rs
        pure (p.1, b)).cost O ≤ Y * ((AB Y * 6) * (K₀ * (SB Y + 2) ^ K₀)) := by
      refine (Prog.cost_mapM_le O _ _ (c := (AB Y * 6) * (K₀ * (SB Y + 2) ^ K₀))
        fun p hp => ?_).trans ?_
      · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
        have hp2 : p.2 ∈ vals := (List.of_mem_zip hp).2
        refine (closeP_cost hO hK₀ _ p.2 rs hrA (hvals _ hp2)).trans ?_
        exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hrlen) (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (by simp only [SB]; omega) _))
      · refine Nat.mul_le_mul_right _ ?_
        rw [List.length_zip]
        exact (min_le_left _ _).trans (by simp only [Ωl, length_tupleList, Y]; omega)
    simp only [blockP, Prog.cost_bind, Prog.cost_pure', add_zero]
    change (approxP h (Kc + 2)).cost O + ((Ωl.zip vals).mapM
        fun (p : (Fin t ↪ Fin f.natDegree) × (ℚ × ℚ)) => do
        let b ← closeP ((1 / 4) ^ Kc) p.2 rs
        pure (p.1, b)).cost O ≤ _
    simp only [BB]
    omega
  have hc3 : (F.mapM (blockP ((1 / 4) ^ Kc) (Kc + 2) Ωl vals)).cost O ≤ HB Y * BB Y :=
    (Prog.cost_mapM_le O _ _ (c := BB Y) hblock).trans (Nat.mul_le_mul_right _ hFlen)
  have hci : (powQP (1 / 4) Kc).cost O + (valsS f a P E).cost O ≤ Ki * (Y + 2) ^ Ki := by
    refine le_trans ?_ (hKi f a t c)
    simp only [injCheckP, Prog.cost_bind, run_powQP hO, length_tupleList]
    change _ ≤ (powQP (1 / 4) Kc).cost O + ((valsS f a P E).cost O + _)
    omega
  have hcr : (symPolySLPP f a E).cost O + (factorQP R).cost O ≤ Kr * (Y + 2) ^ Kr := by
    refine le_trans ?_ (hKr f a t c)
    simp only [resolventTestP, Prog.cost_bind, Prog.cost_pure', add_zero]
    exact le_rfl
  have hvalsEq : (valsS f a P E).run O = vals := by
    rw [run_valsS]; simp only [E, List.map_map]; rfl
  simp only [orbitsWithP, Prog.cost_bind, run_powQP hO, length_tupleList]
  change (powQP (1 / 4) Kc).cost O + ((valsS f a P E).cost O + ((symPolySLPP f a E).cost O +
    ((factorQP R).cost O + (F.mapM (blockP ((1 / 4) ^ Kc) (Kc + 2) Ωl
      ((valsS f a P E).run O))).cost O))) ≤ G Y
  rw [hvalsEq]
  simp only [G]
  omega

/-- **Cost of `tupleOrbP`**, for each fixed `t`. -/
theorem tupleOrb_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (tupleOrbP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := injCheck_cost hO hA
  obtain ⟨K₂, hK₂⟩ := orbitsWith_cost hO hA
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let Cm : ℕ → ℕ := fun X => t * X ^ 2 + 1
  let G : ℕ → ℕ := fun X => (X * (t + 1)) * (K₀ * 3 ^ K₀) +
    Cm X * (K₁ * (X + X + Cm X + t + 2) ^ K₁) + Cm X * (K₀ * 3 ^ K₀) +
    K₂ * (X + X + Cm X + t + 2) ^ K₂
  have hCm : PolyB Cm := polyB_add (polyB_mul (polyB_const t) (polyB_pow polyB_id 2))
    (polyB_const 1)
  have hA2 : PolyB fun X => X + X + Cm X + t + 2 :=
    polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hCm) (polyB_const t))
      (polyB_const 2)
  have hG : PolyB G := polyB_add (polyB_add (polyB_add (polyB_mul (polyB_mul polyB_id
    (polyB_const (t + 1))) (polyB_const (K₀ * 3 ^ K₀))) (polyB_mul hCm (polyB_mul
      (polyB_const K₁) (polyB_pow hA2 K₁)))) (polyB_mul hCm (polyB_const (K₀ * 3 ^ K₀))))
    (polyB_mul (polyB_const K₂) (polyB_pow hA2 K₂))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ t + inSize f a))⟩
  set X := f.natDegree ^ t + inSize f a
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  have hN : N ≤ X := (card_tuples_le t f.natDegree).trans (by omega)
  have hCmX : t * N ^ 2 + 1 ≤ Cm X := by
    simp only [Cm]; have := Nat.pow_le_pow_left hN 2; have := Nat.mul_le_mul_left t this; omega
  have hinX : inSize f a ≤ X := by omega
  have hs1 := cost_stepsP hK₀ (N * (t + 1))
  have hs2 := cost_stepsP hK₀ (t * N ^ 2 + 1)
  have hcands : (candsP f a t).cost O ≤ Cm X * (K₁ * (X + X + Cm X + t + 2) ^ K₁) := by
    rw [candsP]
    refine (Prog.cost_mapM_le O _ _ (c := K₁ * (X + X + Cm X + t + 2) ^ K₁) fun k hk => ?_).trans ?_
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      refine (hK₁ f a t (k + 1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have : k < t * N ^ 2 + 1 := by
        have h := List.mem_range.1 hk
        rwa [length_tupleList] at h
      omega
    · rw [List.length_range, length_tupleList]; exact Nat.mul_le_mul_right _ hCmX
  set cands := (candsP f a t).run O
  have key : ∀ o : Option (ℕ × Bool), (o = none ∨ ∃ p, o = some p ∧ p.1 ≤ t * N ^ 2 + 1) →
      (match o with
        | none => pure []
        | some p => orbitsWithP f a t p.1 : GProg (List (List (Fin t ↪ Fin f.natDegree)))).cost O ≤
        K₂ * (X + X + Cm X + t + 2) ^ K₂ := by
    rintro o (rfl | ⟨p, rfl, hp⟩)
    · simp
    · refine (hK₂ f a t p.1).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      omega
  have hfind : cands.find? (fun p : ℕ × Bool => p.2) = none ∨
      ∃ p, cands.find? (fun p : ℕ × Bool => p.2) = some p ∧ p.1 ≤ t * N ^ 2 + 1 := by
    rcases h : cands.find? (fun p : ℕ × Bool => p.2) with _ | p
    · left; rfl
    · right
      refine ⟨p, rfl, ?_⟩
      have hpmem := List.mem_of_find?_eq_some h
      have hcands' : cands = (List.range (t * N ^ 2 + 1)).map
          fun k => (k + 1, (injCheckP f a t (k + 1)).run O) := by
        simp only [cands, candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
        rfl
      rw [hcands', List.mem_map] at hpmem
      obtain ⟨k, hk, rfl⟩ := hpmem
      have : k < t * N ^ 2 + 1 := List.mem_range.1 hk
      simp only
      omega
  have hmatch := key _ hfind
  simp only [tupleOrbP, Prog.cost_bind, length_tupleList]
  change (stepsP (N * (t + 1))).cost O + ((candsP f a t).cost O +
    ((stepsP (t * N ^ 2 + 1)).cost O + (match cands.find? (fun p : ℕ × Bool => p.2) with
      | none => pure []
      | some p => orbitsWithP f a t p.1 : GProg (List (List (Fin t ↪ Fin f.natDegree)))).cost O)) ≤
    G X
  have e1 : N * (t + 1) * (K₀ * 3 ^ K₀) ≤ X * (t + 1) * (K₀ * 3 ^ K₀) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hN)
  have e2 : (t * N ^ 2 + 1) * (K₀ * 3 ^ K₀) ≤ Cm X * (K₀ * 3 ^ K₀) := Nat.mul_le_mul_right _ hCmX
  simp only [G]
  omega

/-- **Contract `IsResolventTupleOrbitsAlg`** for `tupleOrbP`. -/
theorem tupleOrbP_isResolventTupleOrbitsAlg : IsResolventTupleOrbitsAlg tupleOrbP := by
  intro O hO
  exact ⟨fun f a ℓ t hg => tupleOrb_spec hO hg t, fun hA t => tupleOrb_cost hO hA t⟩

end

end GaloisGroups.E2E.Core
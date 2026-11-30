import Mathlib
import GaloisGroups.E2E.Core.TupleOrb

/-!
# Orbits on `t`-sets and orbits of pointwise stabilizers (Lemmas 2.3 and 2.5)

Both are read off the orbits on injective tuples (`tupleOrbP`):

* `setOrbP f a t`: the images `{x_0, …, x_{t-1}}` of the tuples of each tuple block; two `t`-sets
  lie in one block iff they lie in one `G`-orbit (`setOrb_spec`, contract `IsResolventOrbitsAlg`);
* `stabOrbP f a t`: for `t < n`, the last coordinates `x_t` of the `(t+1)`-tuples of each block that
  begin with `0, 1, …, t-1`; two labels `i, j ≥ t` lie in one block iff an element of `G` fixing
  `0, …, t-1` maps `i` to `j` (`stabOrb_spec`, contract `IsStabOrbitsAlg`).
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

variable {O : GOracle}

/-! ### The total size of the tuple blocks -/

theorem length_run_blockP_le (hO : Level0Spec O) {t n : ℕ} (θ : ℚ) (P : ℕ)
    (Ωl : List (Fin t ↪ Fin n)) (vals : List (ℚ × ℚ)) (h : ℤ[X]) :
    ((blockP θ P Ωl vals h).run O).length ≤ Ωl.length := by
  simp only [blockP, Prog.run_bind, Prog.run_mapM, Prog.run_pure', List.length_map]
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_map, List.length_zip]
  exact min_le_left _ _

theorem orbitsWith_size (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a t c, (((orbitsWithP f a t c).run O).map List.length).sum ≤
      K * (Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t + 2) ^ K := by
  obtain ⟨Kz, hKz⟩ := resolvent_size hO hA
  obtain ⟨KA, hKA⟩ := hA
  let G : ℕ → ℕ := fun Y => KA * (Kz * (Y + 2) ^ Kz + 2) ^ KA * Y
  have hG : PolyB G := polyB_mul (polyB_mul (polyB_const KA) (polyB_pow (polyB_add (polyB_mul
    (polyB_const Kz) (polyB_pow (polyB_add polyB_id (polyB_const 2)) Kz)) (polyB_const 2)) KA))
    polyB_id
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a t c => le_trans ?_ (hK _)⟩
  set Y := Fintype.card (Fin t ↪ Fin f.natDegree) + inSize f a + c + t
  set R := (symPolySLPP f a ((tupleList t f.natDegree).map (tupleSLP c))).run O
  set F := ansFactorQ O R
  have hR : polySize R ≤ Kz * (Y + 2) ^ Kz := hKz f a t c
  have hF : (F.map polySize).sum + 1 ≤ KA * (Kz * (Y + 2) ^ Kz + 2) ^ KA := by
    have h := hKA (.factorQ R)
    change (F.map polySize).sum + 1 ≤ KA * (polySize R + 2) ^ KA at h
    exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hFlen : F.length ≤ KA * (Kz * (Y + 2) ^ Kz + 2) ^ KA := by
    have := List.length_le_sum_of_one_le (F.map polySize) fun i hi => by
      obtain ⟨h, -, rfl⟩ := List.mem_map.1 hi; exact one_le_polySize h
    rw [List.length_map] at this
    omega
  simp only [orbitsWithP, Prog.run_bind, Prog.run_mapM, run_factorQP, List.map_map]
  refine (List.sum_le_length_nsmul _ Y fun d hd => ?_).trans ?_
  · obtain ⟨h, -, rfl⟩ := List.mem_map.1 hd
    exact (length_run_blockP_le hO _ _ _ _ h).trans (by simp only [length_tupleList, Y]; omega)
  · rw [List.length_map, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hFlen

/-- **Total size of the tuple blocks.** -/
theorem tupleOrb_size (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (((tupleOrbP f a t).run O).map List.length).sum ≤
      K * (f.natDegree ^ t + inSize f a + 2) ^ K := by
  obtain ⟨K₂, hK₂⟩ := orbitsWith_size hO hA
  let Cm : ℕ → ℕ := fun X => t * X ^ 2 + 1
  have hCm : PolyB Cm := polyB_add (polyB_mul (polyB_const t) (polyB_pow polyB_id 2))
    (polyB_const 1)
  have hA2 : PolyB fun X => X + X + Cm X + t + 2 :=
    polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id) hCm) (polyB_const t))
      (polyB_const 2)
  obtain ⟨K, hK⟩ := polyB_mul (polyB_const K₂) (polyB_pow hA2 K₂)
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ t + inSize f a))⟩
  set X := f.natDegree ^ t + inSize f a
  set N := Fintype.card (Fin t ↪ Fin f.natDegree)
  have hN : N ≤ X := (card_tuples_le t f.natDegree).trans (by omega)
  have hCmX : t * N ^ 2 + 1 ≤ Cm X := by
    simp only [Cm]; have := Nat.pow_le_pow_left hN 2; have := Nat.mul_le_mul_left t this; omega
  set cands := (candsP f a t).run O
  have hrun : (tupleOrbP f a t).run O = (match cands.find? (fun p : ℕ × Bool => p.2) with
      | none => pure []
      | some p => orbitsWithP f a t p.1 : GProg (List (List (Fin t ↪ Fin f.natDegree)))).run O := by
    simp only [tupleOrbP, Prog.run_bind]
    rfl
  rw [hrun]
  rcases h : cands.find? (fun p : ℕ × Bool => p.2) with _ | p
  · simp
  · have hpmem := List.mem_of_find?_eq_some h
    have hcands' : cands = (List.range (t * N ^ 2 + 1)).map
        fun k => (k + 1, (injCheckP f a t (k + 1)).run O) := by
      simp only [cands, candsP, Prog.run_mapM, Prog.run_bind, Prog.run_pure', length_tupleList]
      rfl
    rw [hcands', List.mem_map] at hpmem
    obtain ⟨k, hk, rfl⟩ := hpmem
    have : k < t * N ^ 2 + 1 := List.mem_range.1 hk
    refine (hK₂ f a t (k + 1)).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hin : inSize f a ≤ X := by omega
    omega

/-! ### Orbits on `t`-sets -/

/-- **The orbits of `G` on `t`-sets.**

Uncharged local steps:
* forming the image `{x_0, …, x_{t-1}}` of each tuple of each block (`t` insertions per tuple),
  charged by `stepsP ((t + 1) Σ_B |B|)`. -/
def setOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) :
    GProg (List (List (Finset (Fin f.natDegree)))) := do
  let B ← tupleOrbP f a t
  stepsP ((B.map List.length).sum * (t + 1))
  pure (B.map fun Bl => Bl.map fun x => Finset.univ.map x)

theorem run_setOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) :
    (setOrbP f a t).run O = ((tupleOrbP f a t).run O).map fun Bl => Bl.map fun x => Finset.univ.map x := by
  simp only [setOrbP, Prog.run_bind, Prog.run_pure']

/-- **Correctness of `setOrbP`.** -/
theorem setOrb_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (t : ℕ) :
    let out := (setOrbP f a t).run O
    (∀ B ∈ out, ∀ S ∈ B, S.card = t) ∧
      (∀ S : Finset (Fin f.natDegree), S.card = t → ∃ B ∈ out, S ∈ B) ∧
      ∀ S T : Finset (Fin f.natDegree), S.card = t → T.card = t →
        ((∃ B ∈ out, S ∈ B ∧ T ∈ B) ↔ ∃ π ∈ GalLab f ℓ, S.map π.toEmbedding = T) := by
  intro out
  obtain ⟨hcov, hiff⟩ := tupleOrb_spec hO hg t
  have hout : out = ((tupleOrbP f a t).run O).map fun Bl => Bl.map fun x => Finset.univ.map x :=
    run_setOrbP f a t
  have hmem : ∀ B ∈ out, ∀ S ∈ B, ∃ B₀ ∈ (tupleOrbP f a t).run O, B = B₀.map
      (fun x => Finset.univ.map x) ∧ ∃ x ∈ B₀, S = Finset.univ.map x := by
    intro B hB S hS
    rw [hout, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hS
    exact ⟨B₀, hB₀, rfl, x, hx, rfl⟩
  refine ⟨fun B hB S hS => ?_, fun S hS => ?_, fun S T hS hT => ?_⟩
  · obtain ⟨-, -, -, x, -, rfl⟩ := hmem B hB S hS
    simp
  · set x := (S.orderEmbOfFin hS).toEmbedding
    obtain ⟨B₀, hB₀, hx⟩ := hcov x
    refine ⟨B₀.map fun x => Finset.univ.map x, by rw [hout]; exact List.mem_map_of_mem hB₀, ?_⟩
    exact List.mem_map.2 ⟨x, hx, Finset.map_orderEmbOfFin_univ S hS⟩
  · constructor
    · rintro ⟨B, hB, hSB, hTB⟩
      obtain ⟨B₀, hB₀, rfl, x, hx, rfl⟩ := hmem B hB S hSB
      obtain ⟨y, hy, hyT⟩ := List.mem_map.1 hTB
      obtain ⟨π, hπ, hxy⟩ := (hiff x y).1 ⟨B₀, hB₀, hx, hy⟩
      refine ⟨π, hπ, ?_⟩
      rw [← hyT, ← hxy, Finset.map_map]
    · rintro ⟨π, hπ, rfl⟩
      set x := (S.orderEmbOfFin hS).toEmbedding
      obtain ⟨B₀, hB₀, hx⟩ := hcov x
      obtain ⟨B₁, hB₁, hx₁, hy₁⟩ := (hiff x (x.trans π.toEmbedding)).2 ⟨π, hπ, rfl⟩
      refine ⟨B₁.map fun x => Finset.univ.map x, by rw [hout]; exact List.mem_map_of_mem hB₁,
        List.mem_map.2 ⟨x, hx₁, Finset.map_orderEmbOfFin_univ S hS⟩,
        List.mem_map.2 ⟨x.trans π.toEmbedding, hy₁, ?_⟩⟩
      rw [← Finset.map_map, Finset.map_orderEmbOfFin_univ S hS]

theorem setOrb_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (setOrbP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := tupleOrb_cost hO hA t
  obtain ⟨K₂, hK₂⟩ := tupleOrb_size hO hA t
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K, hK⟩ := polyB_add (polyB_mul (polyB_const K₁) (polyB_pow (polyB_add polyB_id
    (polyB_const 2)) K₁)) (polyB_mul (polyB_mul (polyB_mul (polyB_const K₂) (polyB_pow (polyB_add
      polyB_id (polyB_const 2)) K₂)) (polyB_const (t + 1))) (polyB_const (K₀ * 3 ^ K₀)))
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ t + inSize f a))⟩
  simp only [setOrbP, Prog.cost_bind, Prog.cost_pure', add_zero]
  have h1 := hK₁ f a
  have h2 := (cost_stepsP hK₀ ((((tupleOrbP f a t).run O).map List.length).sum * (t + 1))).trans
    (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (Nat.mul_le_mul_right (t + 1) (hK₂ f a)))
  omega

/-- **Contract `IsResolventOrbitsAlg`** for `setOrbP`. -/
theorem setOrbP_isResolventOrbitsAlg : IsResolventOrbitsAlg setOrbP := by
  intro O hO
  exact ⟨fun f a ℓ t hg => setOrb_spec hO hg t, fun hA t => setOrb_cost hO hA t⟩

/-! ### Orbits of the pointwise stabilizer of `0, …, t-1` -/

/-- The last coordinate of a `(t+1)`-tuple that begins with `0, …, t-1`. -/
def stabPoint {t n : ℕ} (x : Fin (t + 1) ↪ Fin n) : Option ℕ :=
  if ∀ k : Fin (t + 1), (k : ℕ) < t → (x k : ℕ) = k then some (x (Fin.last t) : ℕ) else none

/-- **The orbits of the pointwise stabilizer of `0, …, t-1`** on the labels `≥ t`.

Uncharged local steps:
* `stabPoint` on each tuple of each block (`t + 1` comparisons), charged by
  `stepsP ((t + 1) Σ_B |B|)`;
* the test `t < n`: constant. -/
def stabOrbP (f : ℤ[X]) (a : List (ℚ × ℚ)) (t : ℕ) : GProg (List (List ℕ)) :=
  if t < f.natDegree then do
    let B ← tupleOrbP f a (t + 1)
    stepsP ((B.map List.length).sum * (t + 1))
    pure (B.map fun Bl => Bl.filterMap stabPoint)
  else pure []

/-- The tuple `(0, 1, …, t-1, i)`. -/
def stabTuple {t n : ℕ} (i : Fin n) (hi : t ≤ (i : ℕ)) : Fin (t + 1) ↪ Fin n :=
  ⟨fun k => if h : (k : ℕ) < t then ⟨k, by omega⟩ else i, fun k l hkl => by
    by_cases hk : (k : ℕ) < t <;> by_cases hl : (l : ℕ) < t <;> simp only [hk, hl, dite_true,
      dite_false] at hkl
    · exact Fin.ext (by simpa using congrArg Fin.val hkl)
    · have := congrArg Fin.val hkl; simp at this; omega
    · have := congrArg Fin.val hkl; simp at this; omega
    · exact Fin.ext (by omega)⟩

theorem stabTuple_apply {t n : ℕ} (i : Fin n) (hi : t ≤ (i : ℕ)) (k : Fin (t + 1)) :
    stabTuple i hi k = if h : (k : ℕ) < t then ⟨k, by omega⟩ else i := rfl

theorem stabTuple_apply_lt {t n : ℕ} (i : Fin n) (hi : t ≤ (i : ℕ)) (k : Fin (t + 1))
    (hk : (k : ℕ) < t) : (stabTuple i hi k : ℕ) = k := by
  rw [stabTuple_apply, dif_pos hk]

theorem stabTuple_last {t n : ℕ} (i : Fin n) (hi : t ≤ (i : ℕ)) :
    stabTuple i hi (Fin.last t) = i := by
  rw [stabTuple_apply, dif_neg (by simp)]

theorem stabPoint_stabTuple {t n : ℕ} (i : Fin n) (hi : t ≤ (i : ℕ)) :
    stabPoint (stabTuple i hi) = some (i : ℕ) := by
  unfold stabPoint
  rw [if_pos fun k hk => stabTuple_apply_lt i hi k hk, stabTuple_last]

theorem eq_stabTuple_of_stabPoint {t n : ℕ} {x : Fin (t + 1) ↪ Fin n} {m : ℕ}
    (h : stabPoint x = some m) :
    ∃ i : Fin n, ∃ hi : t ≤ (i : ℕ), (i : ℕ) = m ∧ x = stabTuple i hi := by
  unfold stabPoint at h
  split_ifs at h with hx
  obtain rfl := Option.some.inj h
  have hi : t ≤ (x (Fin.last t) : ℕ) := by
    by_contra hlt
    push_neg at hlt
    have h1 := hx ⟨x (Fin.last t), by omega⟩ hlt
    have : (⟨x (Fin.last t), by omega⟩ : Fin (t + 1)) = Fin.last t :=
      x.injective (Fin.ext h1)
    have h2 := congrArg Fin.val this
    simp at h2
    omega
  refine ⟨x (Fin.last t), hi, rfl, ?_⟩
  ext k
  by_cases hk : (k : ℕ) < t
  · rw [stabTuple_apply_lt _ hi k hk, hx k hk]
  · have : k = Fin.last t := Fin.ext (by have := k.2; simp; omega)
    subst this
    rw [stabTuple_last]

/-- **Correctness of `stabOrbP`.** -/
theorem stabOrb_spec (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {t : ℕ} (ht : t ≤ f.natDegree) :
    let out := (stabOrbP f a t).run O
    (∀ B ∈ out, ∀ x ∈ B, t ≤ x ∧ x < f.natDegree) ∧
      (∀ i : Fin f.natDegree, t ≤ (i : ℕ) → ∃ B ∈ out, (i : ℕ) ∈ B) ∧
      ∀ i j : Fin f.natDegree, t ≤ (i : ℕ) → t ≤ (j : ℕ) →
        ((∃ B ∈ out, (i : ℕ) ∈ B ∧ (j : ℕ) ∈ B) ↔
          ∃ π ∈ GalLab f ℓ, (∀ k : Fin f.natDegree, (k : ℕ) < t → π k = k) ∧ π i = j) := by
  intro out
  by_cases htn : t < f.natDegree
  swap
  · have hout : out = [] := by simp [out, stabOrbP, htn]
    refine ⟨by simp [hout], fun i hi => absurd i.2 (by omega), fun i j hi => absurd i.2 (by omega)⟩
  obtain ⟨hcov, hiff⟩ := tupleOrb_spec hO hg (t + 1)
  have hout : out = ((tupleOrbP f a (t + 1)).run O).map fun Bl => Bl.filterMap stabPoint := by
    simp only [out, stabOrbP, if_pos htn, Prog.run_bind, Prog.run_pure']
  have hmemB : ∀ B ∈ out, ∀ m ∈ B, ∃ B₀ ∈ (tupleOrbP f a (t + 1)).run O,
      B = B₀.filterMap stabPoint ∧ ∃ i : Fin f.natDegree, ∃ hi : t ≤ (i : ℕ), (i : ℕ) = m ∧
        stabTuple i hi ∈ B₀ := by
    intro B hB m hm
    rw [hout, List.mem_map] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    obtain ⟨x, hx, hxm⟩ := List.mem_filterMap.1 hm
    obtain ⟨i, hi, him, rfl⟩ := eq_stabTuple_of_stabPoint hxm
    exact ⟨B₀, hB₀, rfl, i, hi, him, hx⟩
  have hin : ∀ B₀ ∈ (tupleOrbP f a (t + 1)).run O, ∀ i : Fin f.natDegree, ∀ hi : t ≤ (i : ℕ),
      stabTuple i hi ∈ B₀ → (i : ℕ) ∈ B₀.filterMap stabPoint := fun B₀ _ i hi h =>
    List.mem_filterMap.2 ⟨_, h, stabPoint_stabTuple i hi⟩
  refine ⟨fun B hB m hm => ?_, fun i hi => ?_, fun i j hi hj => ?_⟩
  · obtain ⟨-, -, -, i, hi, rfl, -⟩ := hmemB B hB m hm
    exact ⟨hi, i.2⟩
  · obtain ⟨B₀, hB₀, hx⟩ := hcov (stabTuple i hi)
    exact ⟨_, by rw [hout]; exact List.mem_map_of_mem hB₀, hin B₀ hB₀ i hi hx⟩
  · constructor
    · rintro ⟨B, hB, hiB, hjB⟩
      obtain ⟨B₀, hB₀, rfl, i', hi', hii', hxi⟩ := hmemB B hB _ hiB
      obtain ⟨y, hy, hyj⟩ := List.mem_filterMap.1 hjB
      obtain ⟨j', hj', hjj', rfl⟩ := eq_stabTuple_of_stabPoint hyj
      have hi'' : i' = i := Fin.ext hii'
      have hj'' : j' = j := Fin.ext hjj'
      subst hi'' hj''
      obtain ⟨π, hπ, hxy⟩ := (hiff _ _).1 ⟨B₀, hB₀, hxi, hy⟩
      refine ⟨π, hπ, fun k hk => ?_, ?_⟩
      · have := DFunLike.congr_fun hxy ⟨k, by omega⟩
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at this
        have e1 := stabTuple_apply_lt i' hi' ⟨k, by omega⟩ hk
        have e2 := stabTuple_apply_lt j' hj' ⟨k, by omega⟩ hk
        have h1 : stabTuple i' hi' ⟨k, by omega⟩ = k := Fin.ext e1
        have h2 : stabTuple j' hj' ⟨k, by omega⟩ = k := Fin.ext e2
        rw [h1, h2] at this
        exact this
      · have := DFunLike.congr_fun hxy (Fin.last t)
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, stabTuple_last] at this
        exact this
    · rintro ⟨π, hπ, hfix, hπij⟩
      have hxy : (stabTuple i hi).trans π.toEmbedding = stabTuple j hj := by
        ext k
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        by_cases hk : (k : ℕ) < t
        · have h1 : stabTuple i hi k = ⟨k, by omega⟩ := Fin.ext (stabTuple_apply_lt i hi k hk)
          rw [h1, hfix _ hk, stabTuple_apply_lt j hj k hk]
        · have : k = Fin.last t := Fin.ext (by have := k.2; simp; omega)
          subst this
          rw [stabTuple_last, stabTuple_last, hπij]
      obtain ⟨B₀, hB₀, hx, hy⟩ := (hiff _ _).2 ⟨π, hπ, hxy⟩
      exact ⟨_, by rw [hout]; exact List.mem_map_of_mem hB₀, hin B₀ hB₀ i hi hx,
        hin B₀ hB₀ j hj hy⟩

theorem stabOrb_cost (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a, (stabOrbP f a t).cost O ≤ K * (f.natDegree ^ t + inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := tupleOrb_cost hO hA (t + 1)
  obtain ⟨K₂, hK₂⟩ := tupleOrb_size hO hA (t + 1)
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => K₁ * (X * X + X + 2) ^ K₁ +
    K₂ * (X * X + X + 2) ^ K₂ * (t + 1) * (K₀ * 3 ^ K₀)
  have hXX : PolyB fun X => X * X + X + 2 :=
    polyB_add (polyB_add (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 2)
  have hG : PolyB G := polyB_add (polyB_mul (polyB_const K₁) (polyB_pow hXX K₁))
    (polyB_mul (polyB_mul (polyB_mul (polyB_const K₂) (polyB_pow hXX K₂)) (polyB_const (t + 1)))
      (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun f a => le_trans ?_ (hK (f.natDegree ^ t + inSize f a))⟩
  set X := f.natDegree ^ t + inSize f a
  have hn : f.natDegree ≤ X := by
    have := natDegree_le_polySize f; simp only [X, inSize]; omega
  have hpow : f.natDegree ^ (t + 1) + inSize f a + 2 ≤ X * X + X + 2 := by
    rw [pow_succ]
    have := Nat.mul_le_mul (by omega : f.natDegree ^ t ≤ X) hn
    omega
  unfold stabOrbP
  split_ifs with htn
  · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
    have h1 := (hK₁ f a).trans (Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left hpow K₁))
    have h2 := (cost_stepsP hK₀ ((((tupleOrbP f a (t + 1)).run O).map List.length).sum * (t + 1))).trans
      (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (Nat.mul_le_mul_right (t + 1)
        ((hK₂ f a).trans (Nat.mul_le_mul_left K₂ (Nat.pow_le_pow_left hpow K₂)))))
    simp only [G]
    omega
  · simp

/-- **Contract `IsStabOrbitsAlg`** for `stabOrbP`. -/
theorem stabOrbP_isStabOrbitsAlg : IsStabOrbitsAlg stabOrbP := by
  intro O hO
  exact ⟨fun f a ℓ t hg ht => stabOrb_spec hO hg ht, fun hA t => stabOrb_cost hO hA t⟩

end GaloisGroups.E2E.Core
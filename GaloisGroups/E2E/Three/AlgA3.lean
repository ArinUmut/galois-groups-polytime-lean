import Mathlib
import GaloisGroups.E2E.Three.Steps

/-!
# Algorithm 4.3 (Theorem A3) as a program, and its correctness

The program `algA3` is built from four subroutine programs, the WP-1 contracts and Landau's
algorithm on labels: `stab` (`StabOrbitsSpec`, Lemma 2.3), `tup` (`ResolventTupleOrbitsSpec`,
Lemma 2.5 on ordered tuples), `giant` (`GiantTestSpec`, Theorem 2.4) and `landau`
(`LandauLabSpec`, Theorem 2.1). Labels are counted from `0`, so the paper's labels `1, 2, 3` are
`0, 1, 2` here.

1. `n < 3`: `G` is `3`-transitive vacuously, Landau with `b = n!`. Otherwise the stabilizer orbits
   for `t = 1, 2` decide `3`-transitivity (`threeTrans_iff_stab`); if `G` is not `3`-transitive,
   output `none`.
2. `n ≤ 24`: Landau with `b = n!`. Otherwise the giant test; for a giant, output `A_n` or `S_n`.
3. The stabilizer orbits for `t = 3`: the labels `≥ 3` fixed by `G_{(0,1,2)}` are the linear factors
   of `f` over `K_3` other than `X - α_i`. If there is exactly one, `w₀`, the completion of every
   triple is read off the orbits of `G` on ordered `4`-tuples (`complTable`).
4. The checks (`Checks`) over all `n³` triples; if they pass, output `AGL(V)` (`aglGens`).
5. Otherwise Landau with `b = n⁴`.

Local loops are charged one primitive step per iteration (`stepAll`; step 3 has `(n-3)²`
iterations, step 4 has `n³`). The pure work inside an iteration reads the output lists of the WP-1
programs; their length is not bounded by the WP-1 contracts (see the report).

* `algA3_correct`: the specification of `A3BranchSpec` for a fixed oracle.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv MulAction

/-- All ordered triples of labels. -/
def allTriples (n : ℕ) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun x => (List.finRange n).flatMap fun y =>
    (List.finRange n).map fun z => (x, y, z)

theorem mem_allTriples {n : ℕ} (t : Fin n × Fin n × Fin n) : t ∈ allTriples n := by
  simp [allTriples]

theorem length_allTriples (n : ℕ) : (allTriples n).length = n * (n * n) := by
  simp [allTriples, List.length_flatMap]

/-- `k mod n` as a label. -/
def toFinMod (n : ℕ) (h : 0 < n) (k : ℕ) : Fin n := ⟨k % n, Nat.mod_lt _ h⟩

section Program

variable (stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ)))
  (tup : (f : ℤ[X]) → List (ℚ × ℚ) → (t : ℕ) → GProg (List (List (Fin t ↪ Fin f.natDegree))))
  (giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool))
  (landau : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (Option (List (Perm (Fin f.natDegree)))))

/-- Steps 3 (transport to all triples), 4 and 5, for a given completion `w₀` of `(z₀, z₁, z₂)`.

Uncharged local steps:
* `CheckAt` in each of the `n³` charged iterations of the check loop: a bounded number of evaluations
  of `w = complTable o4 z₀ z₁ z₂ w₀`, each a search over the `n` labels with a scan of the orbit
  list `o4`, `O(n · Σ_B |B|)` comparisons of labels per evaluation;
* `aglGens` when the checks pass: see its docstring (`O(n³ d)` evaluations of `w`);
* the `if` on the Boolean `ok`: constant. -/
def step4 (f : ℤ[X]) (a : List (ℚ × ℚ)) (z₀ z₁ z₂ w₀ : Fin f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let o4 ← tup f a 4
  let ok ← stepAll (allTriples f.natDegree) fun t =>
    decide (CheckAt z₀ (complTable o4 z₀ z₁ z₂ w₀) t.1 t.2.1 t.2.2)
  if ok then pure (some (aglGens z₀ (complTable o4 z₀ z₁ z₂ w₀)))
  else landau f a (f.natDegree ^ 4)

/-- Steps 3–5.

Uncharged local steps:
* `fixedTest o3 i j` in each of the `(n-3)²` charged iterations: a scan of the orbit list `o3`,
  `O(Σ_B |B|)` comparisons;
* `selectFlags`, the length test and `headD`: `O(n)` list operations;
* `toFinMod`: one division with remainder. -/
def step34 (f : ℤ[X]) (a : List (ℚ × ℚ)) (h3 : 3 ≤ f.natDegree) :
    GProg (Option (List (Perm (Fin f.natDegree)))) := do
  let o3 ← stab f a 3
  let flags ← (List.range' 3 (f.natDegree - 3)).mapM fun i =>
    stepAll (List.range' 3 (f.natDegree - 3)) (fixedTest o3 i)
  if (selectFlags (List.range' 3 (f.natDegree - 3)) flags).length = 1 then
    step4 tup landau f a ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
      (toFinMod f.natDegree (by omega)
        ((selectFlags (List.range' 3 (f.natDegree - 3)) flags).headD 0))
  else landau f a (f.natDegree ^ 4)

/-- **Algorithm 4.3.**

Uncharged local steps:
* `transTest o t i` in each of the `2n` charged iterations of step 1: a scan of the orbit list of
  `stab` for `t = 1, 2`, `O(Σ_B |B|)` comparisons;
* the tests `n < 3`, `t1 && t2`, `n ≤ 24` and on the Boolean answers of `giant`: constant;
* `giantGens`: forming the `n(n-1)/2` transpositions or their `(n(n-1)/2)²` products;
* steps 3–5: see `step34` and `step4`. -/
def algA3 (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (Option (List (Perm (Fin f.natDegree)))) :=
  if h3 : f.natDegree < 3 then landau f a f.natDegree.factorial else do
    let o1 ← stab f a 1
    let o2 ← stab f a 2
    let t1 ← stepAll (List.range f.natDegree) (transTest o1 1)
    let t2 ← stepAll (List.range f.natDegree) (transTest o2 2)
    if t1 && t2 then
      if f.natDegree ≤ 24 then landau f a f.natDegree.factorial else do
        let g ← giant f a
        if g.1 then pure (some (giantGens f.natDegree g.2))
        else step34 stab tup landau f a (by omega)
    else pure none

end Program

section Correct

variable {stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))}
  {tup : (f : ℤ[X]) → List (ℚ × ℚ) → (t : ℕ) → GProg (List (List (Fin t ↪ Fin f.natDegree)))}
  {giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)}
  {landau : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (Option (List (Perm (Fin f.natDegree))))}
  {O : GOracle}

/-- The part of `StabOrbitsSpec` used: same block ⇔ same orbit of the pointwise stabilizer. -/
def StabOK (stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))) (O : GOracle) : Prop :=
  ∀ f a ℓ t, GoodInput f a ℓ → t ≤ f.natDegree → ∀ i j : Fin f.natDegree, t ≤ (i : ℕ) →
    t ≤ (j : ℕ) → ((∃ B ∈ (stab f a t).run O, (i : ℕ) ∈ B ∧ (j : ℕ) ∈ B) ↔
      ∃ π ∈ GalLab f ℓ, (∀ k : Fin f.natDegree, (k : ℕ) < t → π k = k) ∧ π i = j)

/-- The part of `ResolventTupleOrbitsSpec` used, for `t = 4`. -/
def TupOK (tup : (f : ℤ[X]) → List (ℚ × ℚ) → (t : ℕ) → GProg (List (List (Fin t ↪ Fin f.natDegree))))
    (O : GOracle) : Prop :=
  ∀ f a ℓ, GoodInput f a ℓ → ∀ x y : Fin 4 ↪ Fin f.natDegree,
    ((∃ B ∈ (tup f a 4).run O, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y)

/-- `GiantTestSpec`, correctness part. -/
def GiantOK (giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)) (O : GOracle) : Prop :=
  ∀ f a ℓ, GoodInput f a ℓ → 8 ≤ f.natDegree →
    (((giant f a).run O).1 = true ↔ IsGiant (GalLab f ℓ)) ∧
    (((giant f a).run O).2 = true ↔ GalLab f ℓ = ⊤)

/-- `LandauLabSpec`, the part used. -/
def LandauOK
    (landau : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (Option (List (Perm (Fin f.natDegree)))))
    (O : GOracle) : Prop :=
  ∀ f a ℓ b, GoodInput f a ℓ → 1 ≤ b → Nat.card (GalLab f ℓ) ≤ b →
    ∃ gens, (landau f a b).run O = some gens ∧ genGroup gens = GalLab f ℓ

theorem step4_correct (htu : TupOK tup O) (hla : LandauOK landau O) (hB : BurnsideTwoTransitive)
    (hH : HeringEven) (h3AS : ThreeTransitiveAlmostSimple) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hgood : GoodInput f a ℓ) (h25 : 24 < f.natDegree)
    (h3t : IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3)
    {z₀ z₁ z₂ w₀ : Fin f.natDegree} (h01 : z₀ ≠ z₁) (h12 : z₁ ≠ z₂) (h02 : z₀ ≠ z₂)
    (hc : IsCompletion (GalLab f ℓ : Set (Perm (Fin f.natDegree))) z₀ z₁ z₂ w₀)
    (halt : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 4 ∨
      Checks z₀ (complTable ((tup f a 4).run O) z₀ z₁ z₂ w₀)) :
    ∃ gens, (step4 tup landau f a z₀ z₁ z₂ w₀).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  unfold step4
  simp only [Prog.run_bind, run_stepAll]
  have hW := fun x y z (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) =>
    isCompletion_complTable (GalLab f ℓ) h3t _ (htu f a ℓ hgood) h01 h12 h02 hc hxy hyz hxz
  by_cases hok : (allTriples f.natDegree).all (fun t => decide (CheckAt z₀
      (complTable ((tup f a 4).run O) z₀ z₁ z₂ w₀) t.1 t.2.1 t.2.2)) = true
  · rw [if_pos hok]
    have hchk : Checks z₀ (complTable ((tup f a 4).run O) z₀ z₁ z₂ w₀) := fun x y z =>
      of_decide_eq_true (List.all_eq_true.1 hok (x, y, z) (mem_allTriples _))
    exact ⟨_, rfl, genGroup_aglGens hB hH h3AS _ h3t h25 hW hchk⟩
  · rw [if_neg hok]
    rcases halt with hord | hchk
    · exact hla f a ℓ _ hgood (Nat.one_le_pow _ _ (by omega)) hord
    · exfalso
      apply hok
      exact List.all_eq_true.2 fun t _ => decide_eq_true (hchk _ _ _)

theorem step34_correct (hst : StabOK stab O) (htu : TupOK tup O) (hla : LandauOK landau O)
    (hB : BurnsideTwoTransitive) (hH : HeringEven) (h3AS : ThreeTransitiveAlmostSimple)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hgood : GoodInput f a ℓ)
    (h3 : 3 ≤ f.natDegree) (h25 : 24 < f.natDegree)
    (h3t : IsMultiplyPretransitive (GalLab f ℓ) (Fin f.natDegree) 3)
    (hng : ¬ IsGiant (GalLab f ℓ)) :
    ∃ gens, (step34 stab tup landau f a h3).run O = some gens ∧ genGroup gens = GalLab f ℓ := by
  unfold step34
  simp only [Prog.run_bind, Prog.run_mapM, run_stepAll, selectFlags_map]
  set n := f.natDegree with hn
  set G := GalLab f ℓ
  set L := List.range' 3 (n - 3)
  set o3 := (stab f a 3).run O
  have hfixed : ∀ i : Fin n, 3 ≤ (i : ℕ) → (L.all (fixedTest o3 i) = true ↔
      ∀ π ∈ G, (∀ k : Fin n, (k : ℕ) < 3 → π k = k) → π i = i) := fun i hi =>
    all_fixedTest_iff h3 o3 G (hst f a ℓ 3 hgood h3) i hi
  have hland : Nat.card G ≤ n ^ 4 →
      ∃ gens, (landau f a (n ^ 4)).run O = some gens ∧ genGroup gens = G := fun h =>
    hla f a ℓ _ hgood (Nat.one_le_pow _ _ (by omega)) h
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp
  have hcard : 24 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact h25
  rcases prop41 hB hH h3AS G h3t hcard hng with ⟨d, -, ι, hι⟩ | ⟨-, hord⟩
  · -- `G = AGL_d(2)`: one linear factor, the checks pass
    have hcw := completion_of_AGL G ι hι h01 h12 h02
    have hfl := fixed_eq_singleton h3 G (fun i => L.all (fixedTest o3 i)) hfixed hcw
    rw [if_pos (by rw [hfl]; rfl)]
    have hw₀ : toFinMod n (by omega) ((L.filter fun i => L.all (fixedTest o3 i)).headD 0) =
        ι.symm (ι ⟨0, by omega⟩ + ι ⟨1, by omega⟩ + ι ⟨2, by omega⟩) := by
      rw [hfl]
      exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
    rw [hw₀]
    refine step4_correct htu hla hB hH h3AS hgood h25 h3t h01 h12 h02 hcw (Or.inr ?_)
    exact checks_of_AGL G ι hι _ _ fun x y z hxy hyz hxz =>
      isCompletion_complTable G h3t _ (htu f a ℓ hgood) h01 h12 h02 hcw hxy hyz hxz
  · -- `|G| ≤ n⁴`
    rw [Fintype.card_fin] at hord
    by_cases hlen : (L.filter fun i => L.all (fixedTest o3 i)).length = 1
    · rw [if_pos hlen]
      obtain ⟨w₀, hw₀⟩ := List.length_eq_one_iff.1 hlen
      obtain ⟨hw₀n, hc⟩ := isCompletion_of_fixed h3 G (fun i => L.all (fixedTest o3 i)) hfixed hw₀
      have hw : toFinMod n (by omega) ((L.filter fun i => L.all (fixedTest o3 i)).headD 0) =
          ⟨w₀, hw₀n⟩ := by
        rw [hw₀]
        exact Fin.ext (Nat.mod_eq_of_lt hw₀n)
      rw [hw]
      exact step4_correct htu hla hB hH h3AS hgood h25 h3t h01 h12 h02 hc (Or.inl hord)
    · rw [if_neg hlen]
      exact hland hord

/-- **Correctness of Algorithm 4.3** (Theorem A3): for good input, if `G` is `3`-transitive the
program outputs generators of `G`, and otherwise `none`. -/
theorem algA3_correct (hst : StabOK stab O) (htu : TupOK tup O) (hgi : GiantOK giant O)
    (hla : LandauOK landau O) (hLit : Literature) (hH : HeringEven) (f : ℤ[X])
    (a : List (ℚ × ℚ)) (ℓ : Labelling f) (hgood : GoodInput f a ℓ) :
    (IsKTransitiveGal f 3 →
      ∃ gens, (algA3 stab tup giant landau f a).run O = some gens ∧ genGroup gens = GalLab f ℓ) ∧
    (¬ IsKTransitiveGal f 3 → (algA3 stab tup giant landau f a).run O = none) := by
  rw [isKTransitiveGal_iff ℓ 3]
  set n := f.natDegree with hn
  set G := GalLab f ℓ
  have hcardG : Nat.card G ≤ n.factorial := by
    have := Subgroup.card_le_card_group G
    rw [Nat.card_perm] at this
    rwa [show Nat.card (Fin n) = n from by simp] at this
  by_cases h3 : n < 3
  · unfold algA3
    rw [dif_pos h3]
    exact ⟨fun _ => hla f a ℓ _ hgood (Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)) hcardG,
      fun h => absurd (threeTrans_of_lt h3 _) h⟩
  unfold algA3
  rw [dif_neg h3]
  simp only [Prog.run_bind, run_stepAll]
  have ht1 := all_transTest_iff (t := 1) (by omega) ((stab f a 1).run O) _
    (hst f a ℓ 1 hgood (by omega))
  have ht2 := all_transTest_iff (t := 2) (by omega) ((stab f a 2).run O) _
    (hst f a ℓ 2 hgood (by omega))
  have hiff := threeTrans_iff_stab (by omega) G (galLab_isPretransitive hgood.1 hgood.2.1 ℓ)
  by_cases h3t : IsMultiplyPretransitive G (Fin n) 3
  · have hb : ((List.range n).all (transTest ((stab f a 1).run O) 1) &&
        (List.range n).all (transTest ((stab f a 2).run O) 2)) = true := by
      rw [Bool.and_eq_true, ht1, ht2]
      exact hiff.1 h3t
    rw [if_pos hb]
    refine ⟨fun _ => ?_, fun h => absurd h3t h⟩
    by_cases h24 : n ≤ 24
    · rw [if_pos h24]
      exact hla f a ℓ _ hgood (Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)) hcardG
    rw [if_neg h24]
    simp only [Prog.run_bind]
    obtain ⟨hg1, hg2⟩ := hgi f a ℓ hgood (by omega)
    by_cases hg : IsGiant G
    · rw [if_pos (hg1.2 hg)]
      exact ⟨_, rfl, genGroup_giantGens (by omega) G hg _ hg2⟩
    · rw [if_neg (fun h => hg (hg1.1 h))]
      exact step34_correct hst htu hla hLit.burnside hH hLit.threeTransitive hgood (by omega)
        (by omega) h3t hg
  · have hb : ¬ ((List.range n).all (transTest ((stab f a 1).run O) 1) &&
        (List.range n).all (transTest ((stab f a 2).run O) 2)) = true := by
      rw [Bool.and_eq_true, ht1, ht2]
      exact fun h => h3t (hiff.2 h)
    rw [if_neg hb]
    exact ⟨fun h => absurd h h3t, fun _ => rfl⟩

end Correct

end GaloisGroups.E2E

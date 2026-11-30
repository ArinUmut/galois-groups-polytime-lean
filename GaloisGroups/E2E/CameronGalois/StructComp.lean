import Mathlib
import GaloisGroups.E2E.Interface.Oracles
import GaloisGroups.E2E.CameronGalois.JohnsonComp
import GaloisGroups.E2E.CameronGalois.Bridge

/-!
# Proposition 3.3 on an answer of the factorization oracle, computably

The cameron package's `structureAlg P` takes a prime factorization `P : CartFactorization Γ` and
chooses its parameters and isomorphisms classically. Algorithm 3.7 receives the factorization as an
answer `out : FHSOut N` of the query `cartesianFactor` [FHS85]: factor graphs and coordinates. Here:

* `coordOK Γ out` (decidable): the coordinate map is injective, the number of vertices is the
  product of the factor sizes, and adjacency in `Γ` is adjacency in the product; `coordIso` is then
  the isomorphism `Γ ≃ □_i F_i` with inverse found by search.
* `recF out i`: Lemma 3.2 (`johnsonRecognize`) on the factor `i`; `structCond out k m`
  (decidable): every factor is recognized with parameters `(k, m)`, `m ≥ 5`, `2k < m`,
  `(k, s) ≠ (1, 1)`, `s ≥ 1` (the cameron package's `StructureCond`).
* `structOfC Γ out : Option (ProductStructure Γ)`: the structure `ι = (⊠ ψ_i) ∘ coord`, with the
  isomorphisms `johnsonIsoC` of the factors.
* `structOfC_sound`: every output has `2k < m`, `k ≥ 1`, `m ≥ 5`, `(k, r) ≠ (1, 1)`, `r ≥ 1`.
* `structOfC_complete` (under Sabidussi's theorem): on a valid answer for a connected graph
  `Γ ≅ J(m, k)^{□r}` (`m > 2k ≥ 2`, `m ≥ 5`, `(k, r) ≠ (1, 1)`), the output has parameters
  `(m, k, r)`.
* `structOfC_params_eq_structureAlg`: on a valid answer, `structOfC` and the cameron package's
  `structureAlg` succeed together and with the same parameters `(m, k, r)`; they differ at most in
  the isomorphism `ι`, which `structureAlg` chooses classically.
-/

namespace GaloisGroups

open Finset E2E

/-- Adjacency of a graph given by a Boolean matrix is decidable. -/
instance decAdjGraphData (Γ : GraphData) : DecidableRel Γ.toGraph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (Γ.adj i j = true ∨ Γ.adj j i = true)))

instance decAdjFactorGraph {N : ℕ} (out : FHSOut N) (i : Fin out.s) :
    DecidableRel (out.factorGraph i).Adj :=
  decAdjGraphData _

instance decAdjPiBox {s : ℕ} {V : Fin s → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (F : ∀ i, SimpleGraph (V i)) [∀ i, DecidableRel (F i).Adj] : DecidableRel (piBox F).Adj :=
  fun x y => inferInstanceAs (Decidable (∃ i, (F i).Adj (x i) (y i) ∧ ∀ j, j ≠ i → x j = y j))

variable (Γ : GraphData) (out : FHSOut Γ.N)

/-- The coordinate check of a factorization answer. -/
def CoordOK : Prop :=
  (∀ u v : Fin Γ.N, out.coord u = out.coord v → u = v) ∧ (∏ i, out.sizes i) = Γ.N ∧
    ∀ u v : Fin Γ.N, Γ.toGraph.Adj u v ↔ (piBox out.factorGraph).Adj (out.coord u) (out.coord v)

instance : Decidable (CoordOK Γ out) := by unfold CoordOK; infer_instance

variable {Γ out}

theorem coord_bijective (h : CoordOK Γ out) : Function.Bijective out.coord :=
  (Fintype.bijective_iff_injective_and_card out.coord).2
    ⟨fun u v huv => h.1 u v huv, by simp [Fintype.card_pi, h.2.1]⟩

/-- The vertex with coordinates `z`, by a search. -/
def coordInv (h : CoordOK Γ out) (z : ∀ i, Fin (out.sizes i)) : Fin Γ.N :=
  ((List.finRange Γ.N).find? fun v => decide (out.coord v = z)).get (by
    rw [List.find?_isSome]
    obtain ⟨v, hv⟩ := (coord_bijective h).2 z
    exact ⟨v, List.mem_finRange v, by simpa using hv⟩)

theorem coord_coordInv (h : CoordOK Γ out) (z : ∀ i, Fin (out.sizes i)) :
    out.coord (coordInv h z) = z := by
  unfold coordInv
  have hs : ((List.finRange Γ.N).find? fun v => decide (out.coord v = z)).isSome := by
    rw [List.find?_isSome]
    obtain ⟨v, hv⟩ := (coord_bijective h).2 z
    exact ⟨v, List.mem_finRange v, by simpa using hv⟩
  have := List.find?_some (Option.eq_some_of_isSome hs)
  simpa using this

/-- The isomorphism `Γ ≃ □_i F_i` given by the coordinates. -/
def coordIso (h : CoordOK Γ out) : Γ.toGraph ≃g boxPi out.factorGraph where
  toFun := out.coord
  invFun := coordInv h
  left_inv v := h.1 _ _ (coord_coordInv h _)
  right_inv z := coord_coordInv h z
  map_rel_iff' {u v} := (h.2.2 u v).symm

theorem coordIso_apply (h : CoordOK Γ out) (v : Fin Γ.N) : coordIso h v = out.coord v := rfl

variable (out)

/-- Lemma 3.2 on the factor `i`. -/
def recF (i : Fin out.s) : Option (ℕ × Finset (Finset (Fin (out.sizes i)))) :=
  johnsonRecognize (fGraphOf (out.factorGraph i))

/-- The factor `i` is recognized with parameters `(k, m)`. -/
def RecOK {V : Type} (o : Option (ℕ × Finset (Finset V))) (k m : ℕ) : Prop :=
  match o with
  | some (k', 𝒱) => k' = k ∧ #𝒱 = m
  | none => False

instance {V : Type} (o : Option (ℕ × Finset (Finset V))) (k m : ℕ) : Decidable (RecOK o k m) := by
  unfold RecOK
  split <;> infer_instance

theorem recOK_iff {V : Type} {o : Option (ℕ × Finset (Finset V))} {k m : ℕ} :
    RecOK o k m ↔ ∃ 𝒱, o = some (k, 𝒱) ∧ #𝒱 = m := by
  unfold RecOK
  split
  · next k' 𝒱 =>
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨𝒱, rfl, h⟩
    · rintro ⟨𝒱', h, h'⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, h'⟩
  · simp

/-- The acceptance condition of Proposition 3.3 (the cameron package's `StructureCond`). -/
def StructCond (k m : ℕ) : Prop :=
  0 < out.s ∧ 2 * k < m ∧ 5 ≤ m ∧ (k, out.s) ≠ (1, 1) ∧ ∀ i, RecOK (recF out i) k m

instance (k m : ℕ) : Decidable (StructCond out k m) := by unfold StructCond; infer_instance

/-- The isomorphism of a recognized factor with `J(Fin m, k)`. -/
def factorIsoC (i : Fin out.s) (k m : ℕ) (h : RecOK (recF out i) k m) :
    out.factorGraph i ≃g johnsonGraph (Fin m) k :=
  match hr : recF out i, h with
  | some (k', 𝒱), h => by
    have hc := (recog_sound _ _ (hr : johnsonRecognize (fGraphOf (out.factorGraph i)) =
      some (k', 𝒱))).2.2
    exact h.1 ▸ (johnsonIsoC hc).trans (johnsonRelabel (finCongr h.2) k')
  | none, h => h.elim

variable (Γ)

/-- **Proposition 3.3 on a factorization answer**, computably. -/
def structOfC : Option (ProductStructure Γ.toGraph) :=
  if hco : CoordOK Γ out then
    if h0 : 0 < out.s then
      match recF out ⟨0, h0⟩ with
      | none => none
      | some (k, 𝒱₀) =>
        if hcond : StructCond out k #𝒱₀ then
          some ⟨#𝒱₀, k, out.s,
            (coordIso hco).trans (boxPiCongr fun i => factorIsoC out i k #𝒱₀ (hcond.2.2.2.2 i))⟩
        else none
    else none
  else none

variable {Γ out}

theorem structOfC_eq_some {S : ProductStructure Γ.toGraph} (h : structOfC Γ out = some S) :
    CoordOK Γ out ∧ StructCond out S.k S.m ∧ S.r = out.s := by
  unfold structOfC at h
  split_ifs at h with hco h0
  split at h
  · exact absurd h (by simp)
  · split_ifs at h with hcond
    simp only [Option.some.injEq] at h
    subst h
    exact ⟨hco, hcond, rfl⟩

/-- **Proposition 3.3, soundness**, for `structOfC`. -/
theorem structOfC_sound {S : ProductStructure Γ.toGraph} (h : structOfC Γ out = some S) :
    2 * S.k < S.m ∧ 1 ≤ S.k ∧ 5 ≤ S.m ∧ (S.k, S.r) ≠ (1, 1) ∧ 0 < S.r := by
  obtain ⟨-, ⟨h0, hkm, h5, h11, hall⟩, hr⟩ := structOfC_eq_some h
  obtain ⟨𝒱, h𝒱, -⟩ := recOK_iff.1 (hall ⟨0, h0⟩)
  have hk := (recog_sound _ _ (h𝒱 : johnsonRecognize (fGraphOf (out.factorGraph ⟨0, h0⟩)) =
    some (S.k, 𝒱))).1
  exact ⟨hkm, hk, h5, hr ▸ h11, hr ▸ h0⟩

/-- The answer as a prime factorization, when it is one. -/
def toCart (hprime : ∀ i, E2E.IsPrimeGraph (out.factorGraph i))
    (e : Γ.toGraph ≃g piBox out.factorGraph) : CartFactorization Γ.toGraph where
  r := out.s
  V := fun i => Fin (out.sizes i)
  F := out.factorGraph
  prime := fun i => isPrimeGraph_of_E2E (hprime i)
  iso := ⟨e.toEquiv, e.map_rel_iff'⟩

theorem coordOK_of_valid {e : Γ.toGraph ≃g piBox out.factorGraph} (he : ⇑e = out.coord) :
    CoordOK Γ out := by
  refine ⟨fun u v huv => e.injective (by rw [he]; exact huv), ?_, fun u v => ?_⟩
  · have h := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin, Fintype.card_pi] at h
    exact h.symm
  · rw [← he]
    exact e.map_rel_iff.symm

/-- `structOfC` accepts with parameters `(k, m)` iff the cameron package's acceptance condition
holds for the factorization `toCart`. -/
theorem structCond_iff (hprime : ∀ i, E2E.IsPrimeGraph (out.factorGraph i))
    (e : Γ.toGraph ≃g piBox out.factorGraph) (k m : ℕ) :
    StructCond out k m ↔ StructureCond (toCart hprime e) k m := by
  unfold StructCond StructureCond
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_)))
  exact forall_congr' fun i => recOK_iff

theorem structOfC_isSome_iff (hprime : ∀ i, E2E.IsPrimeGraph (out.factorGraph i))
    {e : Γ.toGraph ≃g piBox out.factorGraph} (he : ⇑e = out.coord) (k m : ℕ)
    (hc : StructCond out k m) :
    ∃ S, structOfC Γ out = some S ∧ S.m = m ∧ S.k = k ∧ S.r = out.s := by
  have hco := coordOK_of_valid he
  have h0 := hc.1
  obtain ⟨𝒱, h𝒱, hm⟩ := recOK_iff.1 (hc.2.2.2.2 ⟨0, h0⟩)
  unfold structOfC
  rw [dif_pos hco, dif_pos h0]
  split
  · next hn => rw [hn] at h𝒱; exact absurd h𝒱 (by simp)
  · next k' 𝒱' hs =>
    rw [hs] at h𝒱
    simp only [Option.some.injEq, Prod.mk.injEq] at h𝒱
    obtain ⟨rfl, rfl⟩ := h𝒱
    rw [dif_pos (hm ▸ hc)]
    exact ⟨_, rfl, hm, rfl, rfl⟩

/-- **Proposition 3.3, completeness**, for `structOfC` (under Sabidussi's theorem). -/
theorem structOfC_complete (hSab : SabidussiUnique) (hconn : Γ.toGraph.Connected)
    (hprime : ∀ i, E2E.IsPrimeGraph (out.factorGraph i)) {e : Γ.toGraph ≃g piBox out.factorGraph}
    (he : ⇑e = out.coord) {m k r : ℕ} (e' : Γ.toGraph ≃g johnsonPow (Fin m) k r) (hk : 1 ≤ k)
    (hm : 2 * k < m) (h5 : 5 ≤ m) (h11 : (k, r) ≠ (1, 1)) (hr : 0 < r) :
    ∃ S, structOfC Γ out = some S ∧ S.m = m ∧ S.k = k ∧ S.r = r := by
  obtain ⟨S₀, hS₀, hm₀, hk₀, hr₀⟩ :=
    structureAlg_complete hSab hconn e' hk hm h5 h11 hr (toCart hprime e)
  obtain ⟨hcond, hr'⟩ := structureAlg_eq_some hS₀
  obtain ⟨S, hS, h1, h2, h3⟩ := structOfC_isSome_iff hprime he S₀.k S₀.m
    ((structCond_iff hprime e _ _).2 hcond)
  exact ⟨S, hS, h1.trans hm₀, h2.trans hk₀, h3.trans (hr'.symm.trans hr₀)⟩

/-- **`structOfC` and `structureAlg` agree on their parameters**: on a valid answer, one succeeds iff
the other does, with the same `(m, k, r)`. -/
theorem structOfC_params_eq_structureAlg (hprime : ∀ i, E2E.IsPrimeGraph (out.factorGraph i))
    {e : Γ.toGraph ≃g piBox out.factorGraph} (he : ⇑e = out.coord) :
    ((structOfC Γ out).map fun S => (S.m, S.k, S.r)) =
      ((structureAlg (toCart hprime e)).map fun S => (S.m, S.k, S.r)) := by
  cases h₁ : structureAlg (toCart hprime e) with
  | some S₀ =>
    obtain ⟨hcond, hr'⟩ := structureAlg_eq_some h₁
    obtain ⟨S, hS, h1, h2, h3⟩ := structOfC_isSome_iff hprime he S₀.k S₀.m
      ((structCond_iff hprime e _ _).2 hcond)
    rw [hS]
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq]
    exact ⟨h1, h2, h3.trans hr'.symm⟩
  | none =>
    cases h₂ : structOfC Γ out with
    | none => rfl
    | some S =>
      exfalso
      obtain ⟨-, hcond, -⟩ := structOfC_eq_some h₂
      unfold structureAlg at h₁
      rw [dif_pos ⟨S.k, S.m, (structCond_iff hprime e _ _).1 hcond⟩] at h₁
      exact absurd h₁ (by simp)

end GaloisGroups

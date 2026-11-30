import Mathlib
import GaloisGroups.E2E.Cameron.JohnsonRec

/-!
# A computable form of the isomorphism of Lemma 3.2

The cameron package builds the isomorphism `G ≃ J(𝒱, k)` of a successful run of Lemma 3.2 by
`Equiv.ofBijective` (`isoOfCheck`) and relabels `𝒱` by `Finset.equivFin`; both are noncomputable.
For graphs on `Fin s`:

* `isoOfCheckC hc`: the same map `v ↦ ψ(v)` (`isoOfCheckC_apply`), with the inverse found by a search
  over `List.finRange s`.
* `famList 𝒱`, `famEquiv 𝒱 : {P // P ∈ 𝒱} ≃ Fin #𝒱`: the members of `𝒱` listed in the order of
  their sorted element lists, and the position in this list.
* `johnsonIsoC hc : G ≃g J(Fin #𝒱, k)`.
-/

namespace GaloisGroups

open Finset

section Iso

variable {s : ℕ} {G : SimpleGraph (Fin s)} [DecidableRel G.Adj] {k : ℕ}
  {𝒱 : Finset (Finset (Fin s))}

theorem psiPts_card (hc : (fGraphOf G).Check k 𝒱) (v : Fin s) : (psiPts 𝒱 v).card = k := by
  rw [← card_map, map_psiPts]
  exact hc.2.1 v (mem_univ v)

theorem exists_psiPts_eq (hc : (fGraphOf G).Check k 𝒱) (T : {S : Finset 𝒱 // S.card = k}) :
    ∃ v, psiPts 𝒱 v = T.1 := by
  obtain ⟨v, hv⟩ := (isoOfCheck hc).surjective T
  exact ⟨v, congrArg Subtype.val hv⟩

theorem psiPts_injective (hc : (fGraphOf G).Check k 𝒱) : Function.Injective (psiPts 𝒱) := by
  intro u v e
  have := congrArg (map (Function.Embedding.subtype _)) e
  rw [map_psiPts, map_psiPts] at this
  exact hc.2.2.1 u (mem_univ u) v (mem_univ v) this

/-- The vertex with `ψ(v) = T`, by a search. -/
def psiInv (hc : (fGraphOf G).Check k 𝒱) (T : {S : Finset 𝒱 // S.card = k}) : Fin s :=
  ((List.finRange s).find? fun v => decide (psiPts 𝒱 v = T.1)).get (by
    rw [List.find?_isSome]
    obtain ⟨v, hv⟩ := exists_psiPts_eq hc T
    exact ⟨v, List.mem_finRange v, by simpa using hv⟩)

theorem psiPts_psiInv (hc : (fGraphOf G).Check k 𝒱) (T : {S : Finset 𝒱 // S.card = k}) :
    psiPts 𝒱 (psiInv hc T) = T.1 := by
  unfold psiInv
  have h := List.find?_some (Option.eq_some_of_isSome (by
    rw [List.find?_isSome]
    obtain ⟨v, hv⟩ := exists_psiPts_eq hc T
    exact ⟨v, List.mem_finRange v, by simpa using hv⟩ :
      ((List.finRange s).find? fun v => decide (psiPts 𝒱 v = T.1)).isSome))
  simpa using h

/-- **The isomorphism of Lemma 3.2, computably**: `v ↦ ψ(v) = {P ∈ 𝒱 : v ∈ P}`. -/
def isoOfCheckC (hc : (fGraphOf G).Check k 𝒱) : G ≃g johnsonGraph 𝒱 k where
  toFun v := ⟨psiPts 𝒱 v, psiPts_card hc v⟩
  invFun T := psiInv hc T
  left_inv v := psiPts_injective hc (psiPts_psiInv hc _)
  right_inv T := Subtype.ext (psiPts_psiInv hc T)
  map_rel_iff' {u v} := (isoOfCheck hc).map_rel_iff'

theorem isoOfCheckC_apply (hc : (fGraphOf G).Check k 𝒱) (v : Fin s) :
    (isoOfCheckC hc v).1 = psiPts 𝒱 v := rfl

theorem mem_isoOfCheckC (hc : (fGraphOf G).Check k 𝒱) (v : Fin s) (P : 𝒱) :
    P ∈ (isoOfCheckC hc v).1 ↔ v ∈ P.1 := by
  change P ∈ psiPts 𝒱 v ↔ _
  simp [psiPts]

end Iso

section Enum

variable {s : ℕ}

/-- The members of `𝒱`, in the order of their sorted element lists. -/
def famList (𝒱 : Finset (Finset (Fin s))) : List (Finset (Fin s)) :=
  ((𝒱.image fun P => P.sort (· ≤ ·)).sort (· ≤ ·)).map List.toFinset

theorem sort_toFinset' (P : Finset (Fin s)) : (P.sort (· ≤ ·)).toFinset = P :=
  Finset.sort_toFinset _ _

theorem mem_famList {𝒱 : Finset (Finset (Fin s))} {P : Finset (Fin s)} :
    P ∈ famList 𝒱 ↔ P ∈ 𝒱 := by
  simp only [famList, List.mem_map, Finset.mem_sort, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, rfl⟩
    rwa [sort_toFinset']
  · intro hP
    exact ⟨_, ⟨P, hP, rfl⟩, sort_toFinset' P⟩

theorem sort_injective : Function.Injective fun P : Finset (Fin s) => P.sort (· ≤ ·) := by
  intro P Q h
  rw [← sort_toFinset' P, ← sort_toFinset' Q]
  exact congrArg List.toFinset h

theorem famList_nodup (𝒱 : Finset (Finset (Fin s))) : (famList 𝒱).Nodup := by
  refine List.Nodup.map_on ?_ (Finset.sort_nodup _ _)
  intro a ha b hb hab
  rw [Finset.mem_sort, Finset.mem_image] at ha hb
  obtain ⟨P, -, rfl⟩ := ha
  obtain ⟨Q, -, rfl⟩ := hb
  simp only [sort_toFinset'] at hab
  rw [hab]

theorem length_famList (𝒱 : Finset (Finset (Fin s))) : (famList 𝒱).length = #𝒱 := by
  rw [famList, List.length_map, Finset.length_sort,
    Finset.card_image_of_injective _ sort_injective]

/-- The position of a member of `𝒱` in `famList 𝒱`. -/
def famEquiv (𝒱 : Finset (Finset (Fin s))) : {P // P ∈ 𝒱} ≃ Fin #𝒱 where
  toFun P := ⟨(famList 𝒱).idxOf P.1, by
    rw [← length_famList]
    exact List.idxOf_lt_length_of_mem (mem_famList.2 P.2)⟩
  invFun i := ⟨(famList 𝒱).get ⟨i, by rw [length_famList]; exact i.2⟩,
    mem_famList.1 (List.get_mem _ _)⟩
  left_inv P := Subtype.ext (List.idxOf_get _)
  right_inv i := Fin.ext (by
    have := List.get_idxOf (famList_nodup 𝒱) ⟨i, by rw [length_famList]; exact i.2⟩
    simpa using this)

/-- **The isomorphism of Lemma 3.2 onto `J(Fin m, k)`, computably.** -/
def johnsonIsoC {G : SimpleGraph (Fin s)} [DecidableRel G.Adj] {k : ℕ}
    {𝒱 : Finset (Finset (Fin s))} (hc : (fGraphOf G).Check k 𝒱) : G ≃g johnsonGraph (Fin #𝒱) k :=
  (isoOfCheckC hc).trans (johnsonRelabel (famEquiv 𝒱) k)

end Enum

end GaloisGroups

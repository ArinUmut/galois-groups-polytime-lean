import GaloisGroups.E2E.NumberTheoryProg.P12Prog

/-!
# Proposition 1.2: runs of the parts of `red12`

* `findRes_spec`: the search over `c'` returns the first labelled resolvent that is not `none`, and
  returns something when one exists.
* `pan_labels`: Pan's approximations of the roots of a monic separable `N ∈ ℤ[X]` to at least
  `(size N + 1) n² + 2` bits label its roots (`LabelledBy`), and approximate the labelled roots.
* `coordGroups_eq`, `length_coordGroups`: the groups of labels with coordinate `i`.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

variable {O : GOracle}

/-! ### The search over `c'` -/

theorem foldl_findStep_some (N : ℤ[X]) (b : List (ℚ × ℚ)) (k : ℕ)
    (E : ℕ → Fin (5 ^ k) → SLP N.natDegree) (r : ℤ[X] × List (ℚ × ℚ)) :
    ∀ l : List ℕ, (l.foldlM (findStep N b k E) (some r)).run O = some r
  | [] => rfl
  | c :: l => by
    rw [List.foldlM_cons, Prog.run_bind]
    exact foldl_findStep_some N b k E r l

theorem foldl_findStep_none (N : ℤ[X]) (b : List (ℚ × ℚ)) (k : ℕ)
    (E : ℕ → Fin (5 ^ k) → SLP N.natDegree) : ∀ l : List ℕ,
    (∀ r, (l.foldlM (findStep N b k E) none).run O = some r →
      ∃ c ∈ l, (labResP N b (5 ^ k) (E (c + 1))).run O = some r) ∧
    ((∃ c ∈ l, (labResP N b (5 ^ k) (E (c + 1))).run O ≠ none) →
      (l.foldlM (findStep N b k E) none).run O ≠ none)
  | [] => ⟨fun r h => by simp at h, fun ⟨c, hc, _⟩ => by simp at hc⟩
  | c :: l => by
    have hstep : (findStep N b k E none c).run O = (labResP N b (5 ^ k) (E (c + 1))).run O := rfl
    rw [List.foldlM_cons, Prog.run_bind, hstep]
    cases hc : (labResP N b (5 ^ k) (E (c + 1))).run O with
    | some r0 =>
      rw [foldl_findStep_some]
      exact ⟨fun r hr => ⟨c, List.mem_cons_self, by rw [hc, hr]⟩, fun _ => by simp⟩
    | none =>
      obtain ⟨ih1, ih2⟩ := foldl_findStep_none N b k E l
      refine ⟨fun r hr => ?_, fun ⟨c', hc', hne⟩ => ?_⟩
      · obtain ⟨c', hc', h'⟩ := ih1 r hr
        exact ⟨c', List.mem_cons_of_mem _ hc', h'⟩
      · rcases List.mem_cons.1 hc' with rfl | hc'
        · exact absurd hc hne
        · exact ih2 ⟨c', hc', hne⟩

theorem findRes_spec (N : ℤ[X]) (b : List (ℚ × ℚ)) (k : ℕ)
    (E : ℕ → Fin (5 ^ k) → SLP N.natDegree) :
    (∀ r, (findRes N b k E).run O = some r →
      ∃ c < cMax k, (labResP N b (5 ^ k) (E (c + 1))).run O = some r) ∧
    ((∃ c < cMax k, (labResP N b (5 ^ k) (E (c + 1))).run O ≠ none) →
      (findRes N b k E).run O ≠ none) := by
  obtain ⟨h1, h2⟩ := foldl_findStep_none (O := O) N b k E (List.range (cMax k))
  exact ⟨fun r hr => by
      obtain ⟨c, hc, h⟩ := h1 r hr
      exact ⟨c, List.mem_range.1 hc, h⟩,
    fun ⟨c, hc, h⟩ => h2 ⟨c, List.mem_range.2 hc, h⟩⟩

/-! ### Labels from Pan's approximations -/

theorem natCard_rootSet_eq {N : ℤ[X]} (hsep : (fQ N).Separable) (hm : N.Monic) :
    Fintype.card ((fQ N).rootSet ℂ) = N.natDegree := by
  rw [card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _), hm.natDegree_map]

/-- **Pan's approximations label the roots.** -/
theorem pan_labels (hO : Level0Spec O) {N : ℤ[X]} (hm : N.Monic) (hsep : (fQ N).Separable) (P : ℕ)
    (hP : (polySize N + 1) * N.natDegree ^ 2 + 2 ≤ P) :
    ∃ ℓN : Labelling N, (ansRoots O N P).length = N.natDegree ∧
      LabelledBy (fQ N) (ansRoots O N P) ℓN ∧
      ∀ t : Fin N.natDegree,
        ‖toC ((ansRoots O N P).getD t (0, 0)) - ℓN t‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
  obtain ⟨e, he⟩ := hO.pan N P hm hsep
  generalize hb : ansRoots O N P = b at e he ⊢
  have hlen : b.length = N.natDegree := by
    rw [← natCard_rootSet_eq hsep hm, ← Fintype.card_fin b.length]
    exact Fintype.card_congr e
  have happ : ∀ t : Fin N.natDegree,
      ‖toC (b.getD t (0, 0)) - ((finCongr hlen.symm).trans e) t‖ < (2 : ℝ) ^ (-(P : ℤ)) := by
    intro t
    have := he (Fin.cast hlen.symm t)
    rw [List.getD_eq_getElem _ _ (by rw [hlen]; exact t.2)]
    simpa [List.get_eq_getElem] using this
  refine ⟨(finCongr hlen.symm).trans e, hlen, ⟨hlen, fun i j hij => ?_⟩, happ⟩
  set ℓN : Labelling N := (finCongr hlen.symm).trans e
  have hsepr := rootSep hm hsep (ℓN i).2 (ℓN j).2 (fun h0 => hij (ℓN.injective (Subtype.ext h0)))
  have hi := happ i
  have hε : (2 : ℝ) ^ (-(P : ℤ)) * 4 ≤ ((2 : ℝ) ^ ((polySize N + 1) * N.natDegree ^ 2))⁻¹ := by
    rw [two_zpow_neg]
    have h1 : (2 : ℝ) ^ ((polySize N + 1) * N.natDegree ^ 2 + 2) ≤ 2 ^ P := two_pow_le_two_pow hP
    rw [pow_add] at h1
    have hM : (2 : ℝ) ^ ((polySize N + 1) * N.natDegree ^ 2) * 4 ≤ 2 ^ P := by
      norm_num at h1 ⊢; linarith
    calc ((2 : ℝ) ^ P)⁻¹ * 4 ≤ ((2 : ℝ) ^ ((polySize N + 1) * N.natDegree ^ 2) * 4)⁻¹ * 4 := by
          gcongr
      _ = ((2 : ℝ) ^ ((polySize N + 1) * N.natDegree ^ 2))⁻¹ := by field_simp
  set z := toC (b.getD i (0, 0))
  have htri : ‖((ℓN i : ℂ)) - ℓN j‖ ≤ ‖z - ℓN i‖ + ‖z - ℓN j‖ := by
    calc ‖((ℓN i : ℂ)) - ℓN j‖ = ‖(z - ℓN j) - (z - ℓN i)‖ := by ring_nf
      _ ≤ ‖z - ℓN j‖ + ‖z - ℓN i‖ := norm_sub_le _ _
      _ = ‖z - ℓN i‖ + ‖z - ℓN j‖ := add_comm _ _
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(P : ℤ)) := by positivity
  linarith
/-! ### The coordinate groups -/

theorem coordGroups_eq {k n : ℕ} (coords : List (Option (Fin k))) (hlen : coords.length = n)
    (co : Fin n → Fin k) (hco : ∀ t : Fin n, coords.getD t none = some (co t)) (i : Fin k) :
    coordGroups k coords i = ((List.finRange n).filter fun t => co t = i).map Fin.val := by
  subst hlen
  unfold coordGroups
  have hr : List.range coords.length = (List.finRange coords.length).map Fin.val := by
    apply List.ext_getElem <;> simp
  rw [hr, List.filter_map]
  congr 1
  apply List.filter_congr
  intro t _
  simp only [Function.comp_apply]
  rw [hco t]
  simp only [Option.some_beq_some]
  rfl

theorem length_coordGroups {k n : ℕ} (coords : List (Option (Fin k))) (hlen : coords.length = n)
    (co : Fin n → Fin k) (hco : ∀ t : Fin n, coords.getD t none = some (co t)) (i : Fin k) :
    (coordGroups k coords i).length = (Finset.univ.filter fun t => co t = i).card := by
  classical
  rw [coordGroups_eq coords hlen co hco i, List.length_map, ← List.toFinset_card_of_nodup
    ((List.nodup_finRange n).filter _), List.toFinset_filter, List.toFinset_finRange]
  simp

end GaloisGroups.E2E.NumberTheoryProg

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import GaloisGroups.E2E.Primitive.ClassicalCert
import GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.LeviIndex

/-!
# Incidence distinctness

`GaloisGroups.E2E.Primitive.PaperCore.LeviMellin.IncidenceDistinct`

This module formalizes the combinatorial-geometric content of `lem:incidence`
(`research/paper_m8/sec_levi.tex`).  For each of the four incidence geometries
`r1:I1`--`r1:I4` of the paper the incidence sets `B_π ⊆ Ω` attached to the points
`π ∈ Π` satisfy

* (a) `a(B_π) = B_{a(π)}` for every `a` in the acting group `A` (equivariance),
* (b) every `B_π` is a nonempty proper subset of `Ω`,
* (c) the sets `B_π`, `π ∈ Π`, are pairwise distinct.

The formalization is organised as follows.

* `Incidence` is the abstract incidence datum `B : Π → Set Ω`; `Equivariant`,
  `Nontrivial` and `PairwiseDistinct` are the three conclusions (a), (b), (c).
* `Submodule.exists_finrank_eq_of_le` is the subspace-extension principle used
  throughout the paper's proofs: a subspace of dimension `≤ k` is contained in
  one of dimension exactly `k`.
* `linInc`, `linInc_equivariant`, `linInc_nonempty`, `linInc_ne_univ` and
  `linInc_injective` are the full case `r1:I1` (linear geometry, `k`-subspaces of
  `E` against the points `P`): part (a) for every `a : E ≃ₗ[K] E`, part (b), and
  part (c).
* `Submodule.exists_finrank_eq_of_le_of_le` is the relative version of the
  extension principle (inside a prescribed subspace `V'`).
* `Flag` and `flagIncP`/`flagIncH` model flags `Y ≤ Z` of type `(k, d - k)` in
  case `r1:I2`; `flagIncP_nonempty`, `flagIncP_ne_univ`, `flagIncP_injective`,
  `flagIncH_injective` and `flagIncP_ne_flagIncH` are parts (b) and (c) for the
  point and hyperplane incidences, including the mixed point/hyperplane case.
* The unitary section models the polar-space core of `r1:I3`/`r1:I4`:
  `IsTotallyIsotropic`, the orthogonal complement `orthoCompl`, the basic
  orthogonality lemmas (`le_orthoCompl_of_isTotallyIsotropic`,
  `orthoCompl_anti`, `le_orthoCompl_orthoCompl`), the disjointness of incidence
  sets of non-orthogonal points (`uniIsoInc_inter_eq_empty`), the `k = 1`
  distinctness in `r1:I3` (`uniIsoInc_one_injective`), and the hyperplane
  decomposition `inf_orthoCompl_eq_bot`/`sup_orthoCompl_eq_top`/
  `finrank_orthoCompl_eq` for a non-isotropic line, the `r1:I4`, `k = 1`
  geometry.

All arguments are field-linear algebra.
-/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace GaloisGroups.E2E.Primitive.PaperCore.LeviMellin

open Module

/-! ## 1. The abstract incidence datum -/

/-- An incidence system: a family of subsets `B π` of `Ω` indexed by `Π`. -/
structure Incidence (Ω Idx : Type*) where
  /-- The incidence set attached to `π`. -/
  B : Idx → Set Ω

namespace Incidence

variable {Ω Idx : Type*}

/-- Part (a) of `lem:incidence`: the incidence is equivariant for compatible
actions of a group `A` on `Ω` and on `Π`. -/
def Equivariant (I : Incidence Ω Idx) {A : Type*} [Group A]
    (actΩ : A → Ω → Ω) (actIdx : A → Idx → Idx) : Prop :=
  ∀ (a : A) (π : Idx), I.B (actIdx a π) = actΩ a '' I.B π

/-- Part (b) of `lem:incidence`: every incidence set is a nonempty proper subset. -/
def Nontrivial (I : Incidence Ω Idx) : Prop :=
  ∀ π : Idx, I.B π ≠ ∅ ∧ I.B π ≠ Set.univ

/-- Part (c) of `lem:incidence`: the incidence sets are pairwise distinct. -/
def PairwiseDistinct (I : Incidence Ω Idx) : Prop := Function.Injective I.B

/-- Parts (b) and (c) of `lem:incidence` hold simultaneously. -/
def Holds (I : Incidence Ω Idx) : Prop := I.Nontrivial ∧ I.PairwiseDistinct

theorem pairwiseDistinct_iff (I : Incidence Ω Idx) :
    I.PairwiseDistinct ↔ ∀ π σ : Idx, I.B π = I.B σ → π = σ :=
  Iff.rfl

theorem holds_iff (I : Incidence Ω Idx) :
    I.Holds ↔ (∀ π : Idx, I.B π ≠ ∅ ∧ I.B π ≠ Set.univ) ∧ Function.Injective I.B :=
  Iff.rfl

end Incidence

/-! ## 2. Extending a subspace to a prescribed dimension -/

section Extend

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- A subspace of dimension `≤ k` is contained in a subspace of dimension exactly `k`,
provided `k` does not exceed the dimension of the ambient space.  This is the
subspace-extension step used repeatedly in the proof of `lem:incidence`. -/
theorem exists_finrank_eq_of_le {S : Submodule K V} {k : ℕ}
    (hS : finrank K S ≤ k) (hk : k ≤ finrank K V) :
    ∃ W : Submodule K V, S ≤ W ∧ finrank K W = k := by
  classical
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl S
  have hdim : finrank K S + finrank K C = finrank K V := Submodule.finrank_add_eq_of_isCompl hC
  have hkC : k - finrank K S ≤ finrank K C := by omega
  have hcard : k - finrank K S ≤ (Finset.univ : Finset (Fin (finrank K C))).card := by
    simpa using hkC
  let b : Basis (Fin (finrank K C)) K C := Module.finBasis K C
  obtain ⟨t, -, htc⟩ := Finset.exists_subset_card_eq (s := Finset.univ) hcard
  let bt : {i // i ∈ t} → C := fun i => b i.1
  have hli : LinearIndependent K bt := by
    simpa [bt, Function.comp_def] using
      b.linearIndependent.comp (fun i : {i // i ∈ t} => i.1) Subtype.val_injective
  let T : Submodule K C := Submodule.span K (Set.range bt)
  have hT : finrank K T = t.card := by
    rw [finrank_span_eq_card hli, Fintype.card_coe, htc]
  refine ⟨S ⊔ T.map C.subtype, le_sup_left, ?_⟩
  have hdisj : Disjoint S (T.map C.subtype) :=
    hC.disjoint.mono le_rfl (Submodule.map_subtype_le C T)
  have hsup : finrank K ↥(S ⊔ T.map C.subtype) =
      finrank K S + finrank K (T.map C.subtype) := by
    have := Submodule.finrank_sup_add_finrank_inf_eq S (T.map C.subtype)
    rwa [hdisj.eq_bot, finrank_bot, add_zero] at this
  rw [hsup, Submodule.finrank_map_subtype_eq, hT]
  omega

/-- A subspace `S ≤ V'` of dimension `≤ k` is contained in a subspace `W` with
`S ≤ W ≤ V'` and `dim W = k`, provided `k ≤ dim V'`. -/
theorem exists_finrank_eq_of_le_of_le {V' : Submodule K V} {S : Submodule K V} (hSV : S ≤ V')
    {k : ℕ} (hS : finrank K S ≤ k) (hk : k ≤ finrank K V') :
    ∃ W : Submodule K V, S ≤ W ∧ W ≤ V' ∧ finrank K W = k := by
  classical
  let S' : Submodule K ↥V' := Submodule.comap V'.subtype S
  have hS' : finrank K S' = finrank K S := by
    have h := Submodule.finrank_map_subtype_eq V' S'
    rw [Submodule.map_comap_subtype, inf_of_le_right hSV] at h
    exact h.symm
  obtain ⟨W, hS'W, hWk⟩ :=
    exists_finrank_eq_of_le (V := ↥V') (S := S') (by rw [hS']; exact hS) hk
  refine ⟨W.map V'.subtype, ?_, Submodule.map_subtype_le V' W, ?_⟩
  · calc S = S'.map V'.subtype := by rw [Submodule.map_comap_subtype, inf_of_le_right hSV]
      _ ≤ W.map V'.subtype := Submodule.map_mono hS'W
  · rw [Submodule.finrank_map_subtype_eq, hWk]

end Extend

/-! ## 3. Case `r1:I1`: linear geometry, `k`-subspaces against points -/

section Linear

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The incidence set of the point `P` in case `r1:I1`: the `k`-subspaces containing `P`. -/
def linInc (k : ℕ) (P : Submodule K E) : Set (Submodule K E) :=
  {W | finrank K W = k ∧ P ≤ W}

/-- The incidence datum of case `r1:I1`. -/
def linIncidence (k : ℕ) : Incidence (Submodule K E) (Submodule K E) :=
  ⟨linInc k⟩

omit [FiniteDimensional K E] in
/-- Part (a) for `r1:I1`: a linear equivalence sends the incidence set of `P` to the
incidence set of its image. -/
theorem linInc_equivariant (k : ℕ) (a : E ≃ₗ[K] E) (P : Submodule K E) :
    (fun W : Submodule K E => W.map (a : E →ₗ[K] E)) '' linInc k P =
      linInc k (P.map (a : E →ₗ[K] E)) := by
  ext W
  constructor
  · rintro ⟨W', ⟨hW'k, hPW'⟩, rfl⟩
    exact ⟨by rw [LinearEquiv.finrank_map_eq a]; exact hW'k, Submodule.map_mono hPW'⟩
  · rintro ⟨hWk, hPW⟩
    refine ⟨W.map (a.symm : E →ₗ[K] E), ⟨?_, ?_⟩, ?_⟩
    · rw [LinearEquiv.finrank_map_eq a.symm]
      exact hWk
    · intro x hx
      rw [Submodule.mem_map_equiv]
      simpa using hPW (Submodule.mem_map_of_mem (f := (a : E →ₗ[K] E)) hx)
    · ext x
      simp [Submodule.mem_map_equiv]

/-- Part (b), nonempty: for `finrank P ≤ k ≤ finrank E` there is a `k`-subspace through `P`. -/
theorem linInc_nonempty (k : ℕ) (P : Submodule K E)
    (hP : finrank K P ≤ k) (hk : k ≤ finrank K E) : (linInc k P).Nonempty := by
  obtain ⟨W, hPW, hWk⟩ := exists_finrank_eq_of_le hP hk
  exact ⟨W, hWk, hPW⟩

/-- Part (b), proper: for `P ≠ ⊥` and `k < finrank E` the incidence set is not all of `Ω`. -/
theorem linInc_ne_univ (k : ℕ) (P : Submodule K E) (hP : P ≠ ⊥) (hk : k < finrank K E) :
    linInc k P ≠ Set.univ := by
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨f, hfp, -⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (R := K) (M := E) (p := ⊥) (x := p)
      (by simpa using hp0) inferInstance
  have hfne : f ≠ 0 := by
    intro h0
    exact hfp (by rw [h0]; rfl)
  have hker : finrank K (LinearMap.ker f) + 1 = finrank K E :=
    f.finrank_ker_add_one_of_ne_zero hfne
  have hkker : k ≤ finrank K ↥(LinearMap.ker f) := by omega
  obtain ⟨W, -, hWk⟩ :=
    exists_finrank_eq_of_le (V := ↥(LinearMap.ker f)) (S := ⊥) (by simp) hkker
  let W' : Submodule K E := W.map (LinearMap.ker f).subtype
  have hW'k : finrank K W' = k := by
    rw [Submodule.finrank_map_subtype_eq, hWk]
  have hpW' : p ∉ W' := by
    intro hmem
    have hker' : p ∈ LinearMap.ker f := Submodule.map_subtype_le (p := LinearMap.ker f) W hmem
    exact hfp (LinearMap.mem_ker.mp hker')
  have hnot : W' ∉ linInc k P := fun hmem => hpW' (hmem.2 hp)
  intro h
  exact hnot (by rw [h]; exact Set.mem_univ _)

/-- Part (c) for `r1:I1`: distinct points have distinct incidence sets, for
`1 ≤ k < finrank E`. -/
theorem linInc_injective (k : ℕ) (hk1 : 1 ≤ k) (hk : k < finrank K E)
    {P Q : Submodule K E} (hP : finrank K P = 1) (hQ : finrank K Q = 1) (hne : P ≠ Q) :
    linInc k P ≠ linInc k Q := by
  intro heq
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hQ
    exact Nat.zero_ne_one hQ
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  have hqP : q ∉ P := by
    intro hmem
    have h1 : Q = K ∙ q := eq_span_singleton_of_mem_of_finrank_eq_one hQ hq hq0
    have h2 : P = K ∙ q := eq_span_singleton_of_mem_of_finrank_eq_one hP hmem hq0
    exact hne (h2.trans h1.symm)
  obtain ⟨f, hfq, hfP⟩ := P.exists_dual_map_eq_bot_of_notMem hqP inferInstance
  have hPker : P ≤ LinearMap.ker f := by
    intro x hx
    have hfx : f x ∈ P.map f := Submodule.mem_map_of_mem hx
    rw [hfP] at hfx
    simpa using hfx
  have hfne : f ≠ 0 := by
    intro h0
    exact hfq (by rw [h0]; rfl)
  have hker : finrank K (LinearMap.ker f) + 1 = finrank K E :=
    f.finrank_ker_add_one_of_ne_zero hfne
  have hkker : k ≤ finrank K ↥(LinearMap.ker f) := by omega
  let S' : Submodule K ↥(LinearMap.ker f) :=
    Submodule.comap (LinearMap.ker f).subtype P
  have hfin : finrank K (S'.map (LinearMap.ker f).subtype) = finrank K S' :=
    Submodule.finrank_map_subtype_eq _ _
  rw [Submodule.map_comap_subtype, inf_of_le_right hPker] at hfin
  have hS'k : finrank K S' ≤ k := by rw [← hfin, hP]; exact hk1
  obtain ⟨W, hS'W, hWk⟩ :=
    exists_finrank_eq_of_le (V := ↥(LinearMap.ker f)) hS'k hkker
  let W' : Submodule K E := W.map (LinearMap.ker f).subtype
  have hW'k : finrank K W' = k := by
    rw [Submodule.finrank_map_subtype_eq, hWk]
  have hPleW' : P ≤ W' := by
    calc P = S'.map (LinearMap.ker f).subtype := by
          rw [Submodule.map_comap_subtype, inf_of_le_right hPker]
      _ ≤ W.map (LinearMap.ker f).subtype := Submodule.map_mono hS'W
  have hqW' : q ∉ W' := by
    intro hmem
    have hker' : q ∈ LinearMap.ker f := Submodule.map_subtype_le (p := LinearMap.ker f) W hmem
    exact hfq (LinearMap.mem_ker.mp hker')
  have hmem : W' ∈ linInc k P := ⟨hW'k, hPleW'⟩
  have hnot : W' ∉ linInc k Q := fun hh => hqW' (hh.2 hq)
  exact hnot (heq ▸ hmem)

end Linear

/-! ## 4. Case `r1:I2`: flags against points and hyperplanes -/

section Flag

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A flag of type `(k, d - k)`: a pair `Y ≤ Z` with `dim Y = k` and `dim Z = d - k`. -/
structure Flag (K : Type*) [Field K] (E : Type*) [AddCommGroup E] [Module K E] (k : ℕ) where
  /-- The `k`-subspace. -/
  Y : Submodule K E
  /-- The `(d - k)`-subspace containing `Y`. -/
  Z : Submodule K E
  /-- The flag condition. -/
  Y_le_Z : Y ≤ Z
  /-- The dimension of `Y`. -/
  finrank_Y : finrank K Y = k
  /-- The dimension of `Z`. -/
  finrank_Z : finrank K Z = finrank K E - k

/-- Point incidence for flags: the flags whose `Y` contains `P`. -/
def flagIncP (k : ℕ) (P : Submodule K E) : Set (Flag K E k) :=
  {fl | P ≤ fl.Y}

/-- Hyperplane incidence for flags: the flags whose `Z` lies in `H`. -/
def flagIncH (k : ℕ) (H : Submodule K E) : Set (Flag K E k) :=
  {fl | fl.Z ≤ H}

/-- Part (b) for the point incidences of flags. -/
theorem flagIncP_nonempty (k : ℕ) (P : Submodule K E) (hP : finrank K P ≤ k)
    (hk : k ≤ finrank K E - k) : (flagIncP k P).Nonempty := by
  have hkd : k ≤ finrank K E := le_trans hk (Nat.sub_le _ _)
  obtain ⟨Y, hPY, hYk⟩ := exists_finrank_eq_of_le hP hkd
  obtain ⟨Z, hYZ, hZk⟩ :=
    exists_finrank_eq_of_le (S := Y) (by rw [hYk]; exact hk) (Nat.sub_le _ _)
  exact ⟨⟨Y, Z, hYZ, hYk, hZk⟩, hPY⟩

/-- Part (b), proper, for the point incidences of flags. -/
theorem flagIncP_ne_univ (k : ℕ) (P : Submodule K E) (hP : P ≠ ⊥) (hk : k < finrank K E)
    (hkk : k ≤ finrank K E - k) : flagIncP k P ≠ Set.univ := by
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain ⟨f, hfp, -⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem (R := K) (M := E) (p := ⊥) (x := p)
      (by simpa using hp0) inferInstance
  have hfne : f ≠ 0 := by
    intro h0
    exact hfp (by rw [h0]; rfl)
  have hker : finrank K (LinearMap.ker f) + 1 = finrank K E :=
    f.finrank_ker_add_one_of_ne_zero hfne
  have hkker : k ≤ finrank K ↥(LinearMap.ker f) := by omega
  obtain ⟨Y, -, hYk⟩ :=
    exists_finrank_eq_of_le (V := ↥(LinearMap.ker f)) (S := ⊥) (by simp) hkker
  let Y' : Submodule K E := Y.map (LinearMap.ker f).subtype
  have hY'k : finrank K Y' = k := by
    rw [Submodule.finrank_map_subtype_eq, hYk]
  have hpY' : p ∉ Y' := by
    intro hmem
    have hker' : p ∈ LinearMap.ker f := Submodule.map_subtype_le (p := LinearMap.ker f) Y hmem
    exact hfp (LinearMap.mem_ker.mp hker')
  obtain ⟨Z, hY'Z, hZk⟩ :=
    exists_finrank_eq_of_le (S := Y') (by rw [hY'k]; exact hkk) (Nat.sub_le _ _)
  have hnot : (⟨Y', Z, hY'Z, hY'k, hZk⟩ : Flag K E k) ∉ flagIncP k P := fun hmem => hpY' (hmem hp)
  intro h
  exact hnot (by rw [h]; exact Set.mem_univ _)

/-- Part (c) for the point incidences of flags. -/
theorem flagIncP_injective (k : ℕ) (hk1 : 1 ≤ k) (hk : k < finrank K E)
    (hkk : k ≤ finrank K E - k) {P Q : Submodule K E} (hP : finrank K P = 1)
    (hQ : finrank K Q = 1) (hne : P ≠ Q) : flagIncP k P ≠ flagIncP k Q := by
  intro heq
  have hQne : Q ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hQ
    exact Nat.zero_ne_one hQ
  obtain ⟨q, hq, hq0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hQne
  have hqP : q ∉ P := by
    intro hmem
    have h1 : Q = K ∙ q := eq_span_singleton_of_mem_of_finrank_eq_one hQ hq hq0
    have h2 : P = K ∙ q := eq_span_singleton_of_mem_of_finrank_eq_one hP hmem hq0
    exact hne (h2.trans h1.symm)
  obtain ⟨f, hfq, hfP⟩ := P.exists_dual_map_eq_bot_of_notMem hqP inferInstance
  have hPker : P ≤ LinearMap.ker f := by
    intro x hx
    have hfx : f x ∈ P.map f := Submodule.mem_map_of_mem hx
    rw [hfP] at hfx
    simpa using hfx
  have hfne : f ≠ 0 := by
    intro h0
    exact hfq (by rw [h0]; rfl)
  have hker : finrank K (LinearMap.ker f) + 1 = finrank K E :=
    f.finrank_ker_add_one_of_ne_zero hfne
  have hkker : k ≤ finrank K ↥(LinearMap.ker f) := by omega
  obtain ⟨Y, hPY, hYker, hYk⟩ :=
    exists_finrank_eq_of_le_of_le (V' := LinearMap.ker f) hPker (by rw [hP]; exact hk1) hkker
  obtain ⟨Z, hYZ, hZk⟩ :=
    exists_finrank_eq_of_le (S := Y) (by rw [hYk]; exact hkk) (Nat.sub_le _ _)
  have hqY : q ∉ Y := by
    intro hmem
    exact hfq (LinearMap.mem_ker.mp (hYker hmem))
  have hmem : (⟨Y, Z, hYZ, hYk, hZk⟩ : Flag K E k) ∈ flagIncP k P := hPY
  have hnot : (⟨Y, Z, hYZ, hYk, hZk⟩ : Flag K E k) ∉ flagIncP k Q := fun hh => hqY (hh hq)
  exact hnot (heq ▸ hmem)

/-- Part (c) for the hyperplane incidences of flags. -/
theorem flagIncH_injective (k : ℕ) (hk1 : 1 ≤ k) (hkk : k ≤ finrank K E - k)
    {H1 H2 : Submodule K E} (hH1 : finrank K H1 = finrank K E - 1)
    (hH2 : finrank K H2 = finrank K E - 1) (hne : H1 ≠ H2) :
    flagIncH k H1 ≠ flagIncH k H2 := by
  intro heq
  have hle : ¬ H1 ≤ H2 := by
    intro h
    exact hne (Submodule.eq_of_le_of_finrank_eq h (by rw [hH2, hH1]))
  obtain ⟨r, hr1, hr2⟩ : ∃ r : E, r ∈ H1 ∧ r ∉ H2 := by
    by_contra h
    push Not at h
    exact hle h
  have hr0 : r ≠ 0 := fun h0 => hr2 (h0 ▸ H2.zero_mem)
  have hspan_le : Submodule.span K {r} ≤ H1 := Submodule.span_le.mpr (by simpa using hr1)
  have h1le : finrank K (Submodule.span K {r}) ≤ finrank K E - k := by
    rw [finrank_span_singleton hr0]
    omega
  obtain ⟨Z, hZ1, hZH1, hZk⟩ :=
    exists_finrank_eq_of_le_of_le (V' := H1) (S := Submodule.span K {r}) (k := finrank K E - k)
      hspan_le h1le (by rw [hH1]; omega)
  obtain ⟨Y, -, hYZ, hYk⟩ :=
    exists_finrank_eq_of_le_of_le (V' := Z) (S := ⊥) (k := k) (by simp) (by simp)
      (by rw [hZk]; exact hkk)
  have hrZ : r ∈ Z := hZ1 (Submodule.subset_span (Set.mem_singleton r))
  have hnotH2 : ¬ Z ≤ H2 := fun h => hr2 (h hrZ)
  have hmem : (⟨Y, Z, hYZ, hYk, hZk⟩ : Flag K E k) ∈ flagIncH k H1 := hZH1
  have hnot : (⟨Y, Z, hYZ, hYk, hZk⟩ : Flag K E k) ∉ flagIncH k H2 := hnotH2
  exact hnot (heq ▸ hmem)

/-- Part (c), mixed: the point incidence of a `1`-dimensional `P` differs from the
hyperplane incidence of a proper `H`, when `k + 1 ≤ d - k`. -/
theorem flagIncP_ne_flagIncH (k : ℕ) (hk1 : 1 ≤ k) (hkk : k + 1 ≤ finrank K E - k)
    {P H : Submodule K E} (hP : finrank K P = 1) (hH : H ≠ ⊤) :
    flagIncP k P ≠ flagIncH k H := by
  intro heq
  obtain ⟨r, hrH⟩ : ∃ r : E, r ∉ H := by
    by_contra h
    push Not at h
    exact hH (Submodule.eq_top_iff'.mpr h)
  have hr0 : r ≠ 0 := fun h0 => hrH (h0 ▸ H.zero_mem)
  have hkd : k ≤ finrank K E := by omega
  obtain ⟨Y, hPY, hYk⟩ := exists_finrank_eq_of_le (S := P) (k := k) (by rw [hP]; exact hk1) hkd
  have hYr : finrank K ↥(Y ⊔ Submodule.span K {r}) ≤ finrank K E - k := by
    have h := Submodule.finrank_add_le_finrank_add_finrank Y (Submodule.span K {r})
    rw [hYk, finrank_span_singleton hr0] at h
    omega
  obtain ⟨Z, hYZ, hZk⟩ :=
    exists_finrank_eq_of_le (S := Y ⊔ Submodule.span K {r}) hYr (Nat.sub_le _ _)
  have hYZ' : Y ≤ Z := le_trans le_sup_left hYZ
  have hrmem : r ∈ Y ⊔ Submodule.span K {r} :=
    (le_sup_right : Submodule.span K {r} ≤ Y ⊔ Submodule.span K {r})
      (Submodule.subset_span (Set.mem_singleton r))
  have hrZ : r ∈ Z := hYZ hrmem
  have hnotH : ¬ Z ≤ H := fun h => hrH (h hrZ)
  have hmem : (⟨Y, Z, hYZ', hYk, hZk⟩ : Flag K E k) ∈ flagIncP k P := hPY
  have hnot : (⟨Y, Z, hYZ', hYk, hZk⟩ : Flag K E k) ∉ flagIncH k H := hnotH
  exact hnot (heq ▸ hmem)

end Flag

/-! ## 5. Unitary cases `r1:I3`/`r1:I4`: totally isotropic subspaces -/

section Unitary

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {σ : K ≃+* K} {B : V → V → K}

/-- A subspace is totally isotropic for the form `B` when `B` vanishes on it. -/
def IsTotallyIsotropic (B : V → V → K) (W : Submodule K V) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, B x y = 0

theorem isTotallyIsotropic_apply {W : Submodule K V} (hW : IsTotallyIsotropic B W)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) : B x y = 0 :=
  hW x hx y hy

/-- A totally isotropic subspace is contained in its own orthogonal complement. -/
theorem le_orthoCompl_of_isTotallyIsotropic {W : Submodule K V}
    (hW : IsTotallyIsotropic B W) : W ≤ {y : V | ∀ x ∈ W, B x y = 0} :=
  fun y hy x hx => hW x hx y hy

/-- The orthogonal complement of `Q` under a Hermitian form. -/
def orthoCompl (hB : IsHermitianForm σ B) (Q : Submodule K V) : Submodule K V where
  carrier := {y | ∀ x ∈ Q, B x y = 0}
  zero_mem' := by
    intro x _
    have h := hB.2.1 (0 : K) x (0 : V)
    simpa using h
  add_mem' := by
    intro y z hy hz x hx
    rw [hB.1 x y z, hy x hx, hz x hx, add_zero]
  smul_mem' := by
    intro c y hy x hx
    rw [hB.2.1 c x y, hy x hx, mul_zero]

@[simp]
theorem mem_orthoCompl {hB : IsHermitianForm σ B} {Q : Submodule K V} {y : V} :
    y ∈ orthoCompl hB Q ↔ ∀ x ∈ Q, B x y = 0 :=
  Iff.rfl

/-- The orthogonal complement is order-reversing. -/
theorem orthoCompl_anti {hB : IsHermitianForm σ B} {Q R : Submodule K V} (h : Q ≤ R) :
    orthoCompl hB R ≤ orthoCompl hB Q :=
  fun _ hy x hx => hy x (h hx)

/-- Every subspace is contained in its double orthogonal complement. -/
theorem le_orthoCompl_orthoCompl {hB : IsHermitianForm σ B} (Q : Submodule K V) :
    Q ≤ orthoCompl hB (orthoCompl hB Q) := by
  intro x hx y hy
  have h : B x y = 0 := hy x hx
  rw [hB.2.2.1 y x, h, map_zero]

/-- `B 0 0 = 0`. -/
theorem hermitian_zero_zero {hB : IsHermitianForm σ B} : B 0 0 = 0 := by
  have h := hB.2.1 (0 : K) (0 : V) (0 : V)
  simpa using h

/-- A non-isotropic line meets its orthogonal complement trivially. -/
theorem inf_orthoCompl_eq_bot {hB : IsHermitianForm σ B} {x : V} (hx : B x x ≠ 0) :
    (K ∙ x) ⊓ orthoCompl hB (K ∙ x) = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [Submodule.mem_inf, mem_orthoCompl] at hy
  obtain ⟨hyQ, hyO⟩ := hy
  rw [Submodule.mem_span_singleton] at hyQ
  obtain ⟨a, rfl⟩ := hyQ
  have h := hyO x (Submodule.mem_span_singleton_self x)
  rw [hB.2.1] at h
  have ha : a = 0 := (mul_eq_zero.mp h).resolve_right hx
  simp [ha]

/-- A non-isotropic line together with its orthogonal complement spans the space. -/
theorem sup_orthoCompl_eq_top {hB : IsHermitianForm σ B} {x : V} (hx : B x x ≠ 0) :
    (K ∙ x) ⊔ orthoCompl hB (K ∙ x) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hw : y - (B x y / B x x) • x ∈ orthoCompl hB (K ∙ x) := by
    rw [mem_orthoCompl]
    intro q hq
    rw [Submodule.mem_span_singleton] at hq
    obtain ⟨a, rfl⟩ := hq
    rw [hermitian_smul_left hB]
    have hxw : B x (y - (B x y / B x x) • x) = 0 := by
      rw [hermitian_sub_right hB, hB.2.1, div_mul_cancel₀ _ hx, sub_self]
    rw [hxw, mul_zero]
  have hy : y = (B x y / B x x) • x + (y - (B x y / B x x) • x) := by abel
  rw [hy]
  exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)) hw

/-- The orthogonal complement of a non-isotropic line is a hyperplane. -/
theorem finrank_orthoCompl_eq {hB : IsHermitianForm σ B} {x : V} (hx : B x x ≠ 0) :
    finrank K (orthoCompl hB (K ∙ x)) = finrank K V - 1 := by
  have hx0 : x ≠ 0 := fun h => hx (by rw [h]; exact hermitian_zero_zero (hB := hB))
  have hsup := sup_orthoCompl_eq_top (hB := hB) hx
  have hinf := inf_orthoCompl_eq_bot (hB := hB) hx
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ x) (orthoCompl hB (K ∙ x))
  rw [hsup, hinf, finrank_top, finrank_bot, finrank_span_singleton hx0] at h
  omega

/-- Incidence sets of totally isotropic `k`-spaces through `Q` (cases `r1:I3`). -/
def uniIsoInc (B : V → V → K) (k : ℕ) (Q : Submodule K V) : Set (Submodule K V) :=
  {W | IsTotallyIsotropic B W ∧ Q ≤ W ∧ finrank K W = k}

/-- Non-degenerate `k`-spaces through `Q` (cases `r1:I4`). -/
def uniNondegInc (k : ℕ) (Q : Submodule K V) : Set (Submodule K V) :=
  {W | Q ≤ W ∧ finrank K W = k}

/-- Non-orthogonality separates totally isotropic incidence sets: if `x ∈ Q₁`, `y ∈ Q₂`
and `B x y ≠ 0`, no totally isotropic space contains both, so the two incidence sets are
disjoint. -/
theorem uniIsoInc_inter_eq_empty {k : ℕ} {Q₁ Q₂ : Submodule K V} {x y : V}
    (hx : x ∈ Q₁) (hy : y ∈ Q₂) (hxy : B x y ≠ 0) :
    uniIsoInc B k Q₁ ∩ uniIsoInc B k Q₂ = ∅ := by
  ext W
  constructor
  · intro hW
    rw [Set.mem_inter_iff] at hW
    exact hxy (hW.1.1 x (hW.1.2.1 hx) y (hW.2.2.1 hy))
  · intro h
    exact h.elim

/-- A set disjoint from a nonempty set is different from it. -/
theorem ne_of_inter_eq_empty_of_nonempty {α : Type*} {A C : Set α}
    (h : A ∩ C = ∅) (hA : A.Nonempty) : A ≠ C := by
  intro heq
  obtain ⟨x, hx⟩ := hA
  have hxC : x ∈ C := heq ▸ hx
  have hx' : x ∈ A ∩ C := ⟨hx, hxC⟩
  rw [h] at hx'
  exact hx'

/-- In `r1:I3` with `k = 1` the incidence set of a totally isotropic point `Q` is the
singleton `{Q}`. -/
theorem uniIsoInc_one_eq {Q W : Submodule K V} (hQ : finrank K Q = 1)
    (h : W ∈ uniIsoInc B 1 Q) : W = Q := by
  obtain ⟨-, hQW, hW1⟩ := h
  exact (Submodule.eq_of_le_of_finrank_eq hQW (by rw [hW1, hQ])).symm

/-- In `r1:I3` with `k = 1` the incidence sets of distinct isotropic points are distinct. -/
theorem uniIsoInc_one_injective {Q₁ Q₂ : Submodule K V} (hIso : IsTotallyIsotropic B Q₁)
    (hQ₁ : finrank K Q₁ = 1) (hQ₂ : finrank K Q₂ = 1) (hne : Q₁ ≠ Q₂) :
    uniIsoInc B 1 Q₁ ≠ uniIsoInc B 1 Q₂ := by
  intro heq
  have hmem : Q₁ ∈ uniIsoInc B 1 Q₁ := ⟨hIso, le_rfl, hQ₁⟩
  have hmem₂ : Q₁ ∈ uniIsoInc B 1 Q₂ := heq ▸ hmem
  obtain ⟨-, hQ₂Q₁, -⟩ := hmem₂
  exact hne (Submodule.eq_of_le_of_finrank_eq hQ₂Q₁ (by rw [hQ₁, hQ₂])).symm

end Unitary

end GaloisGroups.E2E.Primitive.PaperCore.LeviMellin

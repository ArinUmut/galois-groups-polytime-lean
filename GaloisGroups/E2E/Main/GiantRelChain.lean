import Mathlib
import GaloisGroups.E2E.Main.GiantRelProg
import GaloisGroups.E2E.Main.GiantRelField
import GaloisGroups.E2E.TowersField.SqTestNF

/-!
# The relative giant test: correctness of the stabilizer chain

`ChainInv K0 g0 s α K g` describes a state of the chain started at `(K0, g0)`: `α_0, …, α_{s-1}` are
distinct roots of `f = g0` over `K0`, `K = K0(α_0, …, α_{s-1})` and `g` is the cofactor of
`∏ (X - α_i)` in `g0`. `chainTest_claim` shows that `chainTest stage k K g` answers `true` iff the
cofactors at the next `k` levels are irreducible over their fields, for a path `α'` extending `α`
(the roots chosen by `stage`).
-/

namespace GaloisGroups.E2E

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E.Core

/-! ### Fields -/

theorem adjoin_step (F A : IntermediateField ℚ ℂ) (S : Set ℂ)
    (hA : A = (adjoin F S).restrictScalars ℚ) (a : ℂ) :
    (adjoin A ({a} : Set ℂ)).restrictScalars ℚ = (adjoin F (insert a S)).restrictScalars ℚ := by
  subst hA
  rw [restrictScalars_adjoin, restrictScalars_adjoin, restrictScalars_adjoin,
    ← restrictScalars_adjoin ℚ (adjoin ℚ ((F : Set ℂ) ∪ S)) ({a} : Set ℂ), adjoin_adjoin_left]
  rw [show ((F : Set ℂ) ∪ S ∪ {a}) = (F : Set ℂ) ∪ insert a S from by
    ext z
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto]

/-! ### The states of the chain -/

section State

variable (K0 : NFData) (g0 : NFPoly)

/-- The invariant of a state of the chain. -/
structure ChainInv (s : ℕ) (α : ℕ → rootField (g0.toK K0) ℂ) (K : NFData) (g : NFPoly) : Prop where
  valid : K.Valid
  roots : ∀ i < s, ((α i : rootField (g0.toK K0) ℂ) : ℂ) ∈ (g0.toK K0).rootSet ℂ
  inj : ∀ i < s, ∀ j < s, α i = α j → i = j
  field : K.field = (adjoin K0.field
    ((fun i => ((α i : rootField (g0.toK K0) ℂ) : ℂ)) '' Set.Iio s)).restrictScalars ℚ
  prod : NFPoly.toC K g * ∏ i ∈ Finset.range s, (X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ)) =
    NFPoly.toC K0 g0

/-- The test at level `t` for the path `β`: the cofactor over `F(β_0, …, β_{t-1})` is irreducible. -/
def ChainQ' {F : IntermediateField ℚ ℂ} (f : F[X]) {t : ℕ} (γ : Fin t → rootField f ℂ) : Prop :=
  ∃ p : (adjoinFamily F γ)[X], Irreducible p ∧
    p.map (algebraMap (adjoinFamily F γ) (rootField f ℂ)) =
      ∏ x ∈ restRoots F f γ, (X - C (x : rootField f ℂ))

/-- The test at level `t` for the path `β`. -/
def ChainQ {F : IntermediateField ℚ ℂ} (f : F[X]) (t : ℕ) (β : ℕ → rootField f ℂ) : Prop :=
  ChainQ' f (fun i : Fin t => β i)

theorem chainQ_congr {F : IntermediateField ℚ ℂ} (f : F[X]) (t : ℕ) {β β' : ℕ → rootField f ℂ}
    (h : ∀ i < t, β i = β' i) : ChainQ f t β ↔ ChainQ f t β' := by
  have : (fun i : Fin t => β i) = fun i : Fin t => β' i := funext fun i => h i i.2
  unfold ChainQ
  rw [this]

variable {K0 g0}

theorem toC_toK_natDegree (K : NFData) (g : NFPoly) : (NFPoly.toC K g).natDegree = (g.toK K).natDegree := by
  rw [← NFPoly.map_toK]
  exact Polynomial.natDegree_map_eq_of_injective (algebraMap K.field ℂ).injective _

theorem ChainInv.toC_monic (hmon : (g0.toK K0).Monic) {s : ℕ} {α : ℕ → rootField (g0.toK K0) ℂ}
    {K : NFData} {g : NFPoly} (h : ChainInv K0 g0 s α K g) : (NFPoly.toC K g).Monic := by
  have h0 : (NFPoly.toC K0 g0).Monic := by
    rw [← NFPoly.map_toK]; exact hmon.map _
  have hq : (∏ i ∈ Finset.range s, (X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ))).Monic :=
    monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  rw [← h.prod] at h0
  exact Monic.of_mul_monic_right hq h0

theorem ChainInv.toK_monic (hmon : (g0.toK K0).Monic) {s : ℕ} {α : ℕ → rootField (g0.toK K0) ℂ}
    {K : NFData} {g : NFPoly} (h : ChainInv K0 g0 s α K g) : (g.toK K).Monic := by
  refine Polynomial.monic_of_injective (algebraMap K.field ℂ).injective ?_
  rw [NFPoly.map_toK]
  exact h.toC_monic hmon

theorem ChainInv.natDegree (hmon : (g0.toK K0).Monic) {s : ℕ} {α : ℕ → rootField (g0.toK K0) ℂ}
    {K : NFData} {g : NFPoly} (h : ChainInv K0 g0 s α K g) :
    (g.toK K).natDegree + s = (g0.toK K0).natDegree := by
  have h0 : (NFPoly.toC K0 g0).natDegree = (g0.toK K0).natDegree := toC_toK_natDegree K0 g0
  have hq : ∀ i ∈ Finset.range s, (X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ)).Monic :=
    fun i _ => monic_X_sub_C _
  have hdeg := congrArg Polynomial.natDegree h.prod
  rw [Polynomial.natDegree_mul (h.toC_monic hmon).ne_zero
    (monic_prod_of_monic _ _ hq).ne_zero, natDegree_prod_of_monic _ _ hq, h0] at hdeg
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at hdeg
  rw [← toC_toK_natDegree K g]
  exact hdeg

end State

/-- The factor list of a monic polynomial has length one iff the polynomial is irreducible. -/
theorem length_ansFactorNF_eq_one_iff {O : GOracle} (hO : Level0Spec O) {K : NFData} {g : NFPoly}
    (hK : K.Valid) (hmon : (g.toK K).Monic) :
    (ansFactorNF O K g).length = 1 ↔ Irreducible (g.toK K) := by
  obtain ⟨hfac, hprod⟩ := hO.nfFactor K g hK hmon
  constructor
  · intro hlen
    obtain ⟨h, hh⟩ := List.length_eq_one_iff.1 hlen
    rw [hh] at hfac hprod
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hprod
    rw [← hprod]
    exact (hfac h (by simp)).2
  · intro hirr
    have := TowersField.length_eq_one_of_prod_irreducible
      (l := (ansFactorNF O K g).map (NFPoly.toK K))
      (by simpa using fun h hh => hfac h hh) (by rw [hprod]; exact hirr)
    simpa using this

/-! ### The claim -/

section Claim

variable {stage : RootStageProg} {O : GOracle}

theorem aeval_toK (K : NFData) (g : NFPoly) (x : ℂ) :
    aeval x (g.toK K) = eval x (NFPoly.toC K g) := by
  rw [aeval_def, eval₂_eq_eval_map, NFPoly.map_toK]

theorem chainTest_claim (hS : IsRootStageAlg stage) (hO : Level0Spec O) {K0 : NFData} {g0 : NFPoly}
    (hmon : (g0.toK K0).Monic) (hsep : (g0.toK K0).Separable) :
    ∀ (k s : ℕ), s + k < (g0.toK K0).natDegree →
      ∀ (α : ℕ → rootField (g0.toK K0) ℂ) (K : NFData) (g : NFPoly), ChainInv K0 g0 s α K g →
        ∃ α' : ℕ → rootField (g0.toK K0) ℂ, (∀ i < s, α' i = α i) ∧
          (∀ i < s + k, ((α' i : rootField (g0.toK K0) ℂ) : ℂ) ∈ (g0.toK K0).rootSet ℂ) ∧
          (∀ i < s + k, ∀ j < s + k, α' i = α' j → i = j) ∧
          ((chainTest stage k K g).run O = true ↔ ∀ j < k, ChainQ (g0.toK K0) (s + j) α') := by
  intro k
  induction k with
  | zero =>
    intro s _ α K g h
    exact ⟨α, fun _ _ => rfl, h.roots, h.inj, by simp [chainTest]⟩
  | succ k ih =>
    intro s hs α K g h
    have hKmon := h.toK_monic hmon
    have hdeg := h.natDegree hmon
    have hpos : 0 < (g.toK K).natDegree := by omega
    obtain ⟨hfac, hprod⟩ := hO.nfFactor K g h.valid hKmon
    have hne : ansFactorNF O K g ≠ [] := by
      intro hnil
      rw [hnil] at hprod
      simp only [List.map_nil, List.prod_nil] at hprod
      rw [← hprod] at hpos
      simp at hpos
    obtain ⟨hh, tl, hl⟩ : ∃ hh tl, ansFactorNF O K g = hh :: tl := List.exists_cons_of_ne_nil hne
    have hhead : (ansFactorNF O K g).headD [] = hh := by rw [hl]; rfl
    have hhmem : hh ∈ ansFactorNF O K g := by rw [hl]; simp
    have hhspec := hfac hh hhmem
    have hdvd : hh.toK K ∣ g.toK K := by
      rw [← hprod]; exact List.dvd_prod (List.mem_map.2 ⟨hh, hhmem, rfl⟩)
    obtain ⟨hvalid', α_s, hαs, hfield', hprod'⟩ :=
      (hS O hO).1 K g hh h.valid hKmon hhspec.1 hhspec.2 hdvd
    have hrun := run_chainTest_succ stage O k K g
    rw [hhead] at hrun
    generalize hp : (stage K g hh).run O = p at hvalid' hfield' hprod' hrun
    -- `α_s` is a root of `f`
    have hαs_root : α_s ∈ (g0.toK K0).rootSet ℂ := by
      rw [mem_rootSet]
      refine ⟨hmon.ne_zero, ?_⟩
      have h1 : aeval α_s (hh.toK K) = 0 := (mem_rootSet.1 hαs).2
      have h2 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd h1
      rw [aeval_toK] at h2
      have h3 := congrArg (eval α_s) h.prod
      rw [eval_mul, h2, zero_mul] at h3
      rw [aeval_toK]
      exact h3.symm
    have hnot : ∀ j < s, ((α j : rootField (g0.toK K0) ℂ) : ℂ) ≠ α_s := by
      intro j hj heq
      have hsq := (hsep.map : ((g0.toK K0).map (algebraMap K0.field ℂ)).Separable).squarefree
      have hdvd2 : (X - C α_s) * (X - C α_s) ∣ (g0.toK K0).map (algebraMap K0.field ℂ) := by
        rw [NFPoly.map_toK, ← h.prod, ← hprod']
        have h1 : (X - C ((α j : rootField (g0.toK K0) ℂ) : ℂ)) ∣
            ∏ i ∈ Finset.range s, (X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ)) :=
          Finset.dvd_prod_of_mem _ (Finset.mem_range.2 hj)
        rw [heq] at h1
        exact (mul_dvd_mul_left (X - C α_s) h1).trans (Dvd.intro_left (NFPoly.toC p.1 p.2) (by ring))
      exact Polynomial.not_isUnit_X_sub_C α_s (hsq _ hdvd2)
    set αs' : rootField (g0.toK K0) ℂ := ⟨α_s, mem_rootField _ ℂ hαs_root⟩ with hαs'
    set α_new : ℕ → rootField (g0.toK K0) ℂ := Function.update α s αs' with hαnew
    have hnew_lt : ∀ i < s, α_new i = α i := fun i hi =>
      Function.update_of_ne (by omega) _ _
    have hnew_s : α_new s = αs' := Function.update_self _ _ _
    have hset : (fun i => ((α_new i : rootField (g0.toK K0) ℂ) : ℂ)) '' Set.Iio (s + 1) =
        insert α_s ((fun i => ((α i : rootField (g0.toK K0) ℂ) : ℂ)) '' Set.Iio s) := by
      ext z
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact Or.inr ⟨i, hi, by rw [hnew_lt i hi]⟩
        · exact Or.inl (by rw [hnew_s])
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨s, by omega, by rw [hnew_s]⟩
        · exact ⟨i, by omega, by rw [hnew_lt i hi]⟩
    have hinv' : ChainInv K0 g0 (s + 1) α_new p.1 p.2 := by
      refine ⟨hvalid', ?_, ?_, ?_, ?_⟩
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · rw [hnew_lt i hi]; exact h.roots i hi
        · rw [hnew_s]; exact hαs_root
      · intro i hi j hj hij
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl <;>
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · rw [hnew_lt i hi, hnew_lt j hj] at hij
          exact h.inj i hi j hj hij
        · rw [hnew_lt i hi, hnew_s] at hij
          exact absurd (congrArg Subtype.val hij) (hnot i hi)
        · rw [hnew_lt j hj, hnew_s] at hij
          exact absurd (congrArg Subtype.val hij.symm) (hnot j hj)
        · rfl
      · rw [hfield', adjoin_step K0.field K.field _ h.field α_s, hset]
      · rw [Finset.prod_range_succ, Finset.prod_congr rfl (fun i hi => by
          rw [hnew_lt i (Finset.mem_range.1 hi)]), hnew_s]
        calc NFPoly.toC p.1 p.2 * ((∏ i ∈ Finset.range s,
              (X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ))) * (X - C α_s))
            = (NFPoly.toC p.1 p.2 * (X - C α_s)) * ∏ i ∈ Finset.range s,
                (X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ)) := by ring
          _ = NFPoly.toC K g * ∏ i ∈ Finset.range s,
                (X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ)) := by rw [hprod']
          _ = NFPoly.toC K0 g0 := h.prod
    obtain ⟨α', hα'1, hα'2, hα'3, hα'4⟩ := ih (s + 1) (by omega) α_new p.1 p.2 hinv'
    have hQ : Irreducible (g.toK K) ↔ ChainQ (g0.toK K0) s α := by
      have hr : (Set.range fun i : Fin s => ((α i : rootField (g0.toK K0) ℂ) : ℂ)) =
          (fun i => ((α i : rootField (g0.toK K0) ℂ) : ℂ)) '' Set.Iio s := by
        ext z
        simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
        constructor
        · rintro ⟨i, rfl⟩
          exact ⟨i, i.2, rfl⟩
        · rintro ⟨i, hi, rfl⟩
          exact ⟨⟨i, hi⟩, rfl⟩
      refine irreducible_iff_restProd (g0.toK K0) hmon hsep (fun i : Fin s => α i)
        (fun i => h.roots i i.2) (fun i j hij => Fin.ext (h.inj i i.2 j j.2 hij)) K.field
        (by rw [hr]; exact h.field) (g.toK K) ?_
      rw [NFPoly.map_toK, NFPoly.map_toK, ← h.prod,
        Fin.prod_univ_eq_prod_range (fun i => X - C ((α i : rootField (g0.toK K0) ℂ) : ℂ)) s]
    have hQ' : ChainQ (g0.toK K0) s α ↔ ChainQ (g0.toK K0) s α' :=
      chainQ_congr _ s fun i hi => by rw [hα'1 i (by omega), hnew_lt i hi]
    refine ⟨α', fun i hi => ?_, fun i hi => hα'2 i (by omega),
      fun i hi j hj => hα'3 i (by omega) j (by omega), ?_⟩
    · rw [hα'1 i (by omega), hnew_lt i hi]
    · rw [hrun, Bool.and_eq_true, decide_eq_true_eq,
        length_ansFactorNF_eq_one_iff hO h.valid hKmon, hα'4, hQ, hQ']
      constructor
      · rintro ⟨h0, hall⟩ j hj
        cases j with
        | zero => exact h0
        | succ j =>
          have := hall j (by omega)
          rwa [show s + 1 + j = s + (j + 1) by omega] at this
      · intro hall
        refine ⟨hall 0 (by omega), fun j hj => ?_⟩
        have := hall (j + 1) (by omega)
        rwa [show s + (j + 1) = s + 1 + j by omega] at this

end Claim

end GaloisGroups.E2E
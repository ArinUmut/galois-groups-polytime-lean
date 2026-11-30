import Mathlib
import GaloisGroups.E2E.Main.TheoremAProg
import GaloisGroups.E2E.Core.TransCost

/-!
# Theorem A4

The steps of the proof of Theorem A4 in §4, on monic `f` with Pan's labels `a`:

1. `2`-transitivity (`Core.transP f a 2`, Lemma 2.3); if `G` is not `2`-transitive, stop;
2. Landau with `b = n⁴`;
3. `n ≤ 3481`: Landau with `b = n!`;
4. Theorem A3 (`algA3`, which includes the giant test);
5.–6. the recognition and the twisted branch (Propositions 4.5, 4.8, 4.9): the program `outer c`
   of the contract `IsOuterAlgA4`, on the groups with `Prop45Hyp`.

`IsOuterAlgA4` is the interface's `IsOuterAlg` with two more clauses that `TheoremA4Clauses` needs:
some labelling is compatible with the returned residue labels, and `p₀` is bounded by a polynomial
in the input size. Without the first, `∀ ℓ', out.LabelsOK ℓ' → …` holds vacuously for residue labels
compatible with no labelling.

* `algA4With_correct`: **`IsTheoremA4Alg (algA4With outer)`** from `IsOuterAlgA4 outer`.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv MulAction GaloisGroups.E2E.Core

/-- The clauses of the twisted branch (Proposition 4.9) for one program, as `TheoremA4Clauses` uses
them: `OuterClauses` with a compatible labelling and the bound on `p₀`. -/
def OuterClausesA4 (δ : ℝ) (prog : OuterProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (QRH δ → AnalyticLiterature → Literature → ∀ f a ℓ, GoodInput f a ℓ → Prop45Hyp f ℓ →
      ∃ out, (prog f a).run O = some out ∧ (∃ ℓ' : Labelling f, out.LabelsOK ℓ') ∧
        ∀ ℓ' : Labelling f, out.LabelsOK ℓ' → genGroup out.gens = GalLab f ℓ') ∧
    (AnsSizeBound O → ∃ K : ℕ, (∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K) ∧
      ∀ f a out, (prog f a).run O = some out → out.p₀ ≤ K * (inSize f a + 2) ^ K)

/-- **The twisted branch of Theorem A4** for the family `prog c`. -/
def IsOuterAlgA4 (prog : ℕ → OuterProg) : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∃ c : ℕ, OuterClausesA4 δ (prog c)

theorem isOuterAlg_of_A4 {prog : ℕ → OuterProg} (h : IsOuterAlgA4 prog) : IsOuterAlg prog := by
  intro δ hδ hδ'
  obtain ⟨c, hc⟩ := h δ hδ hδ'
  refine ⟨c, fun O hO => ⟨fun hQ hA hL f a ℓ hg hP => ?_, fun hA => ?_⟩⟩
  · obtain ⟨out, hrun, -, hall⟩ := (hc O hO).1 hQ hA hL f a ℓ hg hP
    exact ⟨out, hrun, hall⟩
  · obtain ⟨K, hK, -⟩ := (hc O hO).2 hA
    exact ⟨K, hK⟩

/-- **The algorithm of Theorem A4**, with the twisted branch `outer` and the index `c` of its
family.

Uncharged local steps: `sepPrec f`, the comparisons `n < 2` and `n ≤ 3481`, the bounds `n⁴` and
`n!`, the matches on the answers, and those of the subroutines. -/
def algA4With (outer : ℕ → OuterProg) (c : ℕ) : TheoremA4Prog := fun f => do
  let a ← Core.approxP f (sepPrec f)
  if f.natDegree < 2 then do
    let o ← Core.landauLabP f a f.natDegree.factorial
    pure ⟨a, true, o.getD [], none⟩
  else do
    let t2 ← Core.transP f a 2
    if t2 then do
      let o4 ← Core.landauLabP f a (f.natDegree ^ 4)
      match o4 with
      | some els => pure ⟨a, true, els, none⟩
      | none =>
        if f.natDegree ≤ 3481 then do
          let o ← Core.landauLabP f a f.natDegree.factorial
          pure ⟨a, true, o.getD [], none⟩
        else do
          let o3 ← algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a
          match o3 with
          | some gens => pure ⟨a, true, gens, none⟩
          | none => do
            let oo ← outer c f a
            match oo with
            | some out => pure ⟨a, true, out.gens, some out⟩
            | none => pure ⟨a, true, [], none⟩
    else pure ⟨a, false, [], none⟩

theorem isMultiplyPretransitive_of_card_lt {G X : Type*} [Group G] [MulAction G X] [Fintype X]
    {k : ℕ} (h : Fintype.card X < k) : IsMultiplyPretransitive G X k := by
  haveI : IsEmpty (Fin k ↪ X) := Function.Embedding.isEmpty_of_card_lt (by simpa using h)
  exact ⟨fun x _ => isEmptyElim x⟩

section Correct

variable {O : GOracle}

/-- The run of `algA4With` on monic irreducible `f`: the output clauses of `TheoremA4Clauses`. -/
theorem algA4With_correct_run {outer : ℕ → OuterProg} {c : ℕ} {δ : ℝ}
    (houter : OuterClausesA4 δ (outer c)) (hO : Level0Spec O) (hQ : QRH δ)
    (hAn : AnalyticLiterature) (hLit : Literature) (f : ℤ[X]) (hf : InputOK f) (hm : f.Monic) :
    (((algA4With outer c f).run O).twoTransitive = true ↔ IsKTransitiveGal f 2) ∧
      (IsKTransitiveGal f 2 →
        (((algA4With outer c f).run O).residue = none → ∃ ℓ : Labelling f,
          LabelledBy (fQ f) ((algA4With outer c f).run O).approx ℓ ∧
          genGroup ((algA4With outer c f).run O).gens = GalLab f ℓ) ∧
        ∀ out, ((algA4With outer c f).run O).residue = some out →
          out.gens = ((algA4With outer c f).run O).gens ∧ (∃ ℓ : Labelling f, out.LabelsOK ℓ) ∧
          ∀ ℓ : Labelling f, out.LabelsOK ℓ → genGroup out.gens = GalLab f ℓ) := by
  have hsep : (fQ f).Separable := (irreducible_map_rat hm.isPrimitive hf.1).separable
  obtain ⟨ℓ, hlab⟩ := exists_labelledBy_pan hO hm hsep
  set a := ansRoots O f (sepPrec f)
  have hg : GoodInput f a ℓ := ⟨hm, hf.1, hlab⟩
  set n := f.natDegree
  have hrunA : (Core.approxP f (sepPrec f)).run O = a := rfl
  simp only [algA4With, Prog.run_bind, hrunA]
  by_cases hn2 : n < 2
  · -- `n = 1`
    rw [if_pos hn2]
    have h2 : IsKTransitiveGal f 2 := by
      rw [isKTransitiveGal_iff ℓ]
      exact isMultiplyPretransitive_of_card_lt (by rw [Fintype.card_fin]; omega)
    obtain ⟨els, hrun, hgen, -⟩ := landau_some hO hg (Nat.factorial_pos _) (card_galLab_le_factorial ℓ)
    simp only [Prog.run_bind, Prog.run_pure', hrun, Option.getD_some]
    exact ⟨by simpa using h2, fun _ => ⟨fun _ => ⟨ℓ, hlab, hgen⟩, fun out h => by simp at h⟩⟩
  · rw [if_neg hn2]
    have ht2 := Core.transP_spec hO hg (t := 2) (by omega)
    have h2iff : (Core.transP f a 2).run O = true ↔ IsKTransitiveGal f 2 := by
      rw [ht2, isKTransitiveGal_iff ℓ]
    by_cases h2 : IsKTransitiveGal f 2
    · have ht : (Core.transP f a 2).run O = true := h2iff.2 h2
      simp only [Prog.run_bind, ht, if_true]
      have hb4 : 1 ≤ n ^ 4 := Nat.one_le_pow _ _ (by omega)
      by_cases hle4 : Nat.card (GalLab f ℓ) ≤ n ^ 4
      · obtain ⟨els, hr4, hgen, -⟩ := landau_some hO hg hb4 hle4
        rw [hr4]
        simp only [Prog.run_pure']
        exact ⟨by simpa using h2, fun _ => ⟨fun _ => ⟨ℓ, hlab, hgen⟩, fun out h => by simp at h⟩⟩
      · rw [landau_none hO hg hb4 (lt_of_not_ge hle4)]
        simp only
        split_ifs with h3481
        · obtain ⟨els, hrun, hgen, -⟩ := landau_some hO hg (Nat.factorial_pos _)
            (card_galLab_le_factorial ℓ)
          simp only [Prog.run_bind, Prog.run_pure', hrun, Option.getD_some]
          exact ⟨by simpa using h2, fun _ => ⟨fun _ => ⟨ℓ, hlab, hgen⟩, fun out h => by simp at h⟩⟩
        · have hA3 := algA3_isA3BranchAlg Core.stabOrbP_isStabOrbitsAlg
            Core.tupleOrbP_isResolventTupleOrbitsAlg Core.giantP_isGiantTestAlg
            Core.landauLabP_isLandauLabAlg (heringEven_of_literature hLit)
          obtain ⟨hyes, hno⟩ := (hA3 O hO).1 hLit f a ℓ hg
          simp only [Prog.run_bind]
          by_cases h3 : IsKTransitiveGal f 3
          · obtain ⟨gens, hrun3, hgen⟩ := hyes h3
            rw [hrun3]
            simp only [Prog.run_pure']
            exact ⟨by simpa using h2, fun _ => ⟨fun _ => ⟨ℓ, hlab, hgen⟩, fun out h => by simp at h⟩⟩
          · rw [hno h3]
            have hP : Prop45Hyp f ℓ := ⟨h2, h3, by omega, lt_of_not_ge hle4⟩
            obtain ⟨out, hrun, hex, hall⟩ := (houter O hO).1 hQ hAn hLit f a ℓ hg hP
            simp only [Prog.run_bind]
            rw [hrun]
            simp only [Prog.run_pure']
            refine ⟨by simpa using h2, fun _ => ⟨fun h => by simp at h, fun out' h => ?_⟩⟩
            simp only [Option.some.injEq] at h
            subst h
            exact ⟨rfl, hex, hall⟩
    · have ht : (Core.transP f a 2).run O = false := by
        cases h : (Core.transP f a 2).run O
        · rfl
        · exact absurd (h2iff.1 h) h2
      simp only [Prog.run_bind, ht, Bool.false_eq_true, if_false, Prog.run_pure']
      exact ⟨by simpa using h2, fun h => absurd h h2⟩

end Correct

/-! ### Cost -/

section Cost

variable {O : GOracle}

/-- The cost of `algA4With` is at most the costs of all its calls. -/
theorem cost_algA4With_le (outer : ℕ → OuterProg) (c : ℕ) (f : ℤ[X]) :
    (algA4With outer c f).cost O ≤ (Core.approxP f (sepPrec f)).cost O +
      ((Core.landauLabP f ((Core.approxP f (sepPrec f)).run O) f.natDegree.factorial).cost O +
      ((Core.transP f ((Core.approxP f (sepPrec f)).run O) 2).cost O +
      ((Core.landauLabP f ((Core.approxP f (sepPrec f)).run O) (f.natDegree ^ 4)).cost O +
      ((algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f
          ((Core.approxP f (sepPrec f)).run O)).cost O +
      (outer c f ((Core.approxP f (sepPrec f)).run O)).cost O)))) := by
  simp only [algA4With, Prog.cost_bind]
  repeat' (first | split | simp only [Prog.cost_bind, Prog.cost_pure', add_zero])
  all_goals omega

/-- The residue output of `algA4With` comes from the twisted branch. -/
theorem residue_algA4With {outer : ℕ → OuterProg} {c : ℕ} {f : ℤ[X]} {out : OuterOut f.natDegree}
    (h : ((algA4With outer c f).run O).residue = some out) :
    (outer c f ((Core.approxP f (sepPrec f)).run O)).run O = some out := by
  simp only [algA4With, Prog.run_bind] at h
  repeat' (first | split at h | simp only [Prog.run_bind, Prog.run_pure'] at h)
  all_goals first
    | (simp at h; done)
    | (simp only [Option.some.injEq] at h; subst h; assumption)

/-- **Cost of `algA4With`** and the bound on `p₀`, polynomial in `size f`. -/
theorem algA4With_cost {outer : ℕ → OuterProg} {c : ℕ} {δ : ℝ}
    (houter : OuterClausesA4 δ (outer c)) (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f, (algA4With outer c f).cost O ≤ K * (polySize f + 2) ^ K ∧
      ∀ out, ((algA4With outer c f).run O).residue = some out → out.p₀ ≤ K * (polySize f + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KA, hKA⟩ := hA
  obtain ⟨KL, -, hKL⟩ := (Core.landauLabP_isLandauLabSepAlg O hO).2 ⟨KA, hKA⟩
  obtain ⟨KT, hKT⟩ := Core.transP_cost hO ⟨KA, hKA⟩ 2
  obtain ⟨K3, hK3⟩ := algA3_cost O ((Core.stabOrbP_isStabOrbitsAlg O hO).2 ⟨KA, hKA⟩)
    ((Core.tupleOrbP_isResolventTupleOrbitsAlg O hO).2 ⟨KA, hKA⟩)
    ((Core.giantP_isGiantTestAlg O hO).2 ⟨KA, hKA⟩) ((Core.landauLabP_isLandauLabAlg O hO).2 ⟨KA, hKA⟩)
  obtain ⟨KO, hKOc, hKOp⟩ := (houter O hO).2 ⟨KA, hKA⟩
  set c0 := Nat.factorial 3481 + 1
  -- the size of the prepared input as a polynomial in `X = size f`
  let Q : ℕ → ℕ := fun X => X + ((X + 1) * X ^ 2 + 3)
  have hQ : Core.PolyB Q := Core.polyB_add Core.polyB_id (Core.polyB_add (Core.polyB_mul
    (Core.polyB_add Core.polyB_id (Core.polyB_const 1)) (Core.polyB_pow Core.polyB_id 2))
    (Core.polyB_const 3))
  let Ysz : ℕ → ℕ := fun X => X + KA * (Q X + 2) ^ KA
  have hYsz : Core.PolyB Ysz := Core.polyB_add Core.polyB_id (Core.polyB_mul (Core.polyB_const KA)
    (Core.polyB_pow (Core.polyB_add hQ (Core.polyB_const 2)) KA))
  let T : ℕ → ℕ := fun X => K₀ * (Q X + 2) ^ K₀ + (KL * (c0 * (Ysz X + 2)) ^ KL +
    (KT * ((Ysz X + 2) ^ 2 + Ysz X + 2) ^ KT + (KL * ((Ysz X + 2) ^ 4 + Ysz X + 2) ^ KL +
    (K3 * (Ysz X + 2) ^ K3 + KO * (Ysz X + 2) ^ KO + KO * (Ysz X + 2) ^ KO))))
  have hT : Core.PolyB T := by
    have hY2 := Core.polyB_add hYsz (Core.polyB_const 2)
    refine Core.polyB_add (Core.polyB_mul (Core.polyB_const _)
      (Core.polyB_pow (Core.polyB_add hQ (Core.polyB_const 2)) _)) (Core.polyB_add ?_ (Core.polyB_add
      ?_ (Core.polyB_add ?_ (Core.polyB_add (Core.polyB_add ?_ ?_) ?_))))
    · exact Core.polyB_mul (Core.polyB_const _) (Core.polyB_pow (Core.polyB_mul (Core.polyB_const _)
        hY2) _)
    · exact Core.polyB_mul (Core.polyB_const _) (Core.polyB_pow (Core.polyB_add (Core.polyB_add
        (Core.polyB_pow hY2 2) hYsz) (Core.polyB_const 2)) _)
    · exact Core.polyB_mul (Core.polyB_const _) (Core.polyB_pow (Core.polyB_add (Core.polyB_add
        (Core.polyB_pow hY2 4) hYsz) (Core.polyB_const 2)) _)
    · exact Core.polyB_mul (Core.polyB_const _) (Core.polyB_pow hY2 _)
    · exact Core.polyB_mul (Core.polyB_const _) (Core.polyB_pow hY2 _)
    · exact Core.polyB_mul (Core.polyB_const _) (Core.polyB_pow hY2 _)
  obtain ⟨K, hK⟩ := hT
  refine ⟨K, fun f => ?_⟩
  set X := polySize f
  set n := f.natDegree
  set a := (Core.approxP f (sepPrec f)).run O
  have hnX : n ≤ X := Core.natDegree_le_polySize f
  have hsp : polySize f + sepPrec f ≤ Q X := by
    unfold sepPrec
    have : n ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hnX 2
    have := Nat.mul_le_mul_left (X + 1) this
    show X + ((X + 1) * n ^ 2 + 3) ≤ X + ((X + 1) * X ^ 2 + 3)
    omega
  have hq : O.cost (.approxRoots f (sepPrec f)) ≤ K₀ * (Q X + 2) ^ K₀ :=
    (hK₀ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [Query.size]; omega) _))
  have hasz : approxListSize a ≤ KA * (Q X + 2) ^ KA :=
    (hKA (.approxRoots f (sepPrec f))).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp [Query.size]; omega) _))
  have hY : inSize f a ≤ Ysz X := by unfold inSize; show X + approxListSize a ≤ X + KA * (Q X + 2) ^ KA; omega
  have hnY : n ≤ Ysz X := le_trans hnX (by show X ≤ X + _; omega)
  have hTX := hK X
  -- the terms
  have t0 : (Core.approxP f (sepPrec f)).cost O ≤ K₀ * (Q X + 2) ^ K₀ := by
    rw [show (Core.approxP f (sepPrec f)).cost O = O.cost (.approxRoots f (sepPrec f)) from
      Prog.cost_ask O _]
    exact hq
  have t1 : (Core.landauLabP f a n.factorial).cost O ≤ KL * (c0 * (Ysz X + 2)) ^ KL ∨
      3481 < n := by
    by_cases h : n ≤ 3481
    · left
      refine (hKL f a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have hf : n.factorial ≤ Nat.factorial 3481 := Nat.factorial_le h
      have : (Ysz X + 2) ≤ c0 * (Ysz X + 2) := Nat.le_mul_of_pos_left _ (by positivity)
      unfold c0 at this ⊢
      nlinarith
    · right; omega
  have t2 : (Core.transP f a 2).cost O ≤ KT * ((Ysz X + 2) ^ 2 + Ysz X + 2) ^ KT :=
    (hKT f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have : n ^ 2 ≤ (Ysz X + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have : f.natDegree ^ 2 ≤ (Ysz X + 2) ^ 2 := this
      omega) _))
  have t4 : (Core.landauLabP f a (n ^ 4)).cost O ≤ KL * ((Ysz X + 2) ^ 4 + Ysz X + 2) ^ KL :=
    (hKL f a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have : n ^ 4 ≤ (Ysz X + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega) _))
  have t3 : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).cost O ≤
      K3 * (Ysz X + 2) ^ K3 :=
    (hK3 f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have t5 : (outer c f a).cost O ≤ KO * (Ysz X + 2) ^ KO :=
    (hKOc f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  have hTX' : K₀ * (Q X + 2) ^ K₀ + (KL * (c0 * (Ysz X + 2)) ^ KL +
      (KT * ((Ysz X + 2) ^ 2 + Ysz X + 2) ^ KT + (KL * ((Ysz X + 2) ^ 4 + Ysz X + 2) ^ KL +
      (K3 * (Ysz X + 2) ^ K3 + KO * (Ysz X + 2) ^ KO + KO * (Ysz X + 2) ^ KO)))) ≤
      K * (X + 2) ^ K := hTX
  refine ⟨?_, fun out hout => ?_⟩
  · have hc : (algA4With outer c f).cost O ≤ (Core.approxP f (sepPrec f)).cost O +
        ((Core.landauLabP f a n.factorial).cost O + ((Core.transP f a 2).cost O +
        ((Core.landauLabP f a (n ^ 4)).cost O +
        ((algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).cost O +
        (outer c f a).cost O)))) := cost_algA4With_le (O := O) outer c f
    -- the Landau call with `b = n!` runs only for `n < 2` or `n ≤ 3481`
    have hfact : (Core.landauLabP f a n.factorial).cost O ≤ KL * (c0 * (Ysz X + 2)) ^ KL ∨
        (algA4With outer c f).cost O ≤ (Core.approxP f (sepPrec f)).cost O +
          ((Core.transP f a 2).cost O + ((Core.landauLabP f a (n ^ 4)).cost O +
          ((algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).cost O +
          (outer c f a).cost O))) := by
      rcases t1 with h | h
      · exact Or.inl h
      · right
        have hn' : 3481 < f.natDegree := h
        simp only [a, n, algA4With, Prog.cost_bind]
        repeat' (first | split | simp only [Prog.cost_bind, Prog.cost_pure', add_zero])
        all_goals omega
    rcases hfact with h | h <;> omega
  · have hrun := residue_algA4With hout
    have := hKOp f a out hrun
    have hp : out.p₀ ≤ KO * (Ysz X + 2) ^ KO :=
      this.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    omega

end Cost

/-- **Theorem A4** for the family `algA4With outer` (`IsTheoremA4Alg` of `Statements2`). -/
theorem algA4With_isTheoremA4Alg {outer : ℕ → OuterProg} (h : IsOuterAlgA4 outer) :
    IsTheoremA4Alg (algA4With outer) := by
  intro δ hδ hδ' hQ
  obtain ⟨c, hc⟩ := h δ hδ hδ'
  exact ⟨c, fun O hO => ⟨fun hL hA f hf hm => algA4With_correct_run hc hO hQ hA hL f hf hm,
    fun hS => algA4With_cost hc hO hS⟩⟩

end GaloisGroups.E2E
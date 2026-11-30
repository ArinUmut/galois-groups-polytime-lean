import Mathlib
import GaloisGroups.E2E.Three.Cost
import GaloisGroups.E2E.Interface.Statements2

/-!
# Theorem A3 against the revised contracts (`Contracts2`, `Statements2`)

* `algA3_isA3BranchAlg`: `IsA3BranchAlg (algA3 stab tup giant landau)` for subprograms meeting
  `IsStabOrbitsAlg`, `IsResolventTupleOrbitsAlg`, `IsGiantTestAlg`, `IsLandauLabAlg`, under
  `HeringEven`; the cost clause is under `AnsSizeBound O`, as in `Contracts2`.
* `IsPrepA3Alg`: the input preparation of Theorem A3 for an arbitrary `f` with `InputOK f`: a monic
  `g` of the same degree (B.1, `g = a^{n-1} f(x/a)`), approximations labelling the roots of `g` and
  of `f`, and the two labelled Galois groups related by the identification of the labels. This is
  B.1 with B.2 and the labels of §2.1, provided by WP-1 (WP-1b: `monicReduce`, `labApproxP`,
  `rootSep`); it is a new contract.
* `thmA3Prog prep stab tup giant landau`: Theorem A3 as a program `f ↦ (approximations, generators)`;
  `thmA3Prog_isTheoremA3Alg`: **`IsTheoremA3Alg`** of `Statements2` for it.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv MulAction

/-- **The contract `IsA3BranchAlg` for the named program `algA3`** (Theorem A3, Algorithm 4.3). -/
theorem algA3_isA3BranchAlg
    {stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))} {tup : TupleOrbitsProg}
    {giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)} {landau : LandauLabProg}
    (hS : IsStabOrbitsAlg stab) (hR : IsResolventTupleOrbitsAlg tup) (hG : IsGiantTestAlg giant)
    (hL : IsLandauLabAlg landau) (hH : HeringEven) :
    IsA3BranchAlg (algA3 stab tup giant landau) := by
  intro O hO
  refine ⟨fun hLit f a ℓ hgood => algA3_correct (O := O) ?_ ?_ ?_ ?_ hLit hH f a ℓ hgood,
    fun hA => algA3_cost O ((hS O hO).2 hA) ((hR O hO).2 hA) ((hG O hO).2 hA) ((hL O hO).2 hA)⟩
  · exact fun f a ℓ t hg ht i j hi hj => ((hS O hO).1 f a ℓ t hg ht).2.2 i j hi hj
  · exact fun f a ℓ hg x y => ((hR O hO).1 f a ℓ 4 hg).2 x y
  · exact fun f a ℓ hg h8 => (hG O hO).1 hLit.sixTransitive f a ℓ hg h8
  · exact fun f a ℓ b hg hb hc => ((hL O hO).1 f a ℓ b hg hb).1 hc

/-! ### Relabelling along an identification of the labels -/

section Relabel

variable {α β : Type*}

theorem threeTrans_map_iff (e : α ≃ β) (G : Subgroup (Perm α)) :
    IsMultiplyPretransitive (G.map (permCongrHom e).toMonoidHom) β 3 ↔
      IsMultiplyPretransitive G α 3 := by
  have ap : ∀ g : Perm α, ∀ u, (permCongrHom e).toMonoidHom g (e u) = e (g u) := fun g u => by
    simp [permCongrHom, permCongr_apply]
  have ne : ∀ {u v : α}, u ≠ v → e u ≠ e v := fun h h' => h (e.injective h')
  have ne' : ∀ {u v : β}, u ≠ v → e.symm u ≠ e.symm v := fun h h' => h (e.symm.injective h')
  constructor
  · intro h3
    apply isThreeTrans_of_forall
    intro x y z x' y' z' a b c a' b' c'
    obtain ⟨g', ⟨g, hg, rfl⟩, h1, h2, h3'⟩ := three_trans_apply h3 (ne a) (ne b) (ne c) (ne a')
      (ne b') (ne c')
    rw [ap] at h1 h2 h3'
    exact ⟨g, hg, e.injective h1, e.injective h2, e.injective h3'⟩
  · intro h3
    apply isThreeTrans_of_forall
    intro x y z x' y' z' a b c a' b' c'
    obtain ⟨g, hg, h1, h2, h3'⟩ := three_trans_apply h3 (ne' a) (ne' b) (ne' c) (ne' a')
      (ne' b') (ne' c')
    refine ⟨_, ⟨g, hg, rfl⟩, ?_, ?_, ?_⟩
    · rw [← e.apply_symm_apply x, ap, h1, e.apply_symm_apply]
    · rw [← e.apply_symm_apply y, ap, h2, e.apply_symm_apply]
    · rw [← e.apply_symm_apply z, ap, h3', e.apply_symm_apply]

theorem genGroup_map_permCongr {m k : ℕ} (e : Fin m ≃ Fin k) (L : List (Perm (Fin m))) :
    genGroup (L.map (permCongr e)) = (genGroup L).map (permCongrHom e).toMonoidHom := by
  unfold genGroup
  rw [MonoidHom.map_closure]
  congr 1
  ext g
  constructor
  · intro hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.1 hg
    exact ⟨g', hg', rfl⟩
  · rintro ⟨g', hg', rfl⟩
    exact List.mem_map.2 ⟨g', hg', rfl⟩

end Relabel

/-! ### Theorem A3 as a program on `f` -/

/-- Programs preparing the input of the branch: `(g, a, b)` with `g` monic, `a` labelling the roots
of `g` and `b` those of `f`. -/
abbrev PrepA3Prog : Type := ℤ[X] → GProg (ℤ[X] × List (ℚ × ℚ) × List (ℚ × ℚ))

/-- **Input preparation** (B.1 with B.2 and the labels of §2.1; new contract, provided by WP-1).
For `f` with `InputOK f`, the program returns `(g, a, b)` with `g` monic irreducible of the degree of
`f`, `a` labelling the roots of `g` and `b` those of `f`, such that the two labelled Galois groups
agree under the identification of the labels (for `g = a_n^{n-1} f(x/a_n)` the roots of `g` are
`a_n α_i`). Cost and the size of `(g, a)` are polynomial in the size of `f` under `AnsSizeBound`. -/
def IsPrepA3Alg (prep : PrepA3Prog) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f : ℤ[X], InputOK f →
      ∃ (hdeg : ((prep f).run O).1.natDegree = f.natDegree) (ℓg : Labelling ((prep f).run O).1)
        (ℓf : Labelling f), GoodInput ((prep f).run O).1 ((prep f).run O).2.1 ℓg ∧
        LabelledBy (fQ f) ((prep f).run O).2.2 ℓf ∧
        GalLab f ℓf = (GalLab _ ℓg).map (permCongrHom (finCongr hdeg)).toMonoidHom) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f, (prep f).cost O ≤ K * (polySize f + 2) ^ K ∧
      inSize ((prep f).run O).1 ((prep f).run O).2.1 ≤ K * (polySize f + 2) ^ K)

/-- **Theorem A3** as a program: prepare the input, run the branch `algA3` on the monic `g`, and
carry the generators over to the labels of `f`.

Uncharged local steps:
* the degree comparison and the relabelling of the generators along `finCongr`: one comparison of
  natural numbers and `|gens|` permutation tables of size `n`. -/
def thmA3Prog (prep : PrepA3Prog) (stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ)))
    (tup : TupleOrbitsProg) (giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool))
    (landau : LandauLabProg) : TheoremA3Prog := fun f => do
  let r ← prep f
  if hdeg : r.1.natDegree = f.natDegree then do
    let out ← algA3 stab tup giant landau r.1 r.2.1
    pure (r.2.2, out.map (List.map (permCongr (finCongr hdeg))))
  else pure (r.2.2, none)

/-- **Theorem A3** (`IsTheoremA3Alg` of `Statements2`) for the named program `thmA3Prog`. -/
theorem thmA3Prog_isTheoremA3Alg {prep : PrepA3Prog}
    {stab : (f : ℤ[X]) → List (ℚ × ℚ) → ℕ → GProg (List (List ℕ))} {tup : TupleOrbitsProg}
    {giant : (f : ℤ[X]) → List (ℚ × ℚ) → GProg (Bool × Bool)} {landau : LandauLabProg}
    (hP : IsPrepA3Alg prep) (hS : IsStabOrbitsAlg stab) (hR : IsResolventTupleOrbitsAlg tup)
    (hG : IsGiantTestAlg giant) (hL : IsLandauLabAlg landau) (hH : HeringEven) :
    IsTheoremA3Alg (thmA3Prog prep stab tup giant landau) := by
  have hA3 := algA3_isA3BranchAlg hS hR hG hL hH
  intro O hO
  refine ⟨fun hLit f hf => ?_, fun hA => ?_⟩
  · obtain ⟨hdeg, ℓg, ℓf, hgood, hlab, hgal⟩ := (hP O hO).1 f hf
    obtain ⟨hyes, hno⟩ := (hA3 O hO).1 hLit _ _ ℓg hgood
    have hrun : (thmA3Prog prep stab tup giant landau f).run O =
        (((prep f).run O).2.2,
          ((algA3 stab tup giant landau ((prep f).run O).1 ((prep f).run O).2.1).run O).map
            (List.map (permCongr (finCongr hdeg)))) := by
      simp only [thmA3Prog, Prog.run_bind]
      rw [dif_pos hdeg]
      simp
    have htr : IsKTransitiveGal f 3 ↔ IsKTransitiveGal ((prep f).run O).1 3 := by
      rw [isKTransitiveGal_iff ℓf, isKTransitiveGal_iff ℓg, hgal, threeTrans_map_iff]
    rw [hrun]
    dsimp only
    refine ⟨?_, fun gens hgens => ?_⟩
    · rw [htr, Option.isSome_map]
      constructor
      · intro hs
        by_contra hn
        rw [hno hn] at hs
        exact absurd hs (by simp)
      · intro h3
        obtain ⟨gens, hg, -⟩ := hyes h3
        rw [hg]
        rfl
    · obtain ⟨gens', hg', rfl⟩ := Option.map_eq_some_iff.1 hgens
      have h3 : IsKTransitiveGal ((prep f).run O).1 3 := by
        by_contra hn
        rw [hno hn] at hg'
        exact absurd hg' (by simp)
      obtain ⟨gens'', hg'', hgen⟩ := hyes h3
      rw [hg''] at hg'
      cases hg'
      refine ⟨ℓf, hlab, ?_⟩
      rw [genGroup_map_permCongr, hgen, hgal]
  · obtain ⟨K₁, hK₁⟩ := (hP O hO).2 hA
    obtain ⟨K₂, hK₂⟩ := (hA3 O hO).2 hA
    refine ⟨K₁ + K₂ * (K₁ + 2) ^ K₂ + K₁ + K₁ * K₂, fun f => ?_⟩
    obtain ⟨hc₁, hs₁⟩ := hK₁ f
    have hcost : (thmA3Prog prep stab tup giant landau f).cost O ≤ (prep f).cost O +
        (algA3 stab tup giant landau ((prep f).run O).1 ((prep f).run O).2.1).cost O := by
      simp only [thmA3Prog, Prog.cost_bind]
      split_ifs
      · simp
      · simp
    have hX : 1 ≤ polySize f + 2 := by omega
    have hb : (algA3 stab tup giant landau ((prep f).run O).1 ((prep f).run O).2.1).cost O ≤
        K₂ * (K₁ + 2) ^ K₂ * (polySize f + 2) ^ (K₁ * K₂) := by
      refine (hK₂ _ _).trans ?_
      have h1 : inSize ((prep f).run O).1 ((prep f).run O).2.1 + 2 ≤
          (K₁ + 2) * (polySize f + 2) ^ K₁ := by
        have : 1 ≤ (polySize f + 2) ^ K₁ := Nat.one_le_pow _ _ (by omega)
        nlinarith
      calc K₂ * (inSize ((prep f).run O).1 ((prep f).run O).2.1 + 2) ^ K₂
          ≤ K₂ * ((K₁ + 2) * (polySize f + 2) ^ K₁) ^ K₂ :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
        _ = K₂ * (K₁ + 2) ^ K₂ * (polySize f + 2) ^ (K₁ * K₂) := by
            rw [mul_pow, ← pow_mul, mul_assoc]
    have e1 : (polySize f + 2) ^ K₁ ≤ (polySize f + 2) ^ (K₁ + K₂ * (K₁ + 2) ^ K₂ + K₁ + K₁ * K₂) :=
      Nat.pow_le_pow_right hX (by omega)
    have e2 : (polySize f + 2) ^ (K₁ * K₂) ≤
        (polySize f + 2) ^ (K₁ + K₂ * (K₁ + 2) ^ K₂ + K₁ + K₁ * K₂) :=
      Nat.pow_le_pow_right hX (by omega)
    calc (thmA3Prog prep stab tup giant landau f).cost O
        ≤ K₁ * (polySize f + 2) ^ K₁ + K₂ * (K₁ + 2) ^ K₂ * (polySize f + 2) ^ (K₁ * K₂) := by
          omega
      _ ≤ K₁ * (polySize f + 2) ^ (K₁ + K₂ * (K₁ + 2) ^ K₂ + K₁ + K₁ * K₂) +
          K₂ * (K₁ + 2) ^ K₂ * (polySize f + 2) ^ (K₁ + K₂ * (K₁ + 2) ^ K₂ + K₁ + K₁ * K₂) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ e1) (Nat.mul_le_mul_left _ e2)
      _ = (K₁ + K₂ * (K₁ + 2) ^ K₂) *
          (polySize f + 2) ^ (K₁ + K₂ * (K₁ + 2) ^ K₂ + K₁ + K₁ * K₂) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
end GaloisGroups.E2E

import Mathlib
import GaloisGroups.E2E.CameronGalois.OutGens
import GaloisGroups.E2E.Cameron.TopTransitive

/-!
# Soundness of `structProg` (Theorem 3.8, first claim, for one structure; inventory C.18)

The correctness parts of the contracts, for a fixed oracle `O`: `TupSpecO`
(`ResolventTupleOrbitsSpec`), `ResSpecO` (`LabelledResolventSpec`), `LanSpecO` (`LandauLabSpec`),
`LanSepSpecO` (`LandauLabSepSpec`).

`structProg_sound`: for primitive `G = Gal(f) ≤ Aut Γ` and a structure `S` with `1 ≤ k`, `2k < m`,
`m ≥ 5`, `r ≥ 1`, every output of `structProg` generates `G`, under Imrich–Miller,
`AutAlternating`, `SixTransitiveGiant` and the specification of `factorQ` [LLL82].
-/

namespace GaloisGroups

open Polynomial Equiv E2E

/-- The correctness part of `ResolventTupleOrbitsSpec` for the oracle `O`. -/
def TupSpecO (O : GOracle) (progT : TupProg) : Prop :=
  ∀ (f : ℤ[X]) a (ℓ : Labelling f) t, GoodInput f a ℓ → ∀ x y : Fin t ↪ Fin f.natDegree,
    ((∃ B ∈ (progT f a t).run O, x ∈ B ∧ y ∈ B) ↔ ∃ π ∈ GalLab f ℓ, x.trans π.toEmbedding = y)

/-- The correctness part of `LabelledResolventSpec` for the oracle `O`. -/
def ResSpecO (O : GOracle) (progR : ResProg) : Prop :=
  ∀ (f : ℤ[X]) a (ℓ : Labelling f) (N : ℕ) (E : Fin N → MvPolynomial (Fin f.natDegree) ℤ),
    GoodInput f a ℓ →
    (∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => exprVal ℓ (MvPolynomial.rename π (E j))) =
      Finset.univ.val.map fun j => exprVal ℓ (E j)) →
    ((progR f a N E).run O = none ↔ ¬ Function.Injective fun j => exprVal ℓ (E j)) ∧
    ∀ H b, (progR f a N E).run O = some (H, b) →
      H.map (Int.castRingHom ℂ) = ∏ j, (X - C (exprVal ℓ (E j))) ∧
      ApproxLabels b fun j => exprVal ℓ (E j)

/-- The correctness part of `LandauLabSpec` for the oracle `O`. -/
def LanSpecO (O : GOracle) (progL : LanProg) : Prop :=
  ∀ (f : ℤ[X]) a (ℓ : Labelling f) b, GoodInput f a ℓ → 1 ≤ b →
    (Nat.card (GalLab f ℓ) ≤ b → ∃ gens, (progL f a b).run O = some gens ∧ genGroup gens = GalLab f ℓ) ∧
    (b < Nat.card (GalLab f ℓ) → (progL f a b).run O = none)

/-- The correctness part of `LandauLabSepSpec` for the oracle `O`. -/
def LanSepSpecO (O : GOracle) (progS : LanProg) : Prop :=
  ∀ (g : ℤ[X]) a (ℓ : Labelling g) b, g.Monic → (fQ g).Separable → LabelledBy (fQ g) a ℓ → 1 ≤ b →
    (Nat.card (GalLab g ℓ) ≤ b → ∃ gens, (progS g a b).run O = some gens ∧ genGroup gens = GalLab g ℓ) ∧
    (b < Nat.card (GalLab g ℓ) → (progS g a b).run O = none)

theorem irreducible_of_factorQ {O : GOracle} (hLLL : LLLSpec O) {H : ℤ[X]} (hmon : H.Monic)
    (h : (ansFactorQ O H).length = 1) : Irreducible H := by
  obtain ⟨hirr, hprod⟩ := hLLL H hmon
  obtain ⟨g, hg⟩ := List.length_eq_one_iff.1 h
  rw [hg, List.prod_singleton] at hprod
  rw [← hprod]
  exact (hirr g (by rw [hg]; exact List.mem_singleton_self g)).2

variable {f : ℤ[X]} (ℓ : Labelling f) {Γ : SimpleGraph (Fin f.natDegree)}
  (S : ProductStructure Γ) (hinj : Function.Injective S.toPerm)
  (hle : galPermGroup (fQ f) ℂ ℓ ≤ S.toPerm.range)

theorem thetaOf_injective_of_vals {c₀ : ℕ}
    (h : Function.Injective fun j => exprVal ℓ (thetaFun S c₀ j)) :
    Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀) := by
  intro p q hpq
  obtain ⟨i, rfl⟩ := (blockEnum S).surjective p
  obtain ⟨j, rfl⟩ := (blockEnum S).surjective q
  refine congrArg _ (h ?_)
  simp only [exprVal_thetaFun, hpq]

theorem etaOf_injective_of_vals {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀))
    (h : Function.Injective fun c => exprVal ℓ (etaFun S c₀ c₁ c)) :
    Function.Injective (etaOf (fQ f) ℂ ℓ S c₀ c₁) := by
  intro p q hpq
  apply h
  simp only [exprVal_etaFun ℓ S hc₀, hpq]

theorem blockTup_eq {c₀ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀)) {H : ℤ[X]}
    (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (exprVal ℓ (thetaFun S c₀ j))))
    (h : H.natDegree = S.r * S.m) (c : Fin S.r) {t : ℕ} (x : Fin t ↪ Fin S.m) :
    blockTup S h c x = blockTuple ℓ S hH c x :=
  Function.Embedding.ext fun _ => rfl

theorem blockTup5_eq {c₀ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀)) {H : ℤ[X]}
    (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (exprVal ℓ (thetaFun S c₀ j))))
    (h : H.natDegree = S.r * S.m) {c c' : Fin S.r} (hcc' : c ≠ c') (x : Fin 4 ↪ Fin S.m)
    (y : Fin S.m) : blockTup5 S h hcc' x y = tuple5 ℓ S hH hcc' x y :=
  Function.Embedding.ext fun _ => rfl

theorem tagSome_eq_some {α β : Type} {O : GOracle} {x y : α} {p : GProg (Option β)} {b : β}
    (h : (tagSome x p).run O = some (y, b)) : y = x ∧ p.run O = some b := by
  rw [run_tagSome] at h
  cases hp : p.run O with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some b' =>
    rw [hp] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, by rw [h.2]⟩

/-- **Soundness of `structProg`**: every output generates `G`. -/
theorem structProg_sound {O : GOracle} {progT : TupProg} {progR : ResProg} {progL progS : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSpecO O progL)
    (hS : LanSepSpecO O progS) (hLLL : LLLSpec O) (hSix : SixTransitiveGiant)
    (hAut : AutAlternating) (hIM : ImrichMillerPower) {a : List (ℚ × ℚ)}
    (hgood : GoodInput f a ℓ)
    [MulAction.IsPreprimitive (galPermGroup (fQ f) ℂ ℓ) (Fin f.natDegree)]
    (hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω')
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r)
    {gens : List (Perm (Fin f.natDegree))}
    (h : (structProg S progT progR progL progS a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have hinj := S.toPerm_injective hk (by omega)
  have hle := S.le_range_toPerm hIM hk hm _ hG
  have hsep : (fQ f).Separable := (irreducible_map_rat hgood.1.isPrimitive hgood.2.1).separable
  have hm0 : 0 < S.m := by omega
  unfold structProg at h
  -- the coordinate polynomial `H`
  rw [run_optBind_eq_some] at h
  obtain ⟨⟨c₀, H, b⟩, h0, h⟩ := h
  obtain ⟨c₀', -, h0'⟩ := firstSomeM_eq_some h0
  obtain ⟨hc, hRrun⟩ := tagSome_eq_some h0'
  subst hc
  have hRθ := hR f a ℓ _ (thetaFun S c₀) hgood (thetaFun_stable ℓ S hinj hle c₀)
  have hvθ : Function.Injective fun j => exprVal ℓ (thetaFun S c₀ j) := by
    by_contra hni
    rw [← hRθ.1] at hni
    rw [hni] at hRrun
    exact absurd hRrun (by simp)
  obtain ⟨hH, hb⟩ := hRθ.2 H b hRrun
  have hc₀ := thetaOf_injective_of_vals ℓ S hvθ
  dsimp only at h
  -- the polynomial `Hη`
  rw [run_optBind_eq_some] at h
  obtain ⟨⟨c₁, Hη, bη⟩, h1, h⟩ := h
  obtain ⟨c₁', -, h1'⟩ := firstSomeM_eq_some h1
  obtain ⟨hc', hRrun'⟩ := tagSome_eq_some h1'
  subst hc'
  have hRη := hR f a ℓ _ (etaFun S c₀ c₁) hgood (etaFun_stable (c₁ := c₁) ℓ S hinj hle hc₀)
  have hvη : Function.Injective fun c => exprVal ℓ (etaFun S c₀ c₁ c) := by
    by_contra hni
    rw [← hRη.1] at hni
    rw [hni] at hRrun'
    exact absurd hRrun' (by simp)
  obtain ⟨hHη, hbη⟩ := hRη.2 Hη bη hRrun'
  have hc₁ := etaOf_injective_of_vals ℓ S hc₀ hvη
  dsimp only at h
  simp only [Prog.run_bind] at h
  split_ifs at h with hcond
  swap
  · exact absurd h (by simp)
  obtain ⟨hfH, hfHη, hA, hB⟩ := hcond
  rw [run_askFactorQ] at hfH hfHη
  -- inputs for the WP-1 contracts
  have hirrH := irreducible_of_factorQ hLLL (monic_of_prod hH) hfH
  have hirrHη := irreducible_of_factorQ hLLL (monic_of_prod hHη) hfHη
  have hgoodH : GoodInput H b (hLab ℓ S hc₀ hH) :=
    ⟨monic_of_prod hH, hirrH, labelledBy_of_approx hvθ hH hb⟩
  have hgoodHη : GoodInput Hη bη (etaLab ℓ S hc₀ hc₁ hHη) :=
    ⟨monic_of_prod hHη, hirrHη, labelledBy_of_approx hvη hHη hbη⟩
  -- condition (a)
  have hAt : ∀ K : Subgroup (Perm (Fin S.m)),
      alternatingGroup (Fin S.m) ≤ K ↔ TupleTrans K (tA S.m) := by
    intro K
    unfold tA
    split_ifs with h8
    · exact alternating_le_iff_six hSix h8 K
    · exact alternating_le_iff_tupleTrans K
  have hCA : CondA (S.pull (galPermGroup (fQ f) ℂ ℓ)) := by
    rw [condA_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0 hAt]
    obtain ⟨hdeg, hA'⟩ := hA
    intro c x y
    have := (hT H b _ _ hgoodH (blockTup S hdeg c x) (blockTup S hdeg c y)).1 (hA' c x y)
    rwa [blockTup_eq ℓ S hc₀ hH, blockTup_eq ℓ S hc₀ hH] at this
  -- condition (b)
  have hCB : CondB (S.pull (galPermGroup (fQ f) ℂ ℓ)) := by
    rw [condB_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0]
    obtain ⟨hdeg, hB'⟩ := hB
    intro c c' hcc' x y y'
    have := (hT H b _ _ hgoodH (blockTup5 S hdeg hcc' x y) (blockTup5 S hdeg hcc' x y')).1
      (hB' c c' hcc' x y y')
    rwa [blockTup5_eq ℓ S hc₀ hH, blockTup5_eq ℓ S hc₀ hH] at this
  -- condition (c)
  rw [run_optBind_eq_some] at h
  obtain ⟨gη, hgη, h⟩ := h
  obtain ⟨gη', hgη', hgenη⟩ := (hL Hη bη _ _ hgoodHη (Nat.one_le_iff_ne_zero.2
    (Nat.factorial_ne_zero _))).1 (card_galLab_eta_le ℓ S hc₀ hc₁ hHη)
  rw [hgη', Option.some.injEq] at hgη
  subst hgη
  simp only [Prog.run_bind] at h
  split_ifs at h with hoC
  swap
  · exact absurd h (by simp)
  have hCC : CondC (S.pull (galPermGroup (fQ f) ℂ ℓ)) := by
    rw [condC_iff_cards ℓ S hinj hle hc₀ hc₁ hH hHη hsep hm0, ← hgenη]
    by_contra hle'
    obtain ⟨g', hg', -⟩ := (hL H b _ _ hgoodH Nat.card_pos).1 (not_lt.1 hle')
    rw [hoC] at hg'
    exact absurd hg' (by simp)
  have hbase : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (fQ f) ℂ ℓ) :=
    (S.certify_iff_of_primitive hIM hAut hk hm h5 hr _ hG).2 ⟨hCA, hCB, hCC⟩
  -- the top quotient
  rw [run_optBind_eq_some] at h
  obtain ⟨⟨U, bU⟩, hU0, h⟩ := h
  obtain ⟨l, -, hUrun⟩ := firstSomeM_eq_some hU0
  have hRU := hR f a ℓ _ (uFun S c₀ c₁ l) hgood (uFun_stable ℓ S hinj hle hc₀ hc₁ l)
  have hvU : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ l j) := by
    by_contra hni
    rw [← hRU.1] at hni
    rw [hni] at hUrun
    exact absurd hUrun (by simp)
  obtain ⟨hU, hbU⟩ := hRU.2 U bU hUrun
  dsimp only at h
  rw [run_optBind_eq_some] at h
  obtain ⟨gU, hgU, h⟩ := h
  obtain ⟨gU', hgU', hgenU⟩ := (hS U bU (uLab ℓ S l hU hvU) _ (monic_of_prod hU)
    (separable_of_prod hvU hU) (labelledBy_of_approx hvU hU hbU)
    (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (Nat.factorial_ne_zero _)))).1
    (card_galLab_U_le ℓ S hinj hle hc₀ hc₁ l hU hvU hsep)
  rw [hgU', Option.some.injEq] at hgU
  subst hgU
  rw [Prog.run_pure', Option.some.injEq] at h
  rw [← h]
  exact galLab_eq_genGroup_outGens ℓ S hinj hle hc₀ hc₁ l hU hvU hsep (by omega) hbase gU' hgenU

end GaloisGroups
import Mathlib
import GaloisGroups.E2E.TowersField.Prop13Bound
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Core.CostLib
import GaloisGroups.E2E.Three.Steps
import GaloisGroups.E2E.Interface.Statements2
import GaloisGroups.E2E.Interface.Computable

/-!
# Proposition 1.3: the programs and `IsProp13Alg` (E.11–E.15)

* `prop13Prog C h a`: Landau's algorithm on labelled roots (WP-1b's `landauLabP`) with the bound
  `b = 2^{2C(k+1)}`. Correct whenever `Prop13Hyp C h` holds (`prop13_card_bound`), at cost
  `2^{O_C(k)} poly(size)`.
* `check13 pres giant C h`: asks Landau–Miller for a maximal chain [LM85], obtains presentations
  `(K_i, g_i, a_i)` of its layers (`F_i` as a number field, `g_i` the minimal polynomial over `F_i` of
  a generator of `F_{i+1}`, `a_i = [F_{i+1} : F_i]`) from the subroutine `pres`, and runs the relative
  giant test (Theorem 2.4 over `F_i`, `IsGiantTestRelAlg`) on the layers with `a_i > C`. With `C ≥ 7`
  these layers have degree `≥ 8`, as Theorem 2.4 requires (plan R-5).

The presentation subroutine is specified by `IsChainPresAlg` (a contract for WP-1/WP-9; see the
report): its outputs present the layers of the chain at every root `α`, have polynomial size, and are
computed in polynomial time.

* `prop13_isProp13Alg`: `IsChainPresAlg pres → IsGiantTestRelAlg giant →
  IsProp13Alg prop13Prog (check13 pres giant)`, hence `Prop13` (`prop13_of`) under `SizeHyp`.
-/

namespace GaloisGroups.E2E.TowersField

open Polynomial IntermediateField GaloisGroups GaloisGroups.E2E

/-! ### The programs -/

/-- **Proposition 1.3, the algorithm**: Landau on labelled roots with `b = 2^{2C(k+1)}`.

Uncharged local steps:
* computing `2 ^ (2 * C * (k + 1))`: `O(C k)` bit operations (the result has `2C(k+1)+1` bits);
* the steps of `Core.landauLabP` (see its docstring). -/
def prop13Prog : Prop13Prog := fun C h a =>
  Core.landauLabP h a (2 ^ (2 * C * (h.natDegree + 1)))

/-- Programs computing presentations of the layers of a chain of subfields: for `h` and the
Landau–Miller polynomials `γ`, a list of `(K_i, g_i, a_i)`. -/
abbrev ChainPresProg : Type := ℤ[X] → List (List ℚ) → GProg (List (NFData × NFPoly × ℕ))

/-- **The check of the hypothesis of Proposition 1.3.**

Uncharged local steps:
* the test `C < a_i` for each of the layers: one comparison of natural numbers per layer;
* the final scan of the Boolean list is charged one step per entry (`stepAll`). -/
def check13 (pres : ChainPresProg) (giant : NFData → NFPoly → GProg Bool) (C : ℕ) (h : ℤ[X]) :
    GProg Bool := do
  let γ ← ask (.subfieldChain h)
  let ps ← pres h γ
  let bs ← ps.mapM fun p => if C < p.2.2 then giant p.1 p.2.1 else pure false
  stepAll bs fun b => !b

/-- **Contract for the layer presentations** (requested from WP-1/WP-9). For monic irreducible `h`
and the Landau–Miller answer `γ`, the output has one entry `(K_i, g_i, a_i)` per layer; `K_i` is a valid
presentation, `g_i` is monic irreducible over `K_i` of degree `a_i`, and for every root `α` and every
generator `β` of `F_{i+1}(α)` over `F_i(α)` (`F_i(α) = ℚ(γ_i(α))`), the minimal polynomial of `β` over
`F_i(α)` has degree `a_i` and its Galois group is a giant iff that of `g_i` over `K_i` is (the layers
at different roots are conjugate). Sizes and cost are polynomial in the size of `h`. -/
def IsChainPresAlg (pres : ChainPresProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ h : ℤ[X], h.Monic → Irreducible h →
      ((pres h (ansChain O h)).run O).length + 1 = (ansChain O h).length ∧
      ∀ (i : ℕ) (hi : i < ((pres h (ansChain O h)).run O).length),
        (((pres h (ansChain O h)).run O)[i]).1.Valid ∧
        ((((pres h (ansChain O h)).run O)[i]).2.1.toK (((pres h (ansChain O h)).run O)[i]).1).Monic ∧
        Irreducible ((((pres h (ansChain O h)).run O)[i]).2.1.toK
          (((pres h (ansChain O h)).run O)[i]).1) ∧
        ((((pres h (ansChain O h)).run O)[i]).2.1.toK
          (((pres h (ansChain O h)).run O)[i]).1).natDegree = (((pres h (ansChain O h)).run O)[i]).2.2 ∧
        ∀ α ∈ (fQ h).rootSet ℂ, ∀ β : ℂ, ∀ (hi' : i + 1 < (chainFields (ansChain O h) α).length),
          (adjoin ((chainFields (ansChain O h) α)[i]'(by omega)) {β}).restrictScalars ℚ =
              (chainFields (ansChain O h) α)[i + 1] →
            (minpoly ((chainFields (ansChain O h) α)[i]'(by omega)) β).natDegree =
                (((pres h (ansChain O h)).run O)[i]).2.2 ∧
              ∀ e : Fin (((pres h (ansChain O h)).run O)[i]).2.2 ≃
                  ((((pres h (ansChain O h)).run O)[i]).2.1.toK
                    (((pres h (ansChain O h)).run O)[i]).1).rootSet ℂ,
                (IsGiantAction (minpoly ((chainFields (ansChain O h) α)[i]'(by omega)) β).Gal
                    ((minpoly ((chainFields (ansChain O h) α)[i]'(by omega)) β).rootSet ℂ) ↔
                  IsGiant (galPermGroup ((((pres h (ansChain O h)).run O)[i]).2.1.toK
                    (((pres h (ansChain O h)).run O)[i]).1) ℂ e))) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ h : ℤ[X],
      (pres h (ansChain O h)).cost O ≤ K * (polySize h + 2) ^ K ∧
      ((pres h (ansChain O h)).run O).length ≤ K * (polySize h + 2) ^ K ∧
      ∀ p ∈ (pres h (ansChain O h)).run O,
        p.2.1.length ^ 6 * p.1.μ.natDegree + p.1.size + p.2.1.size ≤ K * (polySize h + 2) ^ K)

/-! ### The order bound and the algorithm -/

theorem prop13_galLab_bound (hM : MarotiTheorem) {C : ℕ} (hC : 5 ≤ C) {h : ℤ[X]} (ℓ : Labelling h)
    (hm : h.Monic) (hirr : Irreducible h) (hyp : Prop13Hyp C h) :
    Nat.card (GalLab h ℓ) ≤ 2 ^ (2 * C * (h.natDegree + 1)) := by
  rw [card_galLab]
  exact (prop13_card_bound hM hC hm hirr hyp).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.le_succ _)))

theorem add_le_mul_of_two_le {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem prop13Prog_correct {O : GOracle} (hO : Level0Spec O) (hM : MarotiTheorem) {C : ℕ}
    (hC : 5 ≤ C) {h : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling h} (hg : GoodInput h a ℓ)
    (hyp : Prop13Hyp C h) :
    ∃ gens, (prop13Prog C h a).run O = some gens ∧ genGroup gens = GalLab h ℓ :=
  ((Core.landauLabP_isLandauLabAlg O hO).1 h a ℓ _ hg Nat.one_le_two_pow).1
    (prop13_galLab_bound hM hC ℓ hg.1 hg.2.1 hyp)

theorem prop13Prog_cost {O : GOracle} (hO : Level0Spec O) (hS : AnsSizeBound O) (C : ℕ)
    (hC : 1 ≤ C) : ∃ K : ℕ, ∀ h a,
      (prop13Prog C h a).cost O ≤ 2 ^ (K * (h.natDegree + 1)) * (inSize h a + 2) ^ K := by
  obtain ⟨K, hK⟩ := (Core.landauLabP_isLandauLabAlg O hO).2 hS
  refine ⟨K * (2 * C + 2), fun h a => ?_⟩
  set e := 2 * C * (h.natDegree + 1)
  have he : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by show 1 ≤ 2 * C * (h.natDegree + 1); nlinarith)
  have hs : 2 ≤ inSize h a + 2 := by omega
  have h1 : 2 ^ e + inSize h a + 2 ≤ 2 ^ e * (inSize h a + 2) := by
    have := add_le_mul_of_two_le he hs; omega
  calc (prop13Prog C h a).cost O ≤ K * (2 ^ e + inSize h a + 2) ^ K := hK h a _
    _ ≤ K * (2 ^ e * (inSize h a + 2)) ^ K := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = K * 2 ^ (e * K) * (inSize h a + 2) ^ K := by rw [mul_pow, ← pow_mul]; ring
    _ ≤ 2 ^ K * 2 ^ (e * K) * (inSize h a + 2) ^ (K * (2 * C + 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self).le)
          (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right K (by omega)))
    _ = 2 ^ (K + e * K) * (inSize h a + 2) ^ (K * (2 * C + 2)) := by rw [← pow_add]
    _ ≤ 2 ^ (K * (2 * C + 2) * (h.natDegree + 1)) * (inSize h a + 2) ^ (K * (2 * C + 2)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by simp only [e]; nlinarith))

/-! ### The check -/

theorem run_check13 (O : GOracle) (pres : ChainPresProg) (giant : NFData → NFPoly → GProg Bool)
    (C : ℕ) (h : ℤ[X]) :
    (check13 pres giant C h).run O = ((pres h (ansChain O h)).run O).all fun p =>
      !(if C < p.2.2 then (giant p.1 p.2.1).run O else false) := by
  simp only [check13, Prog.run_bind, Prog.run_mapM, run_stepAll, List.all_map]
  congr 1
  funext p
  simp only [Function.comp]
  split_ifs <;> rfl

theorem card_rootSet_toK {K : NFData} {g : NFPoly} (hirr : Irreducible (g.toK K)) :
    Fintype.card ((g.toK K).rootSet ℂ) = (g.toK K).natDegree :=
  card_rootSet_eq_natDegree hirr.separable (IsAlgClosed.splits _)

theorem exists_root_of_irreducible {h : ℤ[X]} (hm : h.Monic) (hirr : Irreducible h) :
    ∃ α, α ∈ (fQ h).rootSet ℂ := by
  have hirrQ : Irreducible (fQ h) := irreducible_map_rat hm.isPrimitive hirr
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (fQ h) (degree_pos_of_irreducible hirrQ).ne'
  exact ⟨α, (mem_rootSet_of_ne hirrQ.ne_zero).2 hα⟩

theorem check13_correct {pres : ChainPresProg} {giant : NFData → NFPoly → GProg Bool}
    (hP : IsChainPresAlg pres) (hG : IsGiantTestRelAlg giant) {O : GOracle} (hO : Level0Spec O)
    (hsix : SixTransitiveGiant) {C : ℕ} (hC : 7 ≤ C) (h : ℤ[X]) (hm : h.Monic)
    (hirr : Irreducible h) :
    (check13 pres giant C h).run O = true ↔
      ∀ α ∈ (fQ h).rootSet ℂ, ChainNoLargeGiant C (chainFields (ansChain O h) α) := by
  obtain ⟨hlen, hpres⟩ := (hP O hO).1 h hm hirr
  rw [run_check13, List.all_eq_true]
  have hcl : ∀ α, (chainFields (ansChain O h) α).length = (ansChain O h).length := fun α => by
    simp [chainFields]
  -- the giant test on one entry
  have htest : ∀ (i : ℕ) (hi : i < ((pres h (ansChain O h)).run O).length),
      C < (((pres h (ansChain O h)).run O)[i]).2.2 →
      ∃ e : Fin (((pres h (ansChain O h)).run O)[i]).2.2 ≃
          ((((pres h (ansChain O h)).run O)[i]).2.1.toK
            (((pres h (ansChain O h)).run O)[i]).1).rootSet ℂ,
        ((giant (((pres h (ansChain O h)).run O)[i]).1
          (((pres h (ansChain O h)).run O)[i]).2.1).run O = true ↔
          IsGiant (galPermGroup ((((pres h (ansChain O h)).run O)[i]).2.1.toK
            (((pres h (ansChain O h)).run O)[i]).1) ℂ e)) := by
    intro i hi hc
    obtain ⟨hV, hMon, hIrr, hdeg, -⟩ := hpres i hi
    have hcard := card_rootSet_toK hIrr
    rw [hdeg] at hcard
    let e := (Fintype.equivFinOfCardEq hcard).symm
    exact ⟨e, (hG O hO).1 hsix _ _ _ e hV hMon hIrr (by omega)⟩
  constructor
  · intro hall α hα i hi β hβ hd
    have hi2 : i < ((pres h (ansChain O h)).run O).length := by rw [hcl] at hi; omega
    obtain ⟨-, -, -, -, hlayer⟩ := hpres i hi2
    obtain ⟨hdegβ, hgiant⟩ := hlayer α hα β hi hβ
    rw [hdegβ] at hd
    obtain ⟨e, he⟩ := htest i hi2 hd
    intro hga
    have hp := hall _ (List.getElem_mem hi2)
    rw [if_pos hd] at hp
    have hfalse : (giant (((pres h (ansChain O h)).run O)[i]).1
        (((pres h (ansChain O h)).run O)[i]).2.1).run O = false := by
      simpa using hp
    rw [(hgiant e).1 hga |> he.2, Bool.true_eq_false] at hfalse
    exact hfalse
  · intro hall p hp
    obtain ⟨i, hi2, rfl⟩ := List.mem_iff_getElem.1 hp
    by_cases hc : C < (((pres h (ansChain O h)).run O)[i]).2.2
    · rw [if_pos hc]
      obtain ⟨α, hα⟩ := exists_root_of_irreducible hm hirr
      obtain ⟨hhead, hlast, hchain⟩ := hO.landauMiller h hm hirr α hα
      change (chainFields (ansChain O h) α).getLast? = some ℚ⟮α⟯ at hlast
      change List.IsChain (fun A B => A ⋖ B) (chainFields (ansChain O h) α) at hchain
      have hi' : i + 1 < (chainFields (ansChain O h) α).length := by rw [hcl, ← hlen]; omega
      have hcov := hchain.getElem i hi'
      have hαint : IsIntegral ℚ α :=
        ⟨fQ h, hm.map _, aeval_eq_zero_of_mem_rootSet hα⟩
      haveI : FiniteDimensional ℚ ℚ⟮α⟯ := adjoin.finiteDimensional hαint
      have hlast' : (chainFields (ansChain O h) α)[(chainFields (ansChain O h) α).length - 1] =
          ℚ⟮α⟯ := by
        have := hlast
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at this
        exact Option.some_injective _ this
      have hle : (chainFields (ansChain O h) α)[i + 1] ≤ ℚ⟮α⟯ :=
        hlast' ▸ chain_le hchain (i + 1) _ (by omega) (by omega)
      haveI : FiniteDimensional ℚ (chainFields (ansChain O h) α)[i + 1] :=
        FiniteDimensional.of_injective (inclusion hle).toLinearMap (inclusion hle).injective
      obtain ⟨β, hβ⟩ := exists_gen hcov.le
      obtain ⟨-, -, -, -, hlayer⟩ := hpres i hi2
      obtain ⟨hdegβ, hgiant⟩ := hlayer α hα β hi' hβ
      obtain ⟨e, he⟩ := htest i hi2 hc
      have hng := hall α hα i hi' β hβ (by rw [hdegβ]; exact hc)
      have : (giant (((pres h (ansChain O h)).run O)[i]).1
          (((pres h (ansChain O h)).run O)[i]).2.1).run O = false := by
        cases hb : (giant (((pres h (ansChain O h)).run O)[i]).1
          (((pres h (ansChain O h)).run O)[i]).2.1).run O
        · rfl
        · exact absurd ((hgiant e).2 (he.1 hb)) hng
      rw [this]; rfl
    · rw [if_neg hc]; rfl

/-- **Cost of the check**: polynomial in the size of `h`. -/
theorem check13_cost {pres : ChainPresProg} {giant : NFData → NFPoly → GProg Bool}
    (hP : IsChainPresAlg pres) (hG : IsGiantTestRelAlg giant) {O : GOracle} (hO : Level0Spec O)
    (hS : AnsSizeBound O) (C : ℕ) :
    ∃ K : ℕ, ∀ h : ℤ[X], (check13 pres giant C h).cost O ≤ K * (polySize h + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨K₁, hK₁⟩ := (hP O hO).2 hS
  obtain ⟨K₂, hK₂⟩ := (hG O hO).2 hS
  set E := K₀ + K₁ + K₁ * K₂
  set A := K₀ + K₁ + K₁ * (K₂ * (K₁ + 2) ^ K₂) + K₁ * (K₀ * 3 ^ K₀)
  refine ⟨A + E, fun h => ?_⟩
  obtain ⟨hc₁, hlen, hsz⟩ := hK₁ h
  set T := polySize h + 2 with hT
  have hT1 : 1 ≤ T := by omega
  set ps := (pres h (ansChain O h)).run O
  -- the pieces
  have hask : (ask (.subfieldChain h) : GProg _).cost O ≤ K₀ * T ^ K₀ := by
    rw [Prog.cost_ask]; exact hK₀ _
  have hbody : ∀ p ∈ ps, ((if C < p.2.2 then giant p.1 p.2.1 else pure false : GProg Bool)).cost O ≤
      K₂ * ((K₁ + 2) ^ K₂ * T ^ (K₁ * K₂)) := by
    intro p hp
    have hgc : (giant p.1 p.2.1).cost O ≤ K₂ * ((K₁ + 2) ^ K₂ * T ^ (K₁ * K₂)) := by
      refine (hK₂ p.1 p.2.1).trans (Nat.mul_le_mul_left _ ?_)
      have h1 : p.2.1.length ^ 6 * p.1.μ.natDegree + p.1.size + p.2.1.size + 2 ≤
          (K₁ + 2) * T ^ K₁ := by
        have := hsz p hp
        have hTK : 1 ≤ T ^ K₁ := Nat.one_le_pow _ _ (by omega)
        calc p.2.1.length ^ 6 * p.1.μ.natDegree + p.1.size + p.2.1.size + 2
            ≤ K₁ * T ^ K₁ + 2 * T ^ K₁ := Nat.add_le_add this (by omega)
          _ = (K₁ + 2) * T ^ K₁ := by ring
      calc (p.2.1.length ^ 6 * p.1.μ.natDegree + p.1.size + p.2.1.size + 2) ^ K₂
          ≤ ((K₁ + 2) * T ^ K₁) ^ K₂ := Nat.pow_le_pow_left h1 _
        _ = (K₁ + 2) ^ K₂ * T ^ (K₁ * K₂) := by rw [mul_pow, ← pow_mul]
    split_ifs
    · exact hgc
    · simp
  have hmap := Prog.cost_mapM_le (O := O) _ ps hbody
  have hstep : (stepAll (ps.map fun p => (if C < p.2.2 then giant p.1 p.2.1 else pure false :
      GProg Bool).run O) fun b => !b).cost O ≤ ps.length * (K₀ * 3 ^ K₀) := by
    rw [cost_stepAll, List.length_map]
    exact Nat.mul_le_mul_left _ (hK₀ _)
  have htot : (check13 pres giant C h).cost O ≤ K₀ * T ^ K₀ + K₁ * T ^ K₁ +
      ps.length * (K₂ * ((K₁ + 2) ^ K₂ * T ^ (K₁ * K₂))) + ps.length * (K₀ * 3 ^ K₀) := by
    simp only [check13, Prog.cost_bind, Prog.run_bind, Prog.run_ask, Prog.run_mapM, Prog.cost_ask]
    have e1 : O.cost (Query.subfieldChain h) ≤ K₀ * T ^ K₀ := hK₀ _
    exact le_trans (Nat.add_le_add e1 (Nat.add_le_add hc₁ (Nat.add_le_add hmap hstep)))
      (le_of_eq (by ring))
  have hTE : ∀ e, e ≤ E → T ^ e ≤ T ^ E := fun e he => Nat.pow_le_pow_right hT1 he
  have hlen' : ps.length ≤ K₁ * T ^ K₁ := hlen
  have hK0E : K₀ ≤ E := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  have hK1E : K₁ ≤ E := Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  have hK12E : K₁ + K₁ * K₂ ≤ E := Nat.add_le_add_right (Nat.le_add_left K₁ K₀) (K₁ * K₂)
  calc (check13 pres giant C h).cost O
      ≤ K₀ * T ^ K₀ + K₁ * T ^ K₁ + ps.length * (K₂ * ((K₁ + 2) ^ K₂ * T ^ (K₁ * K₂))) +
          ps.length * (K₀ * 3 ^ K₀) := htot
    _ ≤ K₀ * T ^ E + K₁ * T ^ E + K₁ * T ^ K₁ * (K₂ * ((K₁ + 2) ^ K₂ * T ^ (K₁ * K₂))) +
          K₁ * T ^ E * (K₀ * 3 ^ K₀) := by
        gcongr
        all_goals first
          | exact hK0E | exact hK1E | exact hlen'
          | exact hlen'.trans (Nat.mul_le_mul_left _ (hTE _ hK1E))
    _ = K₀ * T ^ E + K₁ * T ^ E + K₁ * (K₂ * (K₁ + 2) ^ K₂) * T ^ (K₁ + K₁ * K₂) +
          K₁ * (K₀ * 3 ^ K₀) * T ^ E := by rw [pow_add]; ring
    _ ≤ K₀ * T ^ E + K₁ * T ^ E + K₁ * (K₂ * (K₁ + 2) ^ K₂) * T ^ E +
          K₁ * (K₀ * 3 ^ K₀) * T ^ E := by
        gcongr
    _ = A * T ^ E := by ring
    _ ≤ (A + E) * T ^ (A + E) :=
        Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.pow_le_pow_right hT1 (Nat.le_add_left _ _))

/-! ### Proposition 1.3 -/

/-- **Proposition 1.3 (`IsProp13Alg`).** Given the layer presentations (`IsChainPresAlg`) and the
relative giant test (`IsGiantTestRelAlg`, Theorem 2.4 over number fields): under the literature, for
`C ≥ 7`, `|Gal(h)| ≤ 2^{2C(k+1)}` under the chain hypothesis, `prop13Prog C` computes `Gal(h)` in time
`2^{O_C(k)} poly(size)`, and `check13 C` decides the hypothesis for the Landau–Miller chain in
polynomial time. -/
theorem prop13_isProp13Alg {pres : ChainPresProg} {giant : NFData → NFPoly → GProg Bool}
    (hP : IsChainPresAlg pres) (hG : IsGiantTestRelAlg giant) :
    IsProp13Alg prop13Prog (check13 pres giant) := by
  intro hL C hC
  refine ⟨⟨2 * C, fun h ℓ hm hirr hyp => prop13_galLab_bound hL.maroti (by omega) ℓ hm hirr hyp⟩,
    fun O hO => ⟨fun h a ℓ hg hyp => prop13Prog_correct hO hL.maroti (by omega) hg hyp,
      fun hS => prop13Prog_cost hO hS C (by omega)⟩,
    fun O hO => ⟨fun hsix h hm hirr => check13_correct hP hG hO hsix hC h hm hirr,
      fun hS => check13_cost hP hG hO hS C⟩⟩

/-- **`Prop13Spec`** under `SizeHyp`. -/
theorem prop13Spec_of {pres : ChainPresProg} {giant : NFData → NFPoly → GProg Bool}
    (hP : IsChainPresAlg pres) (hG : IsGiantTestRelAlg giant) (hS : SizeHyp) : Prop13Spec :=
  prop13_of (prop13_isProp13Alg hP hG) hS

end GaloisGroups.E2E.TowersField

import Mathlib
import GaloisGroups.E2E.TowersField.Thm62c
import GaloisGroups.E2E.TowersField.Cor63
import GaloisGroups.E2E.TowersField.PropWTowers
import GaloisGroups.E2E.TowersField.ThmBProg
import GaloisGroups.E2E.TowersField.Prop13Prog

/-!
# The contracts of WP-8b: `TowerSpecs`, `ThmBSpec`, `Prop13Spec`

`TowerSpecs` bundles the field side of Section 6 for a quadratic tower `T` over `ℚ` inside a finite
Galois extension `L` (in the paper `L ⊂ ℂ` is the Galois closure of `K_r`):

1. Corollary 6.1 for the tower (levels from square-independence of the norms `D_j`);
2. Theorem 6.2 (a): at a maximal level with `R_{j+1} ≠ 0`, `R_{j+1} = V_{dim R}` and
   `[L_{j+1} : ℚ] = |W_j| 2^{2^j - dim R}`;
3. Theorem 6.2 (b): the orbit products `θ_Z` are fixed by the stabilizer of `Z`, and `g(√θ_Z) = ±√θ_Z`
   with the sign given by the parity of the flips over `Z`;
4. Theorem 6.2 (c): the scan with a correct layer test returns `(dim R_{n+1}, [L_{n+1} : ℚ])`; with layer
   data satisfying `LayerDataOK` the layer test is correct and the scan costs `K j_max 2^t (s+2)^K`;
   the fields `F_S` have degree `≤ (2^r)^{2C}`;
5. Corollary 6.3 (b), (c);
6. Proposition W for towers: `treeW r ≤ W_{r+1}`, realization of `G_1, G_2` under Šafarevič, and the
   fixed field of a separating relation.

`thmBSpec_wp8b` and `prop13Spec_wp8b` give `ThmBSpec` and `Prop13Spec` from the programs of this package
under the contracts `IsSqTestAlg`, `IsChainPresAlg`, `IsGiantTestRelAlg` and `SizeHyp`.
-/

namespace GaloisGroups.E2E.TowersField

open IntermediateField Polynomial GaloisGroups GaloisGroups.E2E

/-- **`TowerSpecs`**: the field side of Section 6 and Proposition W for quadratic towers over `ℚ`. -/
def TowerSpecs : Prop :=
  -- Corollary 6.1 for towers
  (∀ (L : Type) [Field L] [Algebra ℚ L] [Normal ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
      (r : ℕ) (T : QTower ℚ L r),
      (T.IsMaximalLevel r ↔ SqIndep r T.Dseq) ∧
        ∀ j < r, T.IsMaximalLevel j → SqIndep j T.Dseq →
          (T.relDimSeq (j + 1) = 0 ↔ NotInSqSpan j T.Dseq)) ∧
  -- Theorem 6.2 (a)
  (∀ (L : Type) [Field L] [Algebra ℚ L] [Normal ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
      (r : ℕ) (T : QTower ℚ L r) (j : ℕ) (hj : j < r), T.IsMaximalLevel j → T.relMod j hj ≠ ⊥ →
      1 ≤ Module.finrank (ZMod 2) (T.relMod j hj) ∧
        T.relMod j hj = Vspan j (Module.finrank (ZMod 2) (T.relMod j hj)) ∧
        Module.finrank ℚ (T.Lc (j + 1)) =
          Nat.card (wreathW j) * 2 ^ (2 ^ j - Module.finrank (ZMod 2) (T.relMod j hj))) ∧
  -- Theorem 6.2 (b): Kummer generators of orbit parities
  (∀ (L : Type) [Field L] [Algebra ℚ L] [Normal ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
      (r : ℕ) (T : QTower ℚ L r) (i : ℕ) (hi : i < r) (Z : Finset (Fin i → ZMod 2)),
      T.sqrtThetaZ i hi Z ^ 2 = T.thetaZ i hi Z ∧
      (∀ H : Subgroup (L ≃ₐ[ℚ] L), (∀ g ∈ H, ∀ x ∈ Z, T.wperm hi.le g x ∈ Z) →
        T.thetaZ i hi Z ∈ fixedField H) ∧
      ∀ g : L ≃ₐ[ℚ] L, (∀ x ∈ Z, T.wperm hi.le g x ∈ Z) →
        g (T.sqrtThetaZ i hi Z) =
          ((signOf (∑ x ∈ Z, T.flipBit i hi g x) : ℤ) : L) * T.sqrtThetaZ i hi Z) ∧
  -- Theorem 6.2 (c)
  (∀ (L : Type) [Field L] [Algebra ℚ L] [Normal ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
      (r : ℕ) (T : QTower ℚ L r) (O : GOracle), Level0Spec O →
      (∀ (test : ℕ → GProg Bool) (n : ℕ) (hn : n < r) (jmax : ℕ), T.IsMaximalLevel n →
        T.relMod n hn ≠ ⊥ → Module.finrank (ZMod 2) (T.relMod n hn) ≤ jmax → jmax ≤ 2 ^ n →
        T.LayerTestOK test O n hn →
        (thm62cProg test n jmax).run O =
          (Module.finrank (ZMod 2) (T.relMod n hn), Module.finrank ℚ (T.Lc (n + 1)))) ∧
      (∀ (data : LayerData) (n : ℕ) (hn : n < r), T.LayerDataOK data O n hn →
        T.LayerTestOK (layerTest data) O n hn)) ∧
  (∀ O : GOracle, Level0Spec O → ∀ (data : LayerData) (K t sz : ℕ),
    (∀ j, (data j).cost O ≤ K * 2 ^ t * (sz + 2) ^ K ∧ ((data j).run O).2.length ≤ 2 ^ t ∧
      ∀ x ∈ ((data j).run O).2, ((data j).run O).1.size + (sqPoly x).size ≤ K * (sz + 2) ^ K) →
    ∃ K' : ℕ, ∀ n jmax, (thm62cProg (layerTest data) n jmax).cost O ≤
      K' * jmax * 2 ^ t * (sz + 2) ^ K') ∧
  (∀ j C r : ℕ, 2 ≤ j → j ≤ C * r + 1 → 2 ^ (2 ^ Nat.clog 2 j - 1) ≤ (2 ^ r) ^ (2 * C)) ∧
  -- Corollary 6.3 (b), (c)
  (∀ (L : Type) [Field L] [Algebra ℚ L] [Normal ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L]
      (r : ℕ) (T : QTower ℚ L r) (q : ℕ) (hq : q + 2 ≤ r) (u v c : L) (hu : u ∈ T.K q)
      (hv : v ∈ T.K q) (hc : c ∈ T.K q),
      T.s (q + 1) ^ 2 = u + v * T.s q → u ^ 2 - v ^ 2 * T.s q ^ 2 = c ^ 2 →
      Vspan (q + 1) (2 ^ q) ≤ T.relMod (q + 1) (by omega) ∧
      (c + (u + v * T.s q) ≠ 0 → T.IsMaximalLevel (q + 1) → SqIndep (q + 1) T.Dseq →
        (Vspan (q + 1) (2 ^ q + 1) ≤ T.relMod (q + 1) (by omega) ↔
          ∃ w : Fin (q + 1) → ZMod 2, IsSquare (@Algebra.norm ℚ (T.K q) _ _ (T.K q).algebra'
            (⟨T.rho63 q u v c, T.rho63_mem hq hu hv hc⟩ : T.K q) *
              ∏ i : Fin (q + 1), T.Dseq (i + 1) ^ (w i).val)))) ∧
  -- Proposition W for towers
  (∀ r : ℕ, (treeW r).map (leafHom r) ≤ wreathW (r + 1) ∧ IsPGroup 2 (propWG1 r) ∧
    IsPGroup 2 (propWG2 r)) ∧
  (Shafarevich → ∀ r : ℕ,
    (∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
        Nonempty ((L ≃ₐ[ℚ] L) ≃* propWG1 r)) ∧
      ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧
        Nonempty ((L ≃ₐ[ℚ] L) ≃* propWG2 r)) ∧
  (∀ (L : Type) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsGalois ℚ L] (r : ℕ)
      (u : (Fin r → ZMod 2) × ZMod 2 → ZMod 2) (e : (L ≃ₐ[ℚ] L) ≃* treeW r)
      (δ : (Fin r → ZMod 2) × ZMod 2 → L), (∀ g p, g (δ p) = δ ((e g).1 p)) →
      u ∈ Vhigh r → u ∉ Vlow r →
      (∏ p, δ p ^ (u p).val) ∈ fixedField ((stabU u).comap e.toMonoidHom) ∧
        Module.finrank ℚ (fixedField ((stabU u).comap e.toMonoidHom)) = 2 ^ 2 ^ r)

/-- **`TowerSpecs` holds.** -/
theorem towerSpecs : TowerSpecs := by
  refine ⟨fun L _ _ _ _ _ r T => T.cor61_tower,
    fun L _ _ _ _ _ r T j hj hmax hne => T.thm62a_tower j hj hmax hne,
    fun L _ _ _ _ _ r T i hi Z => ⟨T.sqrtThetaZ_sq i hi Z, fun H hZ => T.thetaZ_mem_fixedField i hi Z H hZ,
      fun g hZ => T.kummer_thetaZ i hi Z g hZ⟩,
    fun L _ _ _ _ _ r T O hO => ⟨fun test n hn jmax hmax hne hdim hjmax htest =>
      T.thm62c_run hn hmax hne hdim hjmax htest, fun data n hn h => T.layerTest_ok hO h⟩,
    fun O hO data K t sz h => QTower.thm62c_cost hO h,
    fun j C r hj hjC => fieldS_degree_le hj hjC,
    fun L _ _ _ _ _ r T q hq u v c hu hv hc hδ hN =>
      ⟨T.cor63b hq hu hv hc hδ hN, fun hθ hmax hind => T.cor63c hq hu hv hc hδ hN hθ hmax hind⟩,
    fun r => ⟨treeW_le_wreathW, propWG1_isPGroup, propWG2_isPGroup⟩,
    fun hS r => propW_realized hS,
    fun L _ _ _ _ r u e δ hδ hu hu' => separating_fixedField u e δ hδ hu hu'⟩

/-- **`ThmBSpec`** from `thmBProg` under the square-test contract and `SizeHyp`. -/
theorem thmBSpec_wp8b {sq : SqTestProg} (hsq : IsSqTestAlg sq) (hS : SizeHyp) : ThmBSpec :=
  thmBSpec_of (thmBProg_isThmBAlg hsq) hS

/-- **Theorem B** (parts (a) and (b)) from `thmBProg`. -/
theorem theoremB_wp8b {sq : SqTestProg} (hsq : IsSqTestAlg sq) (hS : SizeHyp) : TheoremB :=
  theoremB_of (theoremBFor_thmBProg hsq) hS

/-- **`Prop13Spec`** from `prop13Prog`, `check13` under the layer-presentation and relative giant-test
contracts and `SizeHyp`. -/
theorem prop13Spec_wp8b {pres : ChainPresProg} {giant : NFData → NFPoly → GProg Bool}
    (hP : IsChainPresAlg pres) (hG : IsGiantTestRelAlg giant) (hS : SizeHyp) : Prop13Spec :=
  prop13Spec_of hP hG hS

end GaloisGroups.E2E.TowersField

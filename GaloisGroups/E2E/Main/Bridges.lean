import Mathlib
import GaloisGroups.E2E.Three.Hering
import GaloisGroups.E2E.Cameron.MarotiArith
import GaloisGroups.E2E.CameronGalois.Bridge
import GaloisGroups.E2E.Towers.ShaWr
import GaloisGroups.E2E.Towers.ShaQ8
import GaloisGroups.E2E.Towers.LiBound
import GaloisGroups.E2E.Interface.Statements

/-!
# Bridges between parallel definitions

The packages state some hypotheses and definitions in their own forms. Each final theorem assumes
the interface's form (`E2E.Interface.Literature`, `E2E.Interface.Cheb`, `E2E.Interface.Contracts`),
and the bridges below derive the packages' forms from it, so every cited result enters once.

* Hering: `heringEven_of_literature` (the field `heringEven` of `Literature` is the three-transitive
  package's `HeringEven`); `heringTheorem_two_of_even` (`HeringTheoremEven` implies the case `p = 2`
  of `HeringTheorem`, so it refines that case).
* Maróti: `marotiTheorem_cameron` (the interface's `MarotiTheorem` gives the cameron package's).
  Sabidussi, Imrich–Miller, `AutAlternating` and Definition 2.6 are bridged by the cameron package
  (`sabidussi_of_E2E`, `imrichMiller_of_E2E`, `autAlternating_of_E2E`, `isCameron_of_E2E`).
* Cocycles: `shaCycVanishesM_iff` (`ShaCycVanishesM ↔ ShaCycZero`; the cocycle and coboundary
  predicates of the interface and of the towers package have the same bodies);
  `detects_iff`, `ademMilgram_towers`, `kunneth_towers` (detection).
* `li_eq`: the logarithmic integrals of the interface and of the towers package agree.
* `five_pow_le_card`: the degree of a Cameron group with `m ≥ 5` is at least `5^r` (Theorem 1.1).
-/

namespace GaloisGroups.E2E

open Equiv MulAction

/-! ### Hering's theorem -/

/-- The characteristic-2 Hering hypothesis of the three-transitive package, from `Literature`. -/
theorem heringEven_of_literature (h : Literature) : HeringEven := h.heringEven

/-- `HeringTheoremEven` implies the case `p = 2` of `HeringTheorem`: the `G₂` class (order dividing
the bound) and the exceptional class (`m = 4`, `2^4 ≤ 3481`) fall into the corresponding disjuncts. -/
theorem heringTheorem_two_of_even (h : HeringTheoremEven) (m : ℕ)
    (G₀ : Subgroup (Perm (Fin m → ZMod 2))) (hG : G₀ ≤ GLV (ZMod 2) (Fin m → ZMod 2))
    (htr : ∀ v w : Fin m → ZMod 2, v ≠ 0 → w ≠ 0 → ∃ g ∈ G₀, g v = w) :
    ∃ f a : ℕ, 1 ≤ f ∧ 1 ≤ a ∧ f * a = m ∧
      ∃ ι : (Fin m → ZMod 2) ≃+ (Fin a → GaloisField 2 f),
        (a = 1 ∧ G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
            GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f)) ∨
        (2 ≤ a ∧ SLV (GaloisField 2 f) (Fin a → GaloisField 2 f) ≤
            G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
          G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
            GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f)) ∨
        (4 ≤ a ∧ Even a ∧ ∃ B : LinearMap.BilinForm (GaloisField 2 f) (Fin a → GaloisField 2 f),
          B.IsAlt ∧ B.Nondegenerate ∧
          Sp (GaloisField 2 f) (Fin a → GaloisField 2 f) B ≤
            G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
          G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
            GammaSp (GaloisField 2 f) (Fin a → GaloisField 2 f) B) ∨
        (a = 6 ∧ 2 = 2 ∧
          Nat.card G₀ ≤ (2 ^ f) ^ 6 * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1) * (2 ^ f - 1) * f) ∨
        2 ^ m ≤ 3481 := by
  obtain ⟨f, a, hf, ha, hfa, ι, hc⟩ := h m G₀ hG htr
  refine ⟨f, a, hf, ha, hfa, ι, ?_⟩
  rcases hc with h1 | h2 | h3 | ⟨h6, -, hdvd⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl h3))
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, rfl, Nat.le_of_dvd ?_ hdvd⟩)))
    have hq : 2 ≤ 2 ^ f := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) hf
    have h1 : 1 ≤ (2 ^ f) ^ 6 - 1 := by
      have : 2 ^ 6 ≤ (2 ^ f) ^ 6 := Nat.pow_le_pow_left hq 6
      omega
    have h2 : 1 ≤ (2 ^ f) ^ 2 - 1 := by
      have : 2 ^ 2 ≤ (2 ^ f) ^ 2 := Nat.pow_le_pow_left hq 2
      omega
    have h3 : 1 ≤ 2 ^ f - 1 := by omega
    have h0 : 0 < (2 ^ f) ^ 6 := by positivity
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h0 (by omega)) (by omega)) (by omega))
      (by omega)
  · subst h4
    exact Or.inr (Or.inr (Or.inr (Or.inr (by norm_num))))

/-! ### Maróti's theorem -/

/-- **Maróti's theorem**, the interface's form to the cameron package's form. -/
theorem marotiTheorem_cameron (h : MarotiTheorem) : _root_.GaloisGroups.MarotiTheorem := by
  intro Ω _ _ G hG
  rcases h Ω G hG with h1 | ⟨m, k, r, hC⟩ | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨m, k, r, _root_.GaloisGroups.isCameron_of_E2E hC⟩)
  · exact Or.inr (Or.inr (Or.inl h3))
  · exact Or.inr (Or.inr (Or.inr h4))

/-! ### Cocycles and detection -/

section Cocycles

variable {G : Type*} [Group G]

theorem isCocycle2M_iff (f : G × G → ZMod 2) : IsCocycle2M f ↔ _root_.GaloisGroups.IsCocycleT f :=
  Iff.rfl

theorem isCoboundaryOnM_iff (H : Subgroup G) (f : G × G → ZMod 2) :
    IsCoboundaryOnM H f ↔ _root_.GaloisGroups.IsCoboundaryOnT H f :=
  Iff.rfl

/-- `Ш_cyc = 0` in the interface's form and in the towers package's form. -/
theorem shaCycVanishesM_iff : ShaCycVanishesM G ↔ _root_.GaloisGroups.ShaCycZero G := by
  refine forall_congr' fun f => imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  exact _root_.GaloisGroups.isCoboundaryT_iff_on_top.symm

end Cocycles

section Detection

/-- An interface test homomorphism as a towers test homomorphism. -/
def testHomT {G : Type} [Group G] (T : TestHom G) : _root_.GaloisGroups.TestHom G :=
  { E := T.E, φ := T.φ }

/-- A towers test homomorphism as an interface test homomorphism. -/
def testHomE {G : Type} [Group G] (T : _root_.GaloisGroups.TestHom G) : TestHom G :=
  { E := T.E, φ := T.φ }

theorem detects_iff {G : Type} [Group G] {ι : Type} (S : ι → TestHom G) :
    Detects S ↔ _root_.GaloisGroups.Detects (fun i => testHomT (S i)) := by
  constructor
  · intro h
    refine ⟨h.nonempty, h.deg1, fun f hf hcob => ?_⟩
    exact _root_.GaloisGroups.isCoboundaryT_iff_on_top.2
      (h.deg2 f hf fun i => _root_.GaloisGroups.isCoboundaryT_iff_on_top.1 (hcob i))
  · intro h
    refine ⟨h.nonempty, h.deg1, fun f hf hcob => ?_⟩
    exact _root_.GaloisGroups.isCoboundaryT_iff_on_top.1
      (h.deg2 f hf fun i => _root_.GaloisGroups.isCoboundaryT_iff_on_top.2 (hcob i))

theorem detects_iff' {G : Type} [Group G] {ι : Type} (S : ι → _root_.GaloisGroups.TestHom G) :
    Detects (fun i => testHomE (S i)) ↔ _root_.GaloisGroups.Detects S :=
  detects_iff _

/-- **Künneth detection**, the interface's form to the towers package's form. -/
theorem kunneth_towers (h : KunnethDetection) : _root_.GaloisGroups.KunnethDetection := by
  intro A B _ _ _ _ ι κ SA SB hA hB
  exact (detects_iff _).1 (h A B ι κ (fun i => testHomE (SA i)) (fun j => testHomE (SB j))
    ((detects_iff' SA).2 hA) ((detects_iff' SB).2 hB))

/-- **Adem–Milgram detection**, the interface's form to the towers package's form. -/
theorem ademMilgram_towers (h : AdemMilgramDetection) :
    _root_.GaloisGroups.AdemMilgramDetection := by
  intro r
  obtain ⟨T, ι, hT, hD⟩ := h r
  refine ⟨testHomT T, ι, hT, ?_⟩
  have hD' := (detects_iff _).1 hD
  have heq : (fun b => testHomT (pairFamily T ⟨wreathW r × wreathW r, ι⟩ b)) =
      _root_.GaloisGroups.pairFamily (testHomT T) ⟨wreathW r × wreathW r, ι⟩ := by
    funext b
    cases b <;> rfl
  rw [heq] at hD'
  exact hD'

end Detection

/-! ### Theorem 6.4 -/

/-- **Theorem 6.4** (`ShaCycSpec`): `Ш_cyc = 0` for elementary abelian `2`-groups, cyclic groups and
`W_r` (under Adem–Milgram and Künneth detection); `Ш_cyc(C_{2^a} × C_{2^b}) ≠ 0` for `a ≥ 2`,
`b ≥ 1`; every class of `Q_8` restricts to coboundaries on the cyclic subgroups. -/
theorem shaCycSpec_proof : ShaCycSpec := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro E _ _ hsq
    rw [shaCycVanishesM_iff]
    have hmul : ∀ x : E, x * x = 1 := fun x => by rw [← pow_two]; exact hsq x
    have hinv : ∀ x : E, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (hmul x)
    refine _root_.GaloisGroups.shaCycZero_of_elementary ⟨fun x y => ?_, hmul⟩
    calc x * y = (x * y)⁻¹ := (hinv _).symm
      _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
      _ = y * x := by rw [hinv, hinv]
  · intro C _ _ hC
    rw [shaCycVanishesM_iff]
    obtain ⟨g, hg⟩ := IsCyclic.exists_zpow_surjective (G := C)
    exact _root_.GaloisGroups.shaCycZero_of_cyclic' g fun x => Subgroup.mem_zpowers_iff.2 (hg x)
  · intro hAM hK r
    rw [shaCycVanishesM_iff]
    exact _root_.GaloisGroups.sha_W (ademMilgram_towers hAM) (kunneth_towers hK) r
  · intro a b ha hb
    rw [shaCycVanishesM_iff]
    exact _root_.GaloisGroups.not_shaCycZero_prod ha (by omega)
  · exact _root_.GaloisGroups.sha_Q8

/-- **Theorem 6.4.** -/
theorem theorem64 : Theorem64 := shaCycSpec_proof

/-! ### The logarithmic integral -/

theorem li_eq : _root_.GaloisGroups.Li = Li := rfl

/-! ### Cameron groups -/

theorem self_le_choose_of {m k : ℕ} (hk : 1 ≤ k) (h : 2 * k < m) : m ≤ m.choose k := by
  induction k with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact (ih hj (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

/-- **Theorem 1.1, the bound on `r`**: a Cameron group of type `(m, k, r)` with `m ≥ 5` has degree
at least `5^r`. -/
theorem five_pow_le_card (Ω : Type) [Fintype Ω] (G : Subgroup (Perm Ω)) (m k r : ℕ)
    (h : IsCameron G m k r) (hm : 5 ≤ m) : 5 ^ r ≤ Fintype.card Ω := by
  have hc := _root_.GaloisGroups.card_of_isCameron (_root_.GaloisGroups.isCameron_of_E2E h)
  rw [hc]
  exact Nat.pow_le_pow_left (hm.trans (self_le_choose_of h.1 h.2.1)) r

end GaloisGroups.E2E

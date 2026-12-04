import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.F2LKSpace.GrassCliques

/-!
# Family `F2.L`: Completeness of `CoreHelpers.grassStep`

Proves:
1. `f2L_isPrimeB_of_prime`, `isPrimePowerB_of_prime_pow`, `f2L_nodup_eraseDups`.
2. `splitTwoCliquesB_of_disjoint_cliques`: exact two-clique decomposition of `R = C(e) \ L'(e)`.
3. `exists_edge_of_pred_subspace`: every `(k - 1)`-space is the intersection of two adjacent `k`-spaces.
4. `grassStep_complete`: on any `CompGraph m` isomorphic to `J_q(d, k)` (`2 ≤ k`, `2 * k < d`),
   `CoreHelpers.grassStep G` recovers `(q, S, G')` with `G' ≅ J_q(d, k - 1)`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open scoped LinearAlgebra.Projectivization

noncomputable section F2LGrassStep

theorem f2L_canonFinList_mem {m : ℕ} (L : List (Fin m)) (x : Fin m) :
    x ∈ canonFinList L ↔ x ∈ L := by
  simp [canonFinList]

theorem f2L_canonFinList_nodup {m : ℕ} (L : List (Fin m)) : (canonFinList L).Nodup :=
  (List.nodup_finRange m).filter _

theorem f2L_canonFinList_eq_iff {m : ℕ} (A B : List (Fin m)) :
    canonFinList A = canonFinList B ↔ ∀ x : Fin m, x ∈ A ↔ x ∈ B := by
  constructor
  · intro h x; have := congrArg (x ∈ ·) h; simpa [f2L_canonFinList_mem] using this
  · intro h; simp only [canonFinList]; congr 1; funext x; simp [h x]

theorem f2L_canonFinList_length_eq_card {m : ℕ} (L : List (Fin m)) :
    (canonFinList L).length = (Finset.univ.filter fun x : Fin m => x ∈ L).card := by
  rw [← List.toFinset_card_of_nodup (f2L_canonFinList_nodup L)]
  congr 1; ext x; simp [f2L_canonFinList_mem]

private theorem f2L_nodup_eraseDups_aux {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ n : ℕ, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup
  | _, [], _ => by simp
  | 0, _ :: _, h => by simp at h
  | n + 1, a :: l, h => by
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun ha => ?_, f2L_nodup_eraseDups_aux n _
      (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩
    rw [List.mem_eraseDups, List.mem_filter] at ha
    simp at ha

theorem f2L_nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup :=
  f2L_nodup_eraseDups_aux l.length l le_rfl

theorem f2L_isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases h2 : d < 2
  · exact Or.inl h2
  · right; intro hmod
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

theorem isPrimePowerB_of_prime_pow {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    isPrimePowerB (p ^ e) = true := by
  have hp2 : 2 ≤ p := hp.two_le
  have hpe2 : 2 ≤ p ^ e := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hp_le : p ≤ p ^ e := Nat.le_self_pow (by omega) p
  have he_le : e ≤ p ^ e := (Nat.lt_pow_self hp.one_lt).le
  simp only [isPrimePowerB, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
    List.mem_range, beq_iff_eq]
  exact ⟨hpe2, p, by omega, f2L_isPrimeB_of_prime hp, e, by omega, he, rfl⟩

/-- `splitTwoCliquesB` recovers the exact two-clique partition when `R` is a disjoint union
of two nonempty cliques `P₁` and `P₂` with no cross-edges. -/
theorem splitTwoCliquesB_of_disjoint_cliques {m : ℕ} (G : CompGraph m) (R : List (Fin m))
    (P₁ P₂ : Fin m → Prop)
    (hcover : ∀ x ∈ R, P₁ x ∨ P₂ x)
    (hdisj : ∀ x ∈ R, ¬ (P₁ x ∧ P₂ x))
    (hne₁ : ∃ x ∈ R, P₁ x) (hne₂ : ∃ x ∈ R, P₂ x)
    (hcl₁ : ∀ x ∈ R, ∀ y ∈ R, P₁ x → P₁ y → x ≠ y → G.adj x y = true)
    (hcl₂ : ∀ x ∈ R, ∀ y ∈ R, P₂ x → P₂ y → x ≠ y → G.adj x y = true)
    (hno : ∀ x ∈ R, ∀ y ∈ R, P₁ x → P₂ y → G.adj x y = false ∧ G.adj y x = false) :
    ∃ K₁ K₂ : List (Fin m), splitTwoCliquesB G R = some (K₁, K₂) ∧
      ((∀ x, x ∈ K₁ ↔ x ∈ R ∧ P₁ x) ∧ (∀ x, x ∈ K₂ ↔ x ∈ R ∧ P₂ x) ∨
       (∀ x, x ∈ K₁ ↔ x ∈ R ∧ P₂ x) ∧ (∀ x, x ∈ K₂ ↔ x ∈ R ∧ P₁ x)) := by
  cases hR : R with
  | nil => obtain ⟨x, hx, _⟩ := hne₁; rw [hR] at hx; cases hx
  | cons a₀ rest =>
    rw [hR] at hcover hdisj hne₁ hne₂ hcl₁ hcl₂ hno
    have ha₀_mem : a₀ ∈ a₀ :: rest := List.mem_cons_self
    set K₁ := (a₀ :: rest).filter fun x => x == a₀ || G.adj a₀ x
    set K₂ := (a₀ :: rest).filter fun x => !(x == a₀ || G.adj a₀ x)
    have hcase : ∀ (Q₁ Q₂ : Fin m → Prop),
        (∀ x ∈ a₀ :: rest, Q₁ x ∨ Q₂ x) →
        (∀ x ∈ a₀ :: rest, ¬ (Q₁ x ∧ Q₂ x)) →
        (∃ x ∈ a₀ :: rest, Q₁ x) → (∃ x ∈ a₀ :: rest, Q₂ x) →
        (∀ x ∈ a₀ :: rest, ∀ y ∈ a₀ :: rest, Q₁ x → Q₁ y → x ≠ y → G.adj x y = true) →
        (∀ x ∈ a₀ :: rest, ∀ y ∈ a₀ :: rest, Q₂ x → Q₂ y → x ≠ y → G.adj x y = true) →
        (∀ x ∈ a₀ :: rest, ∀ y ∈ a₀ :: rest, Q₁ x → Q₂ y → G.adj x y = false) →
        Q₁ a₀ →
        splitTwoCliquesB G (a₀ :: rest) = some (K₁, K₂) ∧
          (∀ x, x ∈ K₁ ↔ x ∈ a₀ :: rest ∧ Q₁ x) ∧ (∀ x, x ∈ K₂ ↔ x ∈ a₀ :: rest ∧ Q₂ x) := by
      intro Q₁ Q₂ hcov hd h1 h2 hc1 hc2 hn hQ1a
      have hK1 : ∀ x, x ∈ K₁ ↔ x ∈ a₀ :: rest ∧ Q₁ x := fun x => by
        simp only [K₁, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
        constructor
        · rintro ⟨hx, rfl | hadj⟩
          · exact ⟨hx, hQ1a⟩
          · refine ⟨hx, ?_⟩
            rcases hcov x hx with hq1 | hq2
            · exact hq1
            · rw [hn a₀ ha₀_mem x hx hQ1a hq2] at hadj; cases hadj
        · rintro ⟨hx, hqx⟩
          refine ⟨hx, ?_⟩
          by_cases hxa : x = a₀
          · exact Or.inl hxa
          · exact Or.inr (hc1 a₀ ha₀_mem x hx hQ1a hqx (Ne.symm hxa))
      have hK2 : ∀ x, x ∈ K₂ ↔ x ∈ a₀ :: rest ∧ Q₂ x := fun x => by
        simp only [K₂, List.mem_filter, Bool.not_eq_true', Bool.or_eq_false_iff,
          beq_eq_false_iff_ne, ne_eq]
        constructor
        · rintro ⟨hx, hne, hadj⟩
          refine ⟨hx, ?_⟩
          rcases hcov x hx with hq1 | hq2
          · rw [hc1 a₀ ha₀_mem x hx hQ1a hq1 (Ne.symm hne)] at hadj; cases hadj
          · exact hq2
        · rintro ⟨hx, hqx⟩
          have hne : x ≠ a₀ := fun h => hd a₀ ha₀_mem ⟨hQ1a, h ▸ hqx⟩
          exact ⟨hx, hne, hn a₀ ha₀_mem x hx hQ1a hqx⟩
      have hK1_ne : (!K₁.isEmpty) = true := by
        obtain ⟨x, hx, hqx⟩ := h1
        have hxm : x ∈ K₁ := (hK1 x).2 ⟨hx, hqx⟩
        cases hK : K₁ with
        | nil => rw [hK] at hxm; cases hxm
        | cons _ _ => rfl
      have hK2_ne : (!K₂.isEmpty) = true := by
        obtain ⟨x, hx, hqx⟩ := h2
        have hxm : x ∈ K₂ := (hK2 x).2 ⟨hx, hqx⟩
        cases hK : K₂ with
        | nil => rw [hK] at hxm; cases hxm
        | cons _ _ => rfl
      have hclK1 : isCliqueB G K₁ = true := by
        simp only [isCliqueB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
        intro x hx y hy
        by_cases hxy : x = y
        · exact Or.inl hxy
        · exact Or.inr (hc1 x ((hK1 x).1 hx).1 y ((hK1 y).1 hy).1 ((hK1 x).1 hx).2 ((hK1 y).1 hy).2 hxy)
      have hclK2 : isCliqueB G K₂ = true := by
        simp only [isCliqueB, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
        intro x hx y hy
        by_cases hxy : x = y
        · exact Or.inl hxy
        · exact Or.inr (hc2 x ((hK2 x).1 hx).1 y ((hK2 y).1 hy).1 ((hK2 x).1 hx).2 ((hK2 y).1 hy).2 hxy)
      have hnoK : (K₁.all fun x => K₂.all fun y => !G.adj x y) = true := by
        simp only [List.all_eq_true, Bool.not_eq_true']
        intro x hx y hy
        exact hn x ((hK1 x).1 hx).1 y ((hK2 y).1 hy).1 ((hK1 x).1 hx).2 ((hK2 y).1 hy).2
      refine ⟨?_, hK1, hK2⟩
      simp only [splitTwoCliquesB]
      change (if !K₁.isEmpty && !K₂.isEmpty && isCliqueB G K₁ && isCliqueB G K₂ &&
          K₁.all (fun x => K₂.all fun y => !G.adj x y) then some (K₁, K₂) else none) = some (K₁, K₂)
      rw [hK1_ne, hK2_ne, hclK1, hclK2, hnoK]; rfl
    rcases hcover a₀ ha₀_mem with hP1a | hP2a
    · obtain ⟨hs, h1, h2⟩ := hcase P₁ P₂ hcover hdisj hne₁ hne₂ hcl₁ hcl₂
        (fun x hx y hy h1 h2 => (hno x hx y hy h1 h2).1) hP1a
      exact ⟨K₁, K₂, hs, Or.inl ⟨h1, h2⟩⟩
    · obtain ⟨hs, h1, h2⟩ := hcase P₂ P₁ (fun x hx => (hcover x hx).symm)
        (fun x hx ⟨a, b⟩ => hdisj x hx ⟨b, a⟩) hne₂ hne₁ hcl₂ hcl₁
        (fun x hx y hy h2 h1 => (hno y hy x hx h1 h2).2) hP2a
      exact ⟨K₁, K₂, hs, Or.inr ⟨h1, h2⟩⟩

/-- Every `(k - 1)`-space is the intersection of two adjacent `k`-spaces (when `k + 1 ≤ d`). -/
theorem exists_edge_of_pred_subspace {K : Type*} [Field K] [Finite K] {d k : ℕ}
    (hk : 1 ≤ k) (hkd : k + 1 ≤ d) (W₀ : KSubspace K d (k - 1)) :
    ∃ U W : KSubspace K d k, grassAdj U W ∧ U.1 ⊓ W.1 = W₀.1 := by
  have hcard := card_star_eq (K := K) hk (by omega) W₀
  have hq2 : 2 ≤ Nat.card K := by
    let _ : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card
  have hge3 : 3 ≤ qBinom (Nat.card K) (d - k + 1) 1 := by
    have h2 : qBinom (Nat.card K) 2 1 ≤ qBinom (Nat.card K) (d - k + 1) 1 :=
      (qBinom_one_strictMono hq2).monotone (by omega)
    rw [qBinom_one_eq, Finset.sum_range_succ, Finset.sum_range_succ] at h2
    simp at h2; omega
  have h1lt : 1 < Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 } := by omega
  let _ : Fintype { X : KSubspace K d k // W₀.1 ≤ X.1 } := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at h1lt
  obtain ⟨⟨U, hU⟩, ⟨W, hW⟩, hne⟩ := Fintype.one_lt_card_iff.1 h1lt
  have hUWne : U ≠ W := fun h => hne (Subtype.ext h)
  have hle : W₀.1 ≤ U.1 ⊓ W.1 := le_inf hU hW
  have hlt : U.1 ⊓ W.1 < U.1 := lt_of_le_of_ne inf_le_left fun heq => by
    have : U.1 ≤ W.1 := heq ▸ inf_le_right
    exact hUWne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq this (by rw [U.2, W.2])))
  have hlo := Submodule.finrank_mono hle
  have hhi := Submodule.finrank_lt_finrank_of_lt hlt
  rw [W₀.2] at hlo; rw [U.2] at hhi
  have hdim : Module.finrank K (U.1 ⊓ W.1 : Submodule K (Fin d → K)) = k - 1 := by omega
  exact ⟨U, W, ⟨hUWne, hdim⟩, (Submodule.eq_of_le_of_finrank_eq hle (by rw [W₀.2, hdim])).symm⟩

/-- Completeness of `CoreHelpers.grassStep` on any `CompGraph m` isomorphic to `J_q(d, k)`
(`2 ≤ k`, `2 * k < d`, `K = GaloisField p e`). -/
theorem grassStep_complete {p e d k m : ℕ} [Fact p.Prime] (he : 1 ≤ e) (hk : 2 ≤ k) (hdk : 2 * k < d)
    (G : CompGraph m) (φ : Fin m ≃ KSubspace (GaloisField p e) d k)
    (hG : ∀ u w : Fin m, G.adj u w = true ↔ grassAdj (φ u) (φ w)) :
    ∃ (m' : ℕ) (S : Fin m' → List (Fin m)) (G' : CompGraph m')
      (φ' : Fin m' ≃ KSubspace (GaloisField p e) d (k - 1)),
      grassStep G = some (p ^ e, ⟨m', S, G'⟩) ∧
      m' < m ∧
      (∀ i : Fin m', ∀ v : Fin m, v ∈ S i ↔ (φ' i).1 ≤ (φ v).1) ∧
      (∀ i j : Fin m', G'.adj i j = true ↔
        (i ≠ j ∧ Module.finrank (GaloisField p e) ((φ' i).1 ⊓ (φ' j).1 : Submodule _ _) = k - 2)) := by
  classical
  let K := GaloisField p e
  let q := p ^ e
  have hq : Nat.card K = q := GaloisField.card p e (by omega)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq2 : 2 ≤ q := le_trans hp2 (Nat.le_self_pow (by omega) p)
  have hG_symm : ∀ u w, G.adj u w = G.adj w u := fun u w => by
    rw [Bool.eq_iff_iff, hG, hG]; exact ⟨grassAdj_symm, grassAdj_symm⟩
  let starL : KSubspace K d (k - 1) → List (Fin m) := fun W₀ =>
    canonFinList ((List.finRange m).filter fun x => decide (W₀.1 ≤ (φ x).1))
  let topL : KSubspace K d (k + 1) → List (Fin m) := fun U₀ =>
    canonFinList ((List.finRange m).filter fun x => decide ((φ x).1 ≤ U₀.1))
  have hstar_mem : ∀ W₀ x, x ∈ starL W₀ ↔ W₀.1 ≤ (φ x).1 := fun W₀ x => by
    simp [starL, f2L_canonFinList_mem]
  have htop_mem : ∀ U₀ x, x ∈ topL U₀ ↔ (φ x).1 ≤ U₀.1 := fun U₀ x => by
    simp [topL, f2L_canonFinList_mem]
  have hstar_len : ∀ W₀, (starL W₀).length = qBinom q (d - k + 1) 1 := fun W₀ => by
    rw [f2L_canonFinList_length_eq_card]
    let eS : { x : Fin m // x ∈ (List.finRange m).filter fun y => decide (W₀.1 ≤ (φ y).1) } ≃
        { X : KSubspace K d k // W₀.1 ≤ X.1 } :=
      { toFun := fun x => ⟨φ x.1, by simpa using x.2⟩
        invFun := fun X => ⟨φ.symm X.1, by simp [X.2]⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun X => Subtype.ext (φ.apply_symm_apply X.1) }
    rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
    have hsub_eq : Nat.card { x : Fin m // x ∈ Finset.univ.filter fun y => y ∈ (List.finRange m).filter fun z => decide (W₀.1 ≤ (φ z).1) } =
        Nat.card { x : Fin m // x ∈ (List.finRange m).filter fun y => decide (W₀.1 ≤ (φ y).1) } :=
      Nat.card_congr ⟨fun x => ⟨x.1, by simpa using x.2⟩, fun x => ⟨x.1, by simpa using x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [hsub_eq, Nat.card_congr eS, card_star_eq (by omega) (by omega) W₀, hq]
  have htop_len : ∀ U₀, (topL U₀).length = qBinom q (k + 1) 1 := fun U₀ => by
    rw [f2L_canonFinList_length_eq_card]
    let eT : { x : Fin m // x ∈ (List.finRange m).filter fun y => decide ((φ y).1 ≤ U₀.1) } ≃
        { X : KSubspace K d k // X.1 ≤ U₀.1 } :=
      { toFun := fun x => ⟨φ x.1, by simpa using x.2⟩
        invFun := fun X => ⟨φ.symm X.1, by simp [X.2]⟩
        left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
        right_inv := fun X => Subtype.ext (φ.apply_symm_apply X.1) }
    rw [← Fintype.card_coe, Fintype.card_eq_nat_card]
    have hsub_eq : Nat.card { x : Fin m // x ∈ Finset.univ.filter fun y => y ∈ (List.finRange m).filter fun z => decide ((φ z).1 ≤ U₀.1) } =
        Nat.card { x : Fin m // x ∈ (List.finRange m).filter fun y => decide ((φ y).1 ≤ U₀.1) } :=
      Nat.card_congr ⟨fun x => ⟨x.1, by simpa using x.2⟩, fun x => ⟨x.1, by simpa using x.2⟩,
        fun _ => rfl, fun _ => rfl⟩
    rw [hsub_eq, Nat.card_congr eT, card_top_eq U₀, hq]
  have hstar_inj : Function.Injective starL := fun W₁ W₂ h => by
    obtain ⟨U, W, _, hcap⟩ := exists_edge_of_pred_subspace (K := K) (by omega) (by omega) W₁
    have hU2 : W₂.1 ≤ (φ (φ.symm U)).1 := (hstar_mem W₂ (φ.symm U)).1
      (by rw [← h, hstar_mem, φ.apply_symm_apply]; exact hcap ▸ inf_le_left)
    have hW2 : W₂.1 ≤ (φ (φ.symm W)).1 := (hstar_mem W₂ (φ.symm W)).1
      (by rw [← h, hstar_mem, φ.apply_symm_apply]; exact hcap ▸ inf_le_right)
    rw [φ.apply_symm_apply] at hU2 hW2
    have hle : W₂.1 ≤ W₁.1 := hcap ▸ le_inf hU2 hW2
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq hle (by rw [W₂.2, W₁.2])).symm
  let edges := (List.finRange m).flatMap fun u =>
    (List.finRange m).filterMap fun w =>
      if u.1 < w.1 && G.adj u w then some (u, w) else none
  have hedges_mem : ∀ u w : Fin m, (u, w) ∈ edges ↔ u.1 < w.1 ∧ G.adj u w = true := fun u w => by
    simp only [edges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_filterMap,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u', w', hif⟩
      split_ifs at hif with h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif); exact h
    · rintro ⟨hlt, hadj⟩
      exact ⟨u, w, by simp [hlt, hadj]⟩
  have hedges_ne : edges ≠ [] := by
    have hpos : 0 < Nat.card (KSubspace K d (k - 1)) := by
      rw [card_kSubspace_eq_qBinom, hq]; exact qBinom_pos (by omega) (by omega)
    obtain ⟨W₀⟩ := Finite.card_pos_iff.1 hpos
    obtain ⟨U, W, hUW, _⟩ := exists_edge_of_pred_subspace (K := K) (by omega) (by omega) W₀
    have hne : φ.symm U ≠ φ.symm W := fun h => hUW.1 (φ.symm.injective h)
    intro hnil
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hm : (φ.symm U, φ.symm W) ∈ edges := (hedges_mem _ _).2 ⟨hlt, (hG _ _).2 (by simpa using hUW)⟩
      rw [hnil] at hm; cases hm
    · have hm : (φ.symm W, φ.symm U) ∈ edges := (hedges_mem _ _).2 ⟨hgt, (hG _ _).2 (by simpa using grassAdj_symm hUW)⟩
      rw [hnil] at hm; cases hm
  let edgeFn : Fin m × Fin m → Option (ℕ × List (Fin m) × List (Fin m)) := fun (u, w) =>
    let C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
    let L' := C.filter fun x => C.all fun y => x == y || G.adj x y
    let R := C.filter fun x => !(x ∈ L')
    match splitTwoCliquesB G R with
    | none => none
    | some (K₁, K₂) =>
      let σ₁ := canonFinList ([u, w] ++ L' ++ K₁)
      let σ₂ := canonFinList ([u, w] ++ L' ++ K₂)
      some (L'.length + 1, σ₁, σ₂)
  have hedgeFn_spec : ∀ (u w : Fin m) (huw : (u, w) ∈ edges),
      ∃ σ₁ σ₂ : List (Fin m), edgeFn (u, w) = some (q, σ₁, σ₂) ∧
        let W₀ : KSubspace K d (k - 1) := ⟨(φ u).1 ⊓ (φ w).1, ((hG u w).1 ((hedges_mem u w).1 huw).2).2⟩
        let U₀ : KSubspace K d (k + 1) := ⟨(φ u).1 ⊔ (φ w).1, ((grassAdj_iff_sup (by omega) _ _).1 ((hG u w).1 ((hedges_mem u w).1 huw).2)).2⟩
        (σ₁ = starL W₀ ∧ σ₂ = topL U₀) ∨ (σ₁ = topL U₀ ∧ σ₂ = starL W₀) := by
    intro u w huw
    have hadj_uw : grassAdj (φ u) (φ w) := (hG u w).1 ((hedges_mem u w).1 huw).2
    let W₀ : KSubspace K d (k - 1) := ⟨(φ u).1 ⊓ (φ w).1, hadj_uw.2⟩
    let U₀ : KSubspace K d (k + 1) := ⟨(φ u).1 ⊔ (φ w).1, ((grassAdj_iff_sup (by omega) _ _).1 hadj_uw).2⟩
    set C := (List.finRange m).filter fun x => x != u && x != w && G.adj u x && G.adj w x
    set L' := C.filter fun x => C.all fun y => x == y || G.adj x y
    set R := C.filter fun x => !(x ∈ L')
    have hC_mem : ∀ x : Fin m, x ∈ C ↔ x ≠ u ∧ x ≠ w ∧ (W₀.1 ≤ (φ x).1 ∨ (φ x).1 ≤ U₀.1) := fun x => by
      simp only [C, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, bne_iff_ne, ne_eq, hG]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨h1, h2, (grassCommonNbr_iff hk hadj_uw).1 ⟨h3, h4⟩ |>.2.2⟩
      · rintro ⟨h1, h2, h3⟩
        have hc := (grassCommonNbr_iff hk hadj_uw).2 ⟨fun h => h1 (φ.injective h), fun h => h2 (φ.injective h), h3⟩
        exact ⟨⟨⟨h1, h2⟩, hc.1⟩, hc.2⟩
    have hmid_card : Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } = q + 1 := by
      rw [card_between_eq (by omega) W₀ U₀ (inf_le_left.trans le_sup_left), hq]
    have hstar_gt : q + 1 < qBinom q (d - k + 1) 1 := by
      have h3 : qBinom q 3 1 ≤ qBinom q (d - k + 1) 1 := (qBinom_one_strictMono hq2).monotone (by omega)
      rw [qBinom_one_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h3
      simp at h3; nlinarith
    have htop_gt : q + 1 < qBinom q (k + 1) 1 := by
      have h3 : qBinom q 3 1 ≤ qBinom q (k + 1) 1 := (qBinom_one_strictMono hq2).monotone (by omega)
      rw [qBinom_one_eq, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ] at h3
      simp at h3; nlinarith
    have hex_star_only : ∃ x ∈ C, W₀.1 ≤ (φ x).1 ∧ ¬ ((φ x).1 ≤ U₀.1) := by
      by_contra hall
      push Not at hall
      have hle_card : Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 } ≤
          Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } := by
        refine Nat.card_le_card_of_injective
          (fun X : { X : KSubspace K d k // W₀.1 ≤ X.1 } => (⟨X.1, X.2, ?_⟩ : { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 }))
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } → KSubspace K d k) h))
        by_cases hu : X.1 = φ u
        · rw [hu]; exact le_sup_left
        · by_cases hw : X.1 = φ w
          · rw [hw]; exact le_sup_right
          · have hmemC : φ.symm X.1 ∈ C := (hC_mem _).2 ⟨fun h => hu (by rw [← h, φ.apply_symm_apply]),
              fun h => hw (by rw [← h, φ.apply_symm_apply]), Or.inl (by simpa using X.2)⟩
            simpa using hall (φ.symm X.1) hmemC (by simpa using X.2)
      rw [card_star_eq (by omega) (by omega) W₀, hq, hmid_card] at hle_card
      omega
    have hex_top_only : ∃ y ∈ C, (φ y).1 ≤ U₀.1 ∧ ¬ (W₀.1 ≤ (φ y).1) := by
      by_contra hall
      push Not at hall
      have hle_card : Nat.card { X : KSubspace K d k // X.1 ≤ U₀.1 } ≤
          Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } := by
        refine Nat.card_le_card_of_injective
          (fun X : { X : KSubspace K d k // X.1 ≤ U₀.1 } => (⟨X.1, ?_, X.2⟩ : { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 }))
          (fun _ _ h => Subtype.ext (congrArg (Subtype.val : { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } → KSubspace K d k) h))
        by_cases hu : X.1 = φ u
        · rw [hu]; exact inf_le_left
        · by_cases hw : X.1 = φ w
          · rw [hw]; exact inf_le_right
          · have hmemC : φ.symm X.1 ∈ C := (hC_mem _).2 ⟨fun h => hu (by rw [← h, φ.apply_symm_apply]),
              fun h => hw (by rw [← h, φ.apply_symm_apply]), Or.inr (by simpa using X.2)⟩
            simpa using hall (φ.symm X.1) hmemC (by simpa using X.2)
      rw [card_top_eq U₀, hq, hmid_card] at hle_card
      omega
    have hL'_mem : ∀ x : Fin m, x ∈ L' ↔ x ∈ C ∧ W₀.1 ≤ (φ x).1 ∧ (φ x).1 ≤ U₀.1 := fun x => by
      simp only [L', List.mem_filter, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hxC, hall⟩
        refine ⟨hxC, ?_, ?_⟩
        · by_contra hnot
          obtain ⟨y, hyC, hy1, hy2⟩ := hex_star_only
          have htop_x : (φ x).1 ≤ U₀.1 := ((hC_mem x).1 hxC).2.2.resolve_left hnot
          rcases hall y hyC with rfl | hadj
          · exact hnot hy1
          · exact not_grassAdj_star_top hadj_uw hy1 hy2 htop_x hnot (grassAdj_symm ((hG x y).1 hadj))
        · by_contra hnot
          obtain ⟨y, hyC, hy1, hy2⟩ := hex_top_only
          have hstar_x : W₀.1 ≤ (φ x).1 := ((hC_mem x).1 hxC).2.2.resolve_right hnot
          rcases hall y hyC with rfl | hadj
          · exact hnot hy1
          · exact not_grassAdj_star_top hadj_uw hstar_x hnot hy1 hy2 ((hG x y).1 hadj)
      · rintro ⟨hxC, hx1, hx2⟩
        refine ⟨hxC, fun y hyC => ?_⟩
        by_cases hxy : x = y
        · exact Or.inl hxy
        · right
          rw [hG]
          rcases ((hC_mem y).1 hyC).2.2 with hy1 | hy2
          · refine ⟨fun h => hxy (φ.injective h), ?_⟩
            have h1 : W₀.1 ≤ (φ x).1 ⊓ (φ y).1 := le_inf hx1 hy1
            have h2 : (φ x).1 ⊓ (φ y).1 < (φ x).1 := lt_of_le_of_ne inf_le_left fun heq =>
              hxy (φ.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right) (by rw [(φ x).2, (φ y).2]))))
            have hlo := Submodule.finrank_mono h1; have hhi := Submodule.finrank_lt_finrank_of_lt h2
            rw [W₀.2] at hlo; rw [(φ x).2] at hhi
            change k - 1 ≤ Module.finrank K ↥((φ x).1 ⊓ (φ y).1) at hlo
            change Module.finrank K ↥((φ x).1 ⊓ (φ y).1) < k at hhi
            change Module.finrank K ↥((φ x).1 ⊓ (φ y).1) = k - 1; omega
          · rw [grassAdj_iff_sup (by omega)]
            refine ⟨fun h => hxy (φ.injective h), ?_⟩
            have h1 : (φ x).1 < (φ x).1 ⊔ (φ y).1 := lt_of_le_of_ne le_sup_left fun heq =>
              hxy (φ.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (by rw [(φ y).2, (φ x).2]))).symm)
            have h2 : (φ x).1 ⊔ (φ y).1 ≤ U₀.1 := sup_le hx2 hy2
            have hlo := Submodule.finrank_lt_finrank_of_lt h1; have hhi := Submodule.finrank_mono h2
            rw [(φ x).2] at hlo; rw [U₀.2] at hhi; omega
    have hL'_len : L'.length + 1 = q := by
      have hL'_nd : L'.Nodup := ((List.nodup_finRange m).filter _).filter _
      have hcard_L' : L'.length + 2 = Nat.card { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } := by
        let S_mid : Finset (Fin m) := Finset.univ.filter fun x => W₀.1 ≤ (φ x).1 ∧ (φ x).1 ≤ U₀.1
        have hS_eq : S_mid = insert u (insert w L'.toFinset) := by
          ext x; simp only [S_mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            List.mem_toFinset, hL'_mem, hC_mem]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hxu : x = u
            · exact Or.inl hxu
            · by_cases hxw : x = w
              · exact Or.inr (Or.inl hxw)
              · exact Or.inr (Or.inr ⟨⟨hxu, hxw, Or.inl h1⟩, h1, h2⟩)
          · rintro (rfl | rfl | ⟨_, h1, h2⟩)
            · exact ⟨inf_le_left, le_sup_left⟩
            · exact ⟨inf_le_right, le_sup_right⟩
            · exact ⟨h1, h2⟩
        have hu_ne_w : u ≠ w := fun h => hadj_uw.1 (congrArg φ h)
        have hu_notin : u ∉ L'.toFinset := fun h => ((hC_mem u).1 ((hL'_mem u).1 (List.mem_toFinset.1 h)).1).1 rfl
        have hw_notin : w ∉ L'.toFinset := fun h => ((hC_mem w).1 ((hL'_mem w).1 (List.mem_toFinset.1 h)).1).2.1 rfl
        have hScard : S_mid.card = L'.length + 2 := by
          rw [hS_eq, Finset.card_insert_of_notMem (by simp [hu_ne_w, hu_notin]),
            Finset.card_insert_of_notMem hw_notin, List.toFinset_card_of_nodup hL'_nd]
        let eM : { x : Fin m // x ∈ S_mid } ≃ { X : KSubspace K d k // W₀.1 ≤ X.1 ∧ X.1 ≤ U₀.1 } :=
          { toFun := fun x => ⟨φ x.1, (Finset.mem_filter.1 x.2).2⟩
            invFun := fun X => ⟨φ.symm X.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using X.2⟩⟩
            left_inv := fun x => Subtype.ext (φ.symm_apply_apply x.1)
            right_inv := fun X => Subtype.ext (φ.apply_symm_apply X.1) }
        rw [← hScard, ← Fintype.card_coe S_mid, Fintype.card_eq_nat_card, Nat.card_congr eM]
      rw [hmid_card] at hcard_L'
      omega
    let P₁ : Fin m → Prop := fun x => W₀.1 ≤ (φ x).1 ∧ ¬ ((φ x).1 ≤ U₀.1)
    let P₂ : Fin m → Prop := fun x => (φ x).1 ≤ U₀.1 ∧ ¬ (W₀.1 ≤ (φ x).1)
    have hR_mem : ∀ x, x ∈ R ↔ x ∈ C ∧ (P₁ x ∨ P₂ x) := fun x => by
      simp only [R, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not, hL'_mem, P₁, P₂]
      constructor
      · rintro ⟨hxC, hnot⟩
        refine ⟨hxC, ?_⟩
        rcases ((hC_mem x).1 hxC).2.2 with h1 | h2
        · exact Or.inl ⟨h1, fun h2 => hnot ⟨hxC, h1, h2⟩⟩
        · exact Or.inr ⟨h2, fun h1 => hnot ⟨hxC, h1, h2⟩⟩
      · rintro ⟨hxC, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact ⟨hxC, fun h => h2 h.2.2⟩
        · exact ⟨hxC, fun h => h2 h.2.1⟩
    obtain ⟨K₁, K₂, hsp, hK_cases⟩ := splitTwoCliquesB_of_disjoint_cliques G R P₁ P₂
      (fun x hx => ((hR_mem x).1 hx).2)
      (fun x _ ⟨h1, h2⟩ => h1.2 h2.1)
      (by obtain ⟨x, hx, h1, h2⟩ := hex_star_only; exact ⟨x, (hR_mem x).2 ⟨hx, Or.inl ⟨h1, h2⟩⟩, h1, h2⟩)
      (by obtain ⟨y, hy, h1, h2⟩ := hex_top_only; exact ⟨y, (hR_mem y).2 ⟨hy, Or.inr ⟨h1, h2⟩⟩, h1, h2⟩)
      (fun x _ y _ hx hy hxy => (hG x y).2 ⟨fun h => hxy (φ.injective h), by
        have h1 : W₀.1 ≤ (φ x).1 ⊓ (φ y).1 := le_inf hx.1 hy.1
        have h2 : (φ x).1 ⊓ (φ y).1 < (φ x).1 := lt_of_le_of_ne inf_le_left fun heq =>
          hxy (φ.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ inf_le_right) (by rw [(φ x).2, (φ y).2]))))
        have hlo := Submodule.finrank_mono h1; have hhi := Submodule.finrank_lt_finrank_of_lt h2
        rw [W₀.2] at hlo; rw [(φ x).2] at hhi
        change k - 1 ≤ Module.finrank K ↥((φ x).1 ⊓ (φ y).1) at hlo
        change Module.finrank K ↥((φ x).1 ⊓ (φ y).1) < k at hhi
        change Module.finrank K ↥((φ x).1 ⊓ (φ y).1) = k - 1; omega⟩)
      (fun x _ y _ hx hy hxy => (hG x y).2 ((grassAdj_iff_sup (by omega) _ _).2 ⟨fun h => hxy (φ.injective h), by
        have h1 : (φ x).1 < (φ x).1 ⊔ (φ y).1 := lt_of_le_of_ne le_sup_left fun heq =>
          hxy (φ.injective (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (by rw [(φ y).2, (φ x).2]))).symm)
        have h2 : (φ x).1 ⊔ (φ y).1 ≤ U₀.1 := sup_le hx.1 hy.1
        have hlo := Submodule.finrank_lt_finrank_of_lt h1; have hhi := Submodule.finrank_mono h2
        rw [(φ x).2] at hlo; rw [U₀.2] at hhi; omega⟩))
      (fun x _ y _ hx hy => ⟨Bool.eq_false_iff.2 fun h => not_grassAdj_star_top hadj_uw hx.1 hx.2 hy.1 hy.2 ((hG x y).1 h),
        Bool.eq_false_iff.2 fun h => not_grassAdj_star_top hadj_uw hx.1 hx.2 hy.1 hy.2 (grassAdj_symm ((hG y x).1 h))⟩)
    refine ⟨canonFinList ([u, w] ++ L' ++ K₁), canonFinList ([u, w] ++ L' ++ K₂), ?_, ?_⟩
    · dsimp only [edgeFn]; rw [hsp, hL'_len]
    · have hmk_star : ∀ K : List (Fin m), (∀ x, x ∈ K ↔ x ∈ R ∧ P₁ x) →
          canonFinList ([u, w] ++ L' ++ K) = starL W₀ := fun K hK => by
        dsimp only [starL]
        rw [f2L_canonFinList_eq_iff]
        intro x
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hL'_mem, hK, hR_mem,
          List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, P₁, P₂]
        constructor
        · rintro (((rfl | rfl) | ⟨_, h1, _⟩) | ⟨_, h1, _⟩)
          · exact inf_le_left
          · exact inf_le_right
          · exact h1
          · exact h1
        · intro h1
          by_cases hxu : x = u
          · exact Or.inl (Or.inl (Or.inl hxu))
          · by_cases hxw : x = w
            · exact Or.inl (Or.inl (Or.inr hxw))
            · have hxC : x ∈ C := (hC_mem x).2 ⟨hxu, hxw, Or.inl h1⟩
              by_cases h2 : (φ x).1 ≤ U₀.1
              · exact Or.inl (Or.inr ⟨hxC, h1, h2⟩)
              · exact Or.inr ⟨⟨hxC, Or.inl ⟨h1, h2⟩⟩, h1, h2⟩
      have hmk_top : ∀ K : List (Fin m), (∀ x, x ∈ K ↔ x ∈ R ∧ P₂ x) →
          canonFinList ([u, w] ++ L' ++ K) = topL U₀ := fun K hK => by
        dsimp only [topL]
        rw [f2L_canonFinList_eq_iff]
        intro x
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hL'_mem, hK, hR_mem,
          List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, P₁, P₂]
        constructor
        · rintro (((rfl | rfl) | ⟨_, _, h2⟩) | ⟨_, h2, _⟩)
          · exact le_sup_left
          · exact le_sup_right
          · exact h2
          · exact h2
        · intro h2
          by_cases hxu : x = u
          · exact Or.inl (Or.inl (Or.inl hxu))
          · by_cases hxw : x = w
            · exact Or.inl (Or.inl (Or.inr hxw))
            · have hxC : x ∈ C := (hC_mem x).2 ⟨hxu, hxw, Or.inr h2⟩
              by_cases h1 : W₀.1 ≤ (φ x).1
              · exact Or.inl (Or.inr ⟨hxC, h1, h2⟩)
              · exact Or.inr ⟨⟨hxC, Or.inr ⟨h2, h1⟩⟩, h2, h1⟩
      rcases hK_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hmk_star K₁ h1, hmk_top K₂ h2⟩
      · exact Or.inr ⟨hmk_top K₁ h1, hmk_star K₂ h2⟩
  let edgeResults := edges.map edgeFn
  have hnoNone : edgeResults.any Option.isNone = false := by
    rw [Bool.eq_false_iff]; intro h
    rw [List.any_eq_true] at h
    obtain ⟨opt, hopt, his⟩ := h
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 hopt
    obtain ⟨_, _, hsome, _⟩ := hedgeFn_spec u w huw
    rw [hsome] at his; simp at his
  let unboxed := edgeResults.filterMap id
  have hunboxed_ne : unboxed ≠ [] := by
    cases hedges_eq : edges with
    | nil => exact absurd hedges_eq hedges_ne
    | cons p ps =>
      have hp : p ∈ edges := by rw [hedges_eq]; exact List.mem_cons_self
      obtain ⟨σ₁, σ₂, hsome, _⟩ := hedgeFn_spec p.1 p.2 hp
      intro hnil
      have hmem : (q, σ₁, σ₂) ∈ unboxed :=
        List.mem_filterMap.2 ⟨some (q, σ₁, σ₂), List.mem_map.2 ⟨p, hp, hsome⟩, rfl⟩
      rw [hnil] at hmem; cases hmem
  have hunboxed_fst : ∀ t ∈ unboxed, t.1 = q := fun t ht => by
    obtain ⟨opt, hopt, hid⟩ := List.mem_filterMap.1 ht
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 hopt
    obtain ⟨σ₁, σ₂, hsome, _⟩ := hedgeFn_spec u w huw
    rw [hsome] at hid
    exact congrArg Prod.fst (Option.some.inj hid).symm
  have hqs_eq : (unboxed.map (·.1)).eraseDups = [q] := by
    have hallq : ∀ x ∈ (unboxed.map (·.1)).eraseDups, x = q := fun x hx => by
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hx)
      exact hunboxed_fst t ht
    have hqmem : q ∈ (unboxed.map (·.1)).eraseDups := by
      cases hu : unboxed with
      | nil => exact absurd hu hunboxed_ne
      | cons t ts =>
        rw [List.mem_eraseDups, List.mem_map]
        exact ⟨t, List.mem_cons_self, hunboxed_fst t (by rw [hu]; exact List.mem_cons_self)⟩
    have hnd := f2L_nodup_eraseDups (unboxed.map (·.1))
    cases hl : (unboxed.map (·.1)).eraseDups with
    | nil => rw [hl] at hqmem; cases hqmem
    | cons a rest =>
      have ha : a = q := hallq a (by rw [hl]; exact List.mem_cons_self)
      cases rest with
      | nil => rw [ha]
      | cons b rest' =>
        have hb : b = q := hallq b (by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        rw [hl, List.nodup_cons] at hnd
        exact absurd (ha.trans hb.symm ▸ List.mem_cons_self) hnd.1
  let calC := (unboxed.flatMap fun p => [p.2.1, p.2.2]).eraseDups
  have hcalC_mem : ∀ s : List (Fin m), s ∈ calC ↔
      (∃ W₀ : KSubspace K d (k - 1), s = starL W₀) ∨ (∃ U₀ : KSubspace K d (k + 1), s = topL U₀) := by
    intro s
    rw [List.mem_eraseDups, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, hs⟩
      obtain ⟨opt, hopt, hid⟩ := List.mem_filterMap.1 ht
      obtain ⟨⟨u, w⟩, huw, rfl⟩ := List.mem_map.1 hopt
      obtain ⟨σ₁, σ₂, hsome, hst⟩ := hedgeFn_spec u w huw
      rw [hsome] at hid; obtain rfl := Option.some.inj hid
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hs with rfl | rfl
      · exact Or.inl ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
      · exact Or.inl ⟨_, rfl⟩
    · rintro (⟨W₀, rfl⟩ | ⟨U₀, rfl⟩)
      · obtain ⟨U, W, hUW, hcap⟩ := exists_edge_of_pred_subspace (K := K) (by omega) (by omega) W₀
        have hne : φ.symm U ≠ φ.symm W := fun h => hUW.1 (φ.symm.injective h)
        have hpair : ∃ u w : Fin m, (u, w) ∈ edges ∧ (φ u).1 ⊓ (φ w).1 = W₀.1 := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · exact ⟨φ.symm U, φ.symm W, (hedges_mem _ _).2 ⟨hlt, (hG _ _).2 (by simpa using hUW)⟩, by simpa using hcap⟩
          · exact ⟨φ.symm W, φ.symm U, (hedges_mem _ _).2 ⟨hgt, (hG _ _).2 (by simpa using grassAdj_symm hUW)⟩, by simpa [inf_comm] using hcap⟩
        obtain ⟨u, w, huw, hcap'⟩ := hpair
        obtain ⟨σ₁, σ₂, hsome, hst⟩ := hedgeFn_spec u w huw
        refine ⟨(q, σ₁, σ₂), List.mem_filterMap.2 ⟨some (q, σ₁, σ₂), List.mem_map.2 ⟨(u, w), huw, hsome⟩, rfl⟩, ?_⟩
        have hW_eq : (⟨(φ u).1 ⊓ (φ w).1, ((hG u w).1 ((hedges_mem u w).1 huw).2).2⟩ : KSubspace K d (k - 1)) = W₀ :=
          Subtype.ext hcap'
        rcases hst with ⟨rfl, _⟩ | ⟨_, rfl⟩
        · rw [hW_eq]; exact List.mem_cons_self
        · rw [hW_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · have hcardT := card_top_eq U₀
        rw [hq] at hcardT
        have hge3 : 3 ≤ qBinom q (k + 1) 1 := by
          have h2 : qBinom q 2 1 ≤ qBinom q (k + 1) 1 := (qBinom_one_strictMono hq2).monotone (by omega)
          rw [qBinom_one_eq, Finset.sum_range_succ, Finset.sum_range_succ] at h2
          simp at h2; omega
        let _ : Fintype { X : KSubspace K d k // X.1 ≤ U₀.1 } := Fintype.ofFinite _
        have h1lt : 1 < Fintype.card { X : KSubspace K d k // X.1 ≤ U₀.1 } := by
          rw [Fintype.card_eq_nat_card, hcardT]; omega
        obtain ⟨⟨U, hU⟩, ⟨W, hW⟩, hne⟩ := Fintype.one_lt_card_iff.1 h1lt
        have hUWne : U ≠ W := fun h => hne (Subtype.ext h)
        have hsup_eq : U.1 ⊔ W.1 = U₀.1 := by
          have h1 : U.1 < U.1 ⊔ W.1 := lt_of_le_of_ne le_sup_left fun heq =>
            hUWne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (by rw [W.2, U.2]))).symm
          have h2 : U.1 ⊔ W.1 ≤ U₀.1 := sup_le hU hW
          have hlo := Submodule.finrank_lt_finrank_of_lt h1; have hhi := Submodule.finrank_mono h2
          rw [U.2] at hlo; rw [U₀.2] at hhi
          exact Submodule.eq_of_le_of_finrank_eq h2 (by omega)
        have hUW : grassAdj U W := (grassAdj_iff_sup (by omega) U W).2 ⟨hUWne, by rw [hsup_eq, U₀.2]⟩
        have hne' : φ.symm U ≠ φ.symm W := fun h => hUWne (φ.symm.injective h)
        have hpair : ∃ u w : Fin m, (u, w) ∈ edges ∧ (φ u).1 ⊔ (φ w).1 = U₀.1 := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hgt
          · exact ⟨φ.symm U, φ.symm W, (hedges_mem _ _).2 ⟨hlt, (hG _ _).2 (by simpa using hUW)⟩, by simpa using hsup_eq⟩
          · exact ⟨φ.symm W, φ.symm U, (hedges_mem _ _).2 ⟨hgt, (hG _ _).2 (by simpa using grassAdj_symm hUW)⟩, by simpa [sup_comm] using hsup_eq⟩
        obtain ⟨u, w, huw, hsup'⟩ := hpair
        obtain ⟨σ₁, σ₂, hsome, hst⟩ := hedgeFn_spec u w huw
        refine ⟨(q, σ₁, σ₂), List.mem_filterMap.2 ⟨some (q, σ₁, σ₂), List.mem_map.2 ⟨(u, w), huw, hsome⟩, rfl⟩, ?_⟩
        have hU_eq : (⟨(φ u).1 ⊔ (φ w).1, ((grassAdj_iff_sup (by omega) _ _).1 ((hG u w).1 ((hedges_mem u w).1 huw).2)).2⟩ : KSubspace K d (k + 1)) = U₀ :=
          Subtype.ext hsup'
        rcases hst with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · rw [hU_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [hU_eq]; exact List.mem_cons_self
  let sBig := qBinom q (d - k + 1) 1
  let sSmall := qBinom q (k + 1) 1
  have hsLt : sSmall < sBig := qBinom_one_strictMono hq2 (by omega)
  let sizes := (calC.map List.length).eraseDups
  have hsizes_mem : ∀ n : ℕ, n ∈ sizes ↔ n = sBig ∨ n = sSmall := fun n => by
    rw [List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      rcases (hcalC_mem s).1 hs with ⟨W₀, rfl⟩ | ⟨U₀, rfl⟩
      · exact Or.inl (hstar_len W₀)
      · exact Or.inr (htop_len U₀)
    · rintro (rfl | rfl)
      · have hpos : 0 < Nat.card (KSubspace K d (k - 1)) := by
          rw [card_kSubspace_eq_qBinom, hq]; exact qBinom_pos (by omega) (by omega)
        obtain ⟨W₀⟩ := Finite.card_pos_iff.1 hpos
        exact ⟨starL W₀, (hcalC_mem _).2 (Or.inl ⟨W₀, rfl⟩), hstar_len W₀⟩
      · have hpos : 0 < Nat.card (KSubspace K d (k + 1)) := by
          rw [card_kSubspace_eq_qBinom, hq]; exact qBinom_pos (by omega) (by omega)
        obtain ⟨U₀⟩ := Finite.card_pos_iff.1 hpos
        exact ⟨topL U₀, (hcalC_mem _).2 (Or.inr ⟨U₀, rfl⟩), htop_len U₀⟩
  have hsizes_pair : ∃ a b, sizes = [a, b] ∧ max a b = sBig := by
    have hnd : sizes.Nodup := f2L_nodup_eraseDups (calC.map List.length)
    cases hsz : sizes with
    | nil =>
      have := (hsizes_mem sBig).2 (Or.inl rfl); rw [hsz] at this; cases this
    | cons a rest =>
      cases rest with
      | nil =>
        have h1 := (hsizes_mem sBig).2 (Or.inl rfl)
        have h2 := (hsizes_mem sSmall).2 (Or.inr rfl)
        rw [hsz] at h1 h2; simp at h1 h2; omega
      | cons b rest' =>
        cases rest' with
        | nil =>
          rw [hsz, List.nodup_cons, List.nodup_cons] at hnd
          have ha := (hsizes_mem a).1 (by rw [hsz]; exact List.mem_cons_self)
          have hb := (hsizes_mem b).1 (by rw [hsz]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hab : a ≠ b := fun h => hnd.1 (h ▸ List.mem_cons_self)
          refine ⟨a, b, rfl, ?_⟩
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hab
          · exact max_eq_left hsLt.le
          · exact max_eq_right hsLt.le
          · exact absurd rfl hab
        | cons c rest'' =>
          rw [hsz] at hnd
          have ha := (hsizes_mem a).1 (by rw [hsz]; simp)
          have hb := (hsizes_mem b).1 (by rw [hsz]; simp)
          have hc := (hsizes_mem c).1 (by rw [hsz]; simp)
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp at hnd
  obtain ⟨s₁, s₂, hsizes_eq, hmax_eq⟩ := hsizes_pair
  let Slist := calC.filter fun s => s.length == sBig
  have hSlist_nd : Slist.Nodup := (f2L_nodup_eraseDups _).filter _
  have hSlist_mem : ∀ s : List (Fin m), s ∈ Slist ↔ ∃ W₀ : KSubspace K d (k - 1), s = starL W₀ := fun s => by
    simp only [Slist, List.mem_filter, beq_iff_eq, hcalC_mem]
    constructor
    · rintro ⟨⟨W₀, rfl⟩ | ⟨U₀, rfl⟩, hlen⟩
      · exact ⟨W₀, rfl⟩
      · rw [htop_len U₀] at hlen; omega
    · rintro ⟨W₀, rfl⟩
      exact ⟨Or.inl ⟨W₀, rfl⟩, hstar_len W₀⟩
  let toW : Fin Slist.length → KSubspace K d (k - 1) := fun i =>
    Classical.choose ((hSlist_mem (Slist[i.1]'i.2)).1 (List.getElem_mem i.2))
  have htoW_spec : ∀ i : Fin Slist.length, Slist[i.1]'i.2 = starL (toW i) := fun i =>
    Classical.choose_spec ((hSlist_mem (Slist[i.1]'i.2)).1 (List.getElem_mem i.2))
  have htoW_bij : Function.Bijective toW := by
    constructor
    · intro i j h
      have heq : Slist[i.1]'i.2 = Slist[j.1]'j.2 := by rw [htoW_spec i, htoW_spec j, h]
      exact (List.nodup_iff_injective_getElem.1 hSlist_nd) heq
    · intro W₀
      have hmem : starL W₀ ∈ Slist := (hSlist_mem _).2 ⟨W₀, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.1 hmem
      refine ⟨⟨idx, hidx⟩, hstar_inj ?_⟩
      rw [← htoW_spec ⟨idx, hidx⟩, hget]
  let φ' : Fin Slist.length ≃ KSubspace K d (k - 1) := Equiv.ofBijective toW htoW_bij
  have hSlen_lt : Slist.length < m := by
    have h1 : Slist.length = qBinom q d (k - 1) := by
      have := Nat.card_congr φ'
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_kSubspace_eq_qBinom, hq] at this
      exact this
    have h2 : m = qBinom q d k := by
      have := Nat.card_congr φ
      rw [Nat.card_eq_fintype_card, Fintype.card_fin, card_kSubspace_eq_qBinom, hq] at this
      exact this
    rw [h1, h2]
    exact qBinom_pred_lt hq2 (by omega) (by omega)
  have hinter_iff : ∀ i j : Fin Slist.length, i ≠ j →
      (∀ v : Fin m, v ∈ interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) ↔
        (φ' i).1 ⊔ (φ' j).1 ≤ (φ v).1) ∧
      (interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2)).length ≤ 1 ∧
      ((!(interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2)).isEmpty) = true ↔
        Module.finrank K ((φ' i).1 ⊓ (φ' j).1 : Submodule K (Fin d → K)) = k - 2) := by
    intro i j hij
    have hWne : φ' i ≠ φ' j := fun h => hij (φ'.injective h)
    have hmem_inter : ∀ v : Fin m, v ∈ interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) ↔
        (φ' i).1 ⊔ (φ' j).1 ≤ (φ v).1 := fun v => by
      simp only [interFinList, List.mem_filter, decide_eq_true_eq, htoW_spec, hstar_mem, sup_le_iff]
      rfl
    have hsup_gt : k ≤ Module.finrank K ((φ' i).1 ⊔ (φ' j).1 : Submodule K (Fin d → K)) := by
      have hlt : (φ' i).1 < (φ' i).1 ⊔ (φ' j).1 := lt_of_le_of_ne le_sup_left fun heq =>
        hWne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq (heq ▸ le_sup_right) (by rw [(φ' j).2, (φ' i).2]))).symm
      have := Submodule.finrank_lt_finrank_of_lt hlt
      rw [(φ' i).2] at this; omega
    have huniq : ∀ v₁ v₂ : Fin m,
        v₁ ∈ interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) →
        v₂ ∈ interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) → v₁ = v₂ := fun v₁ v₂ h1 h2 => by
      have hl1 := (hmem_inter v₁).1 h1; have hl2 := (hmem_inter v₂).1 h2
      have hd1 : Module.finrank K ((φ' i).1 ⊔ (φ' j).1 : Submodule K (Fin d → K)) ≤ k :=
        (Submodule.finrank_mono hl1).trans_eq (φ v₁).2
      have he1 : (φ' i).1 ⊔ (φ' j).1 = (φ v₁).1 :=
        Submodule.eq_of_le_of_finrank_eq hl1 (by rw [(φ v₁).2]; omega)
      have he2 : (φ' i).1 ⊔ (φ' j).1 = (φ v₂).1 :=
        Submodule.eq_of_le_of_finrank_eq hl2 (by rw [(φ v₂).2]; omega)
      exact φ.injective (Subtype.ext (he1.symm.trans he2))
    have hnd_inter : (interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2)).Nodup := by
      rw [htoW_spec i]; exact (f2L_canonFinList_nodup _).filter _
    have hlen1 : (interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2)).length ≤ 1 := by
      cases hl : interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) with
      | nil => simp
      | cons a rest =>
        cases rest with
        | nil => simp
        | cons b rest' =>
          have hab : a = b := huniq a b (by rw [hl]; simp) (by rw [hl]; simp)
          rw [hl, List.nodup_cons] at hnd_inter
          exact absurd (hab ▸ List.mem_cons_self) hnd_inter.1
    refine ⟨hmem_inter, hlen1, ?_⟩
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (φ' i).1 (φ' j).1
    rw [(φ' i).2, (φ' j).2] at hmod
    constructor
    · intro hne_l
      cases hl : interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) with
      | nil => rw [hl] at hne_l; simp at hne_l
      | cons v _ =>
        have hv := (hmem_inter v).1 (by rw [hl]; exact List.mem_cons_self)
        have hle_k : Module.finrank K ((φ' i).1 ⊔ (φ' j).1 : Submodule K (Fin d → K)) ≤ k :=
          (Submodule.finrank_mono hv).trans_eq (φ v).2
        omega
    · intro hdim
      have hsup_k : Module.finrank K ((φ' i).1 ⊔ (φ' j).1 : Submodule K (Fin d → K)) = k := by omega
      let V0 : KSubspace K d k := ⟨(φ' i).1 ⊔ (φ' j).1, hsup_k⟩
      have hv_mem : φ.symm V0 ∈ interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) :=
        (hmem_inter _).2 (by simp [V0])
      cases hl : interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2) with
      | nil => rw [hl] at hv_mem; cases hv_mem
      | cons _ _ => rfl
  have hokInter : ((List.finRange Slist.length).all fun i => (List.finRange Slist.length).all fun j =>
      i == j || (interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2)).length ≤ 1) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    intro i j
    by_cases hij : i = j
    · exact Or.inl hij
    · exact Or.inr (hinter_iff i j hij).2.1
  let G' : CompGraph Slist.length := ⟨fun i j =>
    i != j && !(interFinList (Slist[i.1]'i.2) (Slist[j.1]'j.2)).isEmpty⟩
  refine ⟨Slist.length, (fun i => Slist[i.1]'i.2), G', φ', ?_, hSlen_lt, ?_, ?_⟩
  · have hstep_eq : grassStep G = some (q, (⟨Slist.length, (fun i => Slist[i.1]'i.2), G'⟩ :
        Σ m' : ℕ, (Fin m' → List (Fin m)) × CompGraph m')) := by
      unfold grassStep
      extract_lets er' unb' qs' calC' sizes' K'
      have her' : er'.any Option.isNone = false := hnoNone
      have hqs' : qs' = [q] := hqs_eq
      have hsizes' : sizes' = [s₁, s₂] := hsizes_eq
      have hcalC' : calC' = calC := rfl
      cases hedges_eq : edges with
      | nil => exact absurd hedges_eq hedges_ne
      | cons p0 ps0 =>
        dsimp only
        rw [her']
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hqs']
        dsimp only
        rw [isPrimePowerB_of_prime_pow Fact.out he]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hsizes']
        dsimp only
        rw [hmax_eq, hcalC']
        have hS' : List.filter (fun s => s.length == sBig) calC = Slist := rfl
        rw [hS']
        simp only [hSlen_lt, ↓reduceIte]
        rw [hokInter]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rfl
    exact hstep_eq
  · intro i v
    dsimp only
    rw [htoW_spec i, hstar_mem]; rfl
  · intro i j
    simp only [G', Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨hij, hne⟩; exact ⟨hij, (hinter_iff i j hij).2.2.1 hne⟩
    · rintro ⟨hij, hdim⟩; exact ⟨hij, (hinter_iff i j hij).2.2.2 hdim⟩

end F2LGrassStep

end GaloisGroups.E2E.Primitive

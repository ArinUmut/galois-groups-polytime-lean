import GaloisGroups.E2E.Geometry.Recognize
import GaloisGroups.E2E.Interface.Contracts

/-!
# The quotient `A/S` (Proposition 4.8, families (P) and (L))

`GoodPair S A n`: `S ⊴ A`, `A/S` solvable (a term of the derived series of `A` lies in `S`), and
`|A : S| ≤ n`; the form required by `RecognitionSpec'`. It is invariant under `tr` (`goodPair_tr`); for
`PSL_d(q) ≤ PΓL_d(q)` and `ASL_a(q) ≤ AΓL_a(q)` it is WP-5's `OuterQuotientSpec` (`goodPair_PSL`,
`goodPair_ASL`). `normal_of_le`: then also `S ⊴ G` for `S ≤ G ≤ A`.

`recog_good_P`, `recog_good_L`: in the families (P) and (L) the recognition returns `S, A` with
`S ≤ G ≤ A`, `S ⊴ G`, and `GoodPair S A n`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

/-- `S ⊴ A`, `A/S` solvable, `|A : S| ≤ n`. -/
def GoodPair {X : Type*} (S A : Subgroup (Perm X)) (n : ℕ) : Prop :=
  (S.subgroupOf A).Normal ∧ (∃ k, Subgroup.derivedSeries A k ≤ S.subgroupOf A) ∧
    (S.subgroupOf A).index ≤ n

section Transport

variable {X Y : Type*}

theorem subgroupOf_map_equiv (φ : Perm X ≃* Perm Y) (S A : Subgroup (Perm X)) :
    (S.map (φ : Perm X →* Perm Y)).subgroupOf (A.map (φ : Perm X →* Perm Y)) =
      (S.subgroupOf A).map (φ.subgroupMap A : A →* A.map (φ : Perm X →* Perm Y)) := by
  ext ⟨y, hy⟩
  simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', hx', hxx'⟩ := hy
    have : x' = x := φ.injective hxx'
    subst this
    exact ⟨⟨x', hx'⟩, hx, Subtype.ext (MulEquiv.coe_subgroupMap_apply _ _ _)⟩
  · rintro ⟨⟨x, hxA⟩, hxS, hxy⟩
    refine ⟨x, hxS, ?_⟩
    have := congrArg Subtype.val hxy
    rw [MonoidHom.coe_ofClass, MulEquiv.coe_subgroupMap_apply] at this
    exact this

theorem goodPair_tr (ι : X ≃ Y) {S A : Subgroup (Perm X)} {n : ℕ} (h : GoodPair S A n) :
    GoodPair (tr ι S) (tr ι A) n := by
  obtain ⟨hN, ⟨k, hk⟩, hidx⟩ := h
  set φ := permCongrHom ι
  set ψ := φ.subgroupMap A
  have he := subgroupOf_map_equiv φ S A
  refine ⟨?_, ⟨k, ?_⟩, ?_⟩
  · change ((S.map (φ : Perm X →* Perm Y)).subgroupOf (A.map (φ : Perm X →* Perm Y))).Normal
    rw [he]
    exact hN.map _ ψ.surjective
  · change Subgroup.derivedSeries (A.map (φ : Perm X →* Perm Y)) k ≤
      (S.map (φ : Perm X →* Perm Y)).subgroupOf (A.map (φ : Perm X →* Perm Y))
    rw [he, ← Subgroup.map_derivedSeries_eq (f := (ψ : A →* A.map (φ : Perm X →* Perm Y)))
      ψ.surjective]
    exact Subgroup.map_mono hk
  · change ((S.map (φ : Perm X →* Perm Y)).subgroupOf (A.map (φ : Perm X →* Perm Y))).index ≤ n
    rw [he, Subgroup.index_map_equiv]
    exact hidx

/-- `S ⊴ A` and `S ≤ G ≤ A` give `S ⊴ G`. -/
theorem normal_of_le {S G A : Subgroup (Perm X)} (hN : (S.subgroupOf A).Normal) (hSG : S ≤ G)
    (hGA : G ≤ A) : (S.subgroupOf G).Normal := by
  constructor
  rintro ⟨s, hsG⟩ hs ⟨g, hg⟩
  rw [Subgroup.mem_subgroupOf] at hs ⊢
  have := hN.conj_mem ⟨s, hGA hsG⟩ (by rw [Subgroup.mem_subgroupOf]; exact hs) ⟨g, hGA hg⟩
  rw [Subgroup.mem_subgroupOf] at this
  exact this

end Transport

section Classical

theorem goodPair_PSL (hOQ : OuterQuotientSpec) (p : ℕ) [Fact p.Prime] {e d : ℕ} (he : 1 ≤ e)
    (hd : 2 ≤ d) :
    GoodPair (PSL (GaloisField p e) (Fin d → GaloisField p e))
      (PGammaL (GaloisField p e) (Fin d → GaloisField p e))
      (Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e))) := by
  obtain ⟨hN, hder, hidx⟩ := (hOQ p e he).1 d hd
  refine ⟨hN, hder, ?_⟩
  have h := Projectivization.card (GaloisField p e) (Fin d → GaloisField p e)
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin,
    GaloisField.card p e (by omega)] at h
  have hq : 2 ≤ p ^ e := le_trans (Fact.out : p.Prime).two_le (Nat.le_self_pow (by omega) p)
  rw [h] at hidx
  exact Nat.le_of_mul_le_mul_right hidx (by omega)

theorem goodPair_ASL (hOQ : OuterQuotientSpec) (p : ℕ) [Fact p.Prime] {e a : ℕ} (he : 1 ≤ e)
    (ha : 2 ≤ a) :
    GoodPair (ASL (GaloisField p e) (Fin a → GaloisField p e))
      (AGammaL (GaloisField p e) (Fin a → GaloisField p e)) ((p ^ e) ^ a) :=
  (hOQ p e he).2 a ha

end Classical

section Recog

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- **Proposition 4.8, family (P)**, with the properties of `RecognitionSpec'`. -/
theorem recog_good_P (hPSL : PSLTransNoncollinear) (hOQ : OuterQuotientSpec)
    {G : Subgroup (Perm Ω)} (p : ℕ) [Fact p.Prime] {e kP : ℕ} (he : 1 ≤ e)
    (ψ : Ω ≃ ℙ (GaloisField p e) (Fin (kP + 3) → GaloisField p e))
    (hS : PSL _ _ ≤ tr ψ G) (hA : tr ψ G ≤ PGammaL _ _) (kL : ℕ) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : GaloisField p e ≃+* F₀) :
    ∃ S A, recog G kP kL o F₀ = some (S, A) ∧ S ≤ G ∧ G ≤ A ∧ (S.subgroupOf G).Normal ∧
      GoodPair S A (Fintype.card Ω) := by
  have : Finite (GaloisField p e) := inferInstance
  obtain ⟨S, A, hrec, hSG, hGA⟩ := recog_le_P hPSL ψ hS hA kL o ρ₀
  rw [recog_P hPSL ψ hS hA kL o ρ₀, Option.some.injEq, Prod.mk.injEq] at hrec
  obtain ⟨rfl, rfl⟩ := hrec
  have hg := goodPair_tr ψ.symm (goodPair_PSL hOQ p he (by omega : 2 ≤ kP + 3))
  rw [← Nat.card_congr ψ, Nat.card_eq_fintype_card] at hg
  exact ⟨_, _, recog_P hPSL ψ hS hA kL o ρ₀, hSG, hGA, normal_of_le hg.1 hSG hGA, hg⟩

/-- **Proposition 4.8, family (L)**, with the properties of `RecognitionSpec'`. -/
theorem recog_good_L (hSL : SLTransIndepPairs) (hOQ : OuterQuotientSpec)
    {G : Subgroup (Perm Ω)} (p : ℕ) [Fact p.Prime] {e kL : ℕ} (he : 1 ≤ e) (hk : 1 ≤ kL)
    (hK : 3 ≤ Nat.card (GaloisField p e)) (ι : Ω ≃ (Fin (kL + 2) → GaloisField p e))
    (hS : ASL (GaloisField p e) (Fin (kL + 2) → GaloisField p e) ≤ tr ι G)
    (hA : tr ι G ≤ AGammaL (GaloisField p e) (Fin (kL + 2) → GaloisField p e)) (kP : ℕ) (o : Ω)
    {F₀ : Type} [Field F₀]
    (ρ₀ : GaloisField p e ≃+* F₀) :
    ∃ S A, recog G kP kL o F₀ = some (S, A) ∧ S ≤ G ∧ G ≤ A ∧ (S.subgroupOf G).Normal ∧
      GoodPair S A (Fintype.card Ω) := by
  obtain ⟨S, A, hrec, hSG, hGA⟩ := recog_le_L hSL hk hK ι hS hA kP o ρ₀
  rw [recog_L hSL hk hK ι hS hA kP o ρ₀, Option.some.injEq, Prod.mk.injEq] at hrec
  obtain ⟨rfl, rfl⟩ := hrec
  have hg := goodPair_tr ι.symm (goodPair_ASL hOQ p he (by omega : 2 ≤ kL + 2))
  have hn : (p ^ e) ^ (kL + 2) = Fintype.card Ω := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ι, Nat.card_fun, Nat.card_eq_fintype_card
      (α := Fin (kL + 2)), Fintype.card_fin, GaloisField.card p e (by omega)]
  rw [hn] at hg
  exact ⟨_, _, recog_L hSL hk hK ι hS hA kP o ρ₀, hSG, hGA, normal_of_le hg.1 hSG hGA, hg⟩

end Recog

end GaloisGroups.E2E.Geometry

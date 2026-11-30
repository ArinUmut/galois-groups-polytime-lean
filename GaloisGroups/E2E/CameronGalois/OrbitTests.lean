import Mathlib
import GaloisGroups.E2E.Interface.Literature
import GaloisGroups.E2E.Cameron.Certify
import GaloisGroups.E2E.CameronGalois.Action

/-!
# The conditions of Lemma 3.5 as orbit and order conditions

The conditions `CondA`, `CondB`, `CondC` of Lemma 3.5 for `G ≤ S_m ≀ S_r` are decided from the
orbits of `G` on short tuples of points of `[r] × [m]` and from two group orders. With the
coordinate polynomial `h`, whose roots `θ_{c,x}` carry the action of `G` on `[r] × [m]`, these are
orbits of `Gal(h)` on tuples of roots (Lemma 2.5 for `h`) and orders of Galois groups (Theorem 2.1).
This is the form in which Algorithm 3.7 tests them; `CertifyGalois` gives the equivalence with the
paper's formulation over the fields `F_c`, `E_{c,c'}`, `L_top`.

* `Wr.projC G c = π_c(G_c)`; `condA_iff_projC`.
* `alternating_le_iff_tupleTrans`: `A_m ≤ H ≤ S_m` iff `H` is `(m-2)`-transitive (Mathlib's
  `IsMultiplyPretransitive.alternatingGroup_le` and `alternatingGroup.isMultiplyPretransitive`);
  `alternating_le_iff_six`: for `m ≥ 8`, under `SixTransitiveGiant`, iff `H` is `6`-transitive.
* `projC_tupleTrans_iff`: `π_c(G_c)` maps the `t`-tuple `x` to `y` iff some `w ∈ G` maps the points
  `(c, x_i)` to `(c, y_i)`.
* `condB_iff_points`: `CondB` in terms of points of `[r] × [m]`.
* `condC_iff_card`: `CondC G` iff `|π_top(G)| < |G|`.
-/

namespace GaloisGroups

open Equiv

namespace Wr

variable {m r : ℕ}

instance finite (m r : ℕ) : Finite (Wr m r) :=
  Finite.of_injective (fun w : Wr m r => (w.left, w.right)) fun _ _ h =>
    SemidirectProduct.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- `π_c(G_c) ≤ S_m`. -/
def projC (G : Subgroup (Wr m r)) (c : Fin r) : Subgroup (Perm (Fin m)) :=
  (G.subgroupOf (stabCoord c)).map (compAt c)

theorem mem_projC {G : Subgroup (Wr m r)} {c : Fin r} {π : Perm (Fin m)} :
    π ∈ projC G c ↔ ∃ w ∈ G, w.right c = c ∧ w.left c = π := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.1, hw, w.2, rfl⟩
  · rintro ⟨w, hw, hc, rfl⟩
    exact ⟨⟨w, hc⟩, hw, rfl⟩

theorem condA_iff_projC (G : Subgroup (Wr m r)) :
    CondA G ↔ ∀ c, alternatingGroup (Fin m) ≤ projC G c := by
  constructor
  · intro h c t ht
    exact mem_projC.2 (h c t ht)
  · intro h c t ht
    exact mem_projC.1 (h c ht)

/-- `π_c(G_c)` maps the tuple `x` to `y` iff some `w ∈ G` maps `(c, x_i)` to `(c, y_i)`. -/
theorem projC_tupleTrans_iff (G : Subgroup (Wr m r)) (c : Fin r) {t : ℕ} (x y : Fin t ↪ Fin m) :
    (∃ g ∈ projC G c, ∀ i, g (x i) = y i) ↔
      ∃ w ∈ G, ∀ i, blockAct w (c, x i) = (c, y i) := by
  constructor
  · rintro ⟨g, hg, hgxy⟩
    obtain ⟨w, hw, hc, rfl⟩ := mem_projC.1 hg
    refine ⟨w, hw, fun i => ?_⟩
    simp [blockAct, hc, hgxy i]
  · rintro ⟨w, hw, hwxy⟩
    rcases isEmpty_or_nonempty (Fin t) with ht | ⟨⟨i₀⟩⟩
    · exact ⟨1, (projC G c).one_mem, fun i => isEmptyElim i⟩
    · have hc : w.right c = c := congrArg Prod.fst (hwxy i₀)
      refine ⟨w.left c, mem_projC.2 ⟨w, hw, hc, rfl⟩, fun i => ?_⟩
      have h := congrArg Prod.snd (hwxy i)
      simpa [blockAct, hc] using h

/-- `CondB` in terms of points of `[r] × [m]`. -/
theorem condB_iff_points (G : Subgroup (Wr m r)) :
    CondB G ↔ ∀ c c' : Fin r, c ≠ c' → ∀ x : Fin 4 ↪ Fin m, ∀ y y' : Fin m, ∃ w ∈ G,
      (∀ i, blockAct w (c, x i) = (c, x i)) ∧ blockAct w (c', y) = (c', y') := by
  have key : ∀ (w : Wr m r) (c c' : Fin r) (x : Fin 4 ↪ Fin m) (y y' : Fin m),
      (w.right c = c ∧ w.right c' = c' ∧ (∀ i, w.left c (x i) = x i) ∧ w.left c' y = y') ↔
      ((∀ i, blockAct w (c, x i) = (c, x i)) ∧ blockAct w (c', y) = (c', y')) := by
    intro w c c' x y y'
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨fun i => by simp [blockAct, h1, h3 i], by simp [blockAct, h2, h4]⟩
    · rintro ⟨h1, h2⟩
      have hc : w.right c = c := congrArg Prod.fst (h1 0)
      have hc' : w.right c' = c' := congrArg Prod.fst h2
      refine ⟨hc, hc', fun i => ?_, ?_⟩
      · have := congrArg Prod.snd (h1 i)
        simpa [blockAct, hc] using this
      · have := congrArg Prod.snd h2
        simpa [blockAct, hc'] using this
  constructor
  · intro h c c' hcc' x y y'
    obtain ⟨w, hw, hw'⟩ := h c c' hcc' x y y'
    exact ⟨w, hw, (key w c c' x y y').1 hw'⟩
  · intro h c c' hcc' x y y'
    obtain ⟨w, hw, hw'⟩ := h c c' hcc' x y y'
    exact ⟨w, hw, (key w c c' x y y').2 hw'⟩

/-- **Condition (c) as an order condition**: the kernel of the top action is nontrivial iff the
image of `G` in `S_r` is smaller than `G`. -/
theorem condC_iff_card (G : Subgroup (Wr m r)) :
    CondC G ↔ Nat.card (G.map (SemidirectProduct.rightHom)) < Nat.card G := by
  set f : G →* Perm (Fin r) := SemidirectProduct.rightHom.comp G.subtype
  have hrange : f.range = G.map SemidirectProduct.rightHom := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  have hcard : Nat.card G = Nat.card f.range * Nat.card f.ker := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivRange f).toEquiv]
  rw [← hrange, hcard]
  have hpos : 0 < Nat.card f.range := Nat.card_pos
  constructor
  · rintro ⟨w, hw, hw1, hne⟩
    have : 1 < Nat.card f.ker := by
      rw [Subgroup.one_lt_card_iff_ne_bot]
      intro hbot
      apply hne
      have hmem : (⟨w, hw⟩ : G) ∈ f.ker := hw1
      rw [hbot, Subgroup.mem_bot] at hmem
      exact congrArg Subtype.val hmem
    calc Nat.card f.range = Nat.card f.range * 1 := (mul_one _).symm
      _ < Nat.card f.range * Nat.card f.ker := Nat.mul_lt_mul_of_pos_left this hpos
  · intro hlt
    have h1 : 1 < Nat.card f.ker := by
      by_contra h
      have := Nat.mul_le_mul_left (Nat.card f.range) (not_lt.1 h)
      omega
    obtain ⟨⟨⟨w, hw⟩, hwk⟩, hne⟩ :=
      (Subgroup.ne_bot_iff_exists_ne_one).1 ((Subgroup.one_lt_card_iff_ne_bot _).1 h1)
    exact ⟨w, hw, hwk, fun h => hne (Subtype.ext (Subtype.ext h))⟩

end Wr

/-- `H ≤ Sym(α)` maps every injective `t`-tuple to every other one. -/
def TupleTrans {α : Type*} (H : Subgroup (Perm α)) (t : ℕ) : Prop :=
  ∀ x y : Fin t ↪ α, ∃ g ∈ H, ∀ i, g (x i) = y i

theorem tupleTrans_iff {α : Type*} (H : Subgroup (Perm α)) (t : ℕ) :
    TupleTrans H t ↔ MulAction.IsMultiplyPretransitive H α t := by
  constructor
  · intro h
    refine ⟨fun x y => ?_⟩
    obtain ⟨g, hg, hgxy⟩ := h x y
    exact ⟨⟨g, hg⟩, Function.Embedding.ext fun i => hgxy i⟩
  · intro h x y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H x y
    exact ⟨g, g.2, fun i => congrArg (fun z : Fin t ↪ α => z i) hg⟩

/-- **`A_m ≤ H` iff `H` is `(m-2)`-transitive.** -/
theorem alternating_le_iff_tupleTrans {m : ℕ} (H : Subgroup (Perm (Fin m))) :
    alternatingGroup (Fin m) ≤ H ↔ TupleTrans H (m - 2) := by
  have hcard : Nat.card (Fin m) = m := Nat.card_eq_fintype_card.trans (Fintype.card_fin m)
  constructor
  · intro hle x y
    have := alternatingGroup.isMultiplyPretransitive (Fin m)
    rw [hcard] at this
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin m)) x y
    exact ⟨g, hle g.2, fun i => congrArg (fun z : Fin (m - 2) ↪ Fin m => z i) hg⟩
  · intro h
    apply IsMultiplyPretransitive.alternatingGroup_le
    rw [hcard]
    exact (tupleTrans_iff H _).1 h

/-- **For `m ≥ 8`, `A_m ≤ H` iff `H` is `6`-transitive**, under `SixTransitiveGiant` [Cam81]. -/
theorem alternating_le_iff_six (hSix : E2E.SixTransitiveGiant) {m : ℕ} (hm : 8 ≤ m)
    (H : Subgroup (Perm (Fin m))) : alternatingGroup (Fin m) ≤ H ↔ TupleTrans H 6 := by
  constructor
  · intro hle
    have h1 := (tupleTrans_iff H _).1 ((alternating_le_iff_tupleTrans H).1 hle)
    have h2 : MulAction.IsMultiplyPretransitive H (Fin m) 6 :=
      MulAction.isMultiplyPretransitive_of_le (n := m - 2) (by omega)
        (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    exact (tupleTrans_iff H 6).2 h2
  · intro h
    exact hSix (Fin m) H (by rw [Fintype.card_fin]; exact hm) ((tupleTrans_iff H 6).1 h)

end GaloisGroups

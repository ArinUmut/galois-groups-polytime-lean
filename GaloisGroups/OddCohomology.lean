import GaloisGroups.ShaCyc

/-!
# `H²(C, 𝔽₂) = 0` for groups of odd order (Section 6.5)

Section 6.5 uses that `H²(C, 𝔽₂) = 0` for a cyclic group `C` of odd order, so the restriction of a
class to a cyclic subgroup of odd order is always zero. The proof is averaging: for a 2-cocycle `f`
with trivial coefficients and a finite subgroup `C`, summing the cocycle identity over `w ∈ C` gives
`|C| f(u, v) = x v - x (u + v) + x u` with `x u = ∑_{w ∈ C} f(u, w)`, and `|C| = 1` in `𝔽₂` when `|C|`
is odd.

* `isCoboundaryOn_of_odd`: with the explicit cocycles of `ShaCyc.lean`, every 2-cocycle of an
  abelian group is a coboundary on every subgroup of odd order.
* `isCoboundaryOn_zmultiples_of_odd`: in particular on every cyclic subgroup `⟨g⟩` of odd order.
* `isCoboundary2_of_odd`: on a finite abelian group of odd order, every 2-cocycle is a coboundary.
* `H2_trivial_eq_zero_of_odd`: Mathlib's `H²(G, 𝔽₂)` with trivial action vanishes for every finite
  group `G` of odd order.
-/

namespace GaloisGroups

section Additive

variable {G : Type*} [AddCommGroup G]

/-- **Averaging over a subgroup of odd order.** Every 2-cocycle with values in `𝔽₂` is a coboundary
on a finite subgroup `C` of odd order. -/
theorem isCoboundaryOn_of_odd (C : AddSubgroup G) [Fintype C] (hodd : Odd (Fintype.card C))
    {f : G × G → ZMod 2} (hf : IsCocycle2 f) : IsCoboundaryOn C f := by
  have hcard : (Fintype.card C : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
  refine ⟨fun u => ∑ w : C, f (u, w), fun u _ v hv => ?_⟩
  have hsum : ∑ w : C, (f (u + v, w) + f (u, v)) = ∑ w : C, (f (v, w) + f (u, v + (w : G))) :=
    Finset.sum_congr rfl fun w _ => hf u v w
  have hre : ∑ w : C, f (u, v + (w : G)) = ∑ w : C, f (u, w) :=
    Equiv.sum_comp (Equiv.addLeft (⟨v, hv⟩ : C)) (fun w : C => f (u, w))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, one_mul, hre] at hsum
  show f (u, v) = (∑ w : C, f (v, w)) - (∑ w : C, f (u + v, w)) + ∑ w : C, f (u, w)
  linear_combination hsum

/-- **`H²(C, 𝔽₂) = 0` for cyclic `C` of odd order**, in restricted form: every 2-cocycle of a finite
abelian group is a coboundary on each cyclic subgroup `⟨g⟩` of odd order. -/
theorem isCoboundaryOn_zmultiples_of_odd [Finite G] (g : G) (hodd : Odd (addOrderOf g))
    {f : G × G → ZMod 2} (hf : IsCocycle2 f) : IsCoboundaryOn (AddSubgroup.zmultiples g) f := by
  have : Fintype (AddSubgroup.zmultiples g) := Fintype.ofFinite _
  have hcard : Fintype.card (AddSubgroup.zmultiples g) = addOrderOf g := by
    rw [← Nat.card_eq_fintype_card, Nat.card_zmultiples]
  exact isCoboundaryOn_of_odd _ (hcard ▸ hodd) hf

/-- **`H²(G, 𝔽₂) = 0` for finite abelian `G` of odd order**: every 2-cocycle is a coboundary. -/
theorem isCoboundary2_of_odd [Fintype G] (hodd : Odd (Fintype.card G)) {f : G × G → ZMod 2}
    (hf : IsCocycle2 f) : IsCoboundary2 f := by
  have hcard : (Fintype.card G : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
  refine ⟨fun u => ∑ w, f (u, w), fun u v => ?_⟩
  have hsum : ∑ w, (f (u + v, w) + f (u, v)) = ∑ w, (f (v, w) + f (u, v + w)) :=
    Finset.sum_congr rfl fun w _ => hf u v w
  have hre : ∑ w, f (u, v + w) = ∑ w, f (u, w) :=
    Equiv.sum_comp (Equiv.addLeft v) (fun w => f (u, w))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, one_mul, hre] at hsum
  show f (u, v) = (∑ w, f (v, w)) - (∑ w, f (u + v, w)) + ∑ w, f (u, w)
  linear_combination hsum

end Additive

/-! ### Mathlib's `H²` -/

section MathlibH2

open groupCohomology

/-- **`H²(G, 𝔽₂) = 0` for every finite group `G` of odd order** (trivial action), for Mathlib's
`groupCohomology`. -/
theorem H2_trivial_eq_zero_of_odd {G : Type} [Group G] [Fintype G] (hodd : Odd (Fintype.card G))
    (x : H2 (Rep.trivial (ZMod 2) G (ZMod 2))) : x = 0 := by
  have hcard : (Fintype.card G : ZMod 2) = 1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
  induction x using H2_induction_on with
  | h f =>
    rw [H2π_eq_zero_iff]
    have hf : ∀ g h j : G, f.1 (g * h, j) + f.1 (g, h) = f.1 (h, j) + f.1 (g, h * j) :=
      (mem_cocycles₂_iff f.1).mp f.2
    refine ⟨fun g => ∑ k, f.1 (g, k), funext fun p => ?_⟩
    obtain ⟨g, h⟩ := p
    have hsum : ∑ j, (f.1 (g * h, j) + f.1 (g, h)) = ∑ j, (f.1 (h, j) + f.1 (g, h * j)) :=
      Finset.sum_congr rfl fun j _ => hf g h j
    have hre : ∑ j, f.1 (g, h * j) = ∑ j, f.1 (g, j) :=
      Equiv.sum_comp (Equiv.mulLeft h) (fun j => f.1 (g, j))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, one_mul, hre] at hsum
    show (∑ k, f.1 (h, k)) - (∑ k, f.1 (g * h, k)) + ∑ k, f.1 (g, k) = f.1 (g, h)
    linear_combination -hsum

end MathlibH2

end GaloisGroups

import GaloisGroups.E2E.NumberTheory.Partition
import GaloisGroups.E2E.NumberTheory.FrobCycle

/-!
# Dedekind's theorem, partition form

Paper reference: E.5 and G.29 ("the cycle type of `Frob` equals the multiset of degrees of the
irreducible factors of `f mod p`"); WP-0 contract `FrobCycleType`.

* `count_factor_degrees_mul`: over a field `F`, if a separable monic `g` has `deg g` roots in the
  domain `B`, then for every `k` the number of roots whose minimal polynomial has degree `k` is `k`
  times the number of irreducible factors of degree `k`.
* `partition_eq_normalizedFactors`: a permutation `π` of a finite set `X` together with a bijection
  `ρ` from `X` onto these roots satisfying `ρ (π x) = (ρ x)^q` (`q = #F`) has cycle type (fixed
  points included) equal to the multiset of degrees of the irreducible factors of `g`.
-/

open Polynomial Finset UniqueFactorizationMonoid

namespace GaloisGroups.E2E.NumberTheory

section FactorCount

variable {F B : Type*} [Field F] [CommRing B] [IsDomain B] [Algebra F B]

theorem monic_of_mem_normalizedFactors [DecidableEq F] {g h : F[X]} (hh : h ∈ normalizedFactors g) :
    h.Monic := by
  have h0 : h ≠ 0 := (irreducible_of_normalized_factor h hh).ne_zero
  have := monic_normalize h0
  rwa [normalize_normalized_factor h hh] at this

/-- The minimal polynomial of a root of `g` is a normalized irreducible factor of `g`. -/
theorem minpoly_mem_normalizedFactors [DecidableEq F] {g : F[X]} (hg : g.Monic) {β : B}
    (hβ : aeval β g = 0) : minpoly F β ∈ normalizedFactors g := by
  have hint : IsIntegral F β := ⟨g, hg, by rwa [← aeval_def]⟩
  obtain ⟨q, hq, hassoc⟩ := exists_mem_normalizedFactors_of_dvd hg.ne_zero (minpoly.irreducible hint)
    (minpoly.dvd F β hβ)
  rwa [eq_of_monic_of_associated (minpoly.monic hint) (monic_of_mem_normalizedFactors hq) hassoc]

/-- A factor `h ∣ g` of a polynomial with `deg g` roots in `B` has `deg h` roots in `B`. -/
theorem card_aroots_of_dvd {g h : F[X]} (hg : g ≠ 0) (hsplit : Multiset.card (g.aroots B) = g.natDegree)
    (hdvd : h ∣ g) : Multiset.card (h.aroots B) = h.natDegree := by
  obtain ⟨h', rfl⟩ := hdvd
  have hm : (h * h').map (algebraMap F B) ≠ 0 := (Polynomial.map_ne_zero hg)
  rw [aroots, Polynomial.map_mul, roots_mul (by rwa [← Polynomial.map_mul]), Multiset.card_add,
    natDegree_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)] at hsplit
  have h1 : Multiset.card (h.aroots B) ≤ h.natDegree :=
    (card_roots' _).trans (natDegree_map_le)
  have h2 : Multiset.card (h'.aroots B) ≤ h'.natDegree :=
    (card_roots' _).trans (natDegree_map_le)
  simp only [aroots] at h1 h2 ⊢
  omega

/-- **Counting roots by the degrees of their minimal polynomials.** -/
theorem count_factor_degrees_mul [DecidableEq F] [DecidableEq B] {g : F[X]} (hg : g.Monic)
    (hsep : g.Separable) (hsplit : Multiset.card (g.aroots B) = g.natDegree)
    (hnd : (g.aroots B).Nodup) (k : ℕ) :
    ((normalizedFactors g).map natDegree).count k * k =
      ((g.aroots B).toFinset.filter fun β => (minpoly F β).natDegree = k).card := by
  set N := normalizedFactors g
  have hNnd : N.Nodup := (squarefree_iff_nodup_normalizedFactors hg.ne_zero).1 hsep.squarefree
  set t := N.toFinset.filter fun h => h.natDegree = k
  have hcount : (N.map natDegree).count k = t.card := by
    rw [Multiset.count_map, ← Multiset.toFinset_card_of_nodup (hNnd.filter _)]
    simp only [t, Multiset.toFinset_filter]
    congr 1
    exact Finset.filter_congr fun h _ => eq_comm
  have hroot : ∀ β ∈ (g.aroots B).toFinset, aeval β g = 0 := fun β hβ =>
    (mem_aroots'.1 (Multiset.mem_toFinset.1 hβ)).2
  have hmaps : ∀ β ∈ ((g.aroots B).toFinset.filter fun β => (minpoly F β).natDegree = k),
      (fun β => minpoly F β) β ∈ t := by
    intro β hβ
    obtain ⟨hβR, hβk⟩ := mem_filter.1 hβ
    exact mem_filter.2 ⟨Multiset.mem_toFinset.2 (minpoly_mem_normalizedFactors hg (hroot β hβR)), hβk⟩
  rw [hcount, card_eq_sum_card_fiberwise hmaps]
  · rw [Finset.sum_congr rfl (g := fun _ => k), sum_const, smul_eq_mul]
    intro h hh
    obtain ⟨hhN, hhk⟩ := mem_filter.1 hh
    have hhN' := Multiset.mem_toFinset.1 hhN
    have hhm := monic_of_mem_normalizedFactors hhN'
    have hirr := irreducible_of_normalized_factor h hhN'
    have hdvd := dvd_of_mem_normalizedFactors hhN'
    have hfib : ((g.aroots B).toFinset.filter fun β => (minpoly F β).natDegree = k).filter
        (fun β => minpoly F β = h) = (h.aroots B).toFinset := by
      ext β
      simp only [mem_filter, Multiset.mem_toFinset]
      constructor
      · rintro ⟨⟨hβ, -⟩, hmin⟩
        refine mem_aroots'.2 ⟨Polynomial.map_ne_zero hirr.ne_zero, ?_⟩
        rw [← hmin]; exact minpoly.aeval F β
      · intro hβ
        have hβh := (mem_aroots'.1 hβ).2
        have hmin : minpoly F β = h := (minpoly.eq_of_irreducible_of_monic hirr hβh hhm).symm
        refine ⟨⟨mem_aroots'.2 ⟨Polynomial.map_ne_zero hg.ne_zero, ?_⟩, by rw [hmin, hhk]⟩, hmin⟩
        obtain ⟨c, rfl⟩ := hdvd
        rw [map_mul, hβh, zero_mul]
    rw [hfib, Multiset.toFinset_card_of_nodup (Multiset.nodup_of_le ?_ hnd),
      card_aroots_of_dvd hg.ne_zero hsplit hdvd, hhk]
    obtain ⟨c, rfl⟩ := hdvd
    rw [aroots, aroots, Polynomial.map_mul, roots_mul (by
      rw [← Polynomial.map_mul]; exact Polynomial.map_ne_zero hg.ne_zero)]
    exact Multiset.le_add_right _ _

end FactorCount

section Partition

variable {X : Type*} [Fintype X] [DecidableEq X]
variable {F B : Type*} [Field F] [Finite F] [DecidableEq F] [CommRing B] [IsDomain B] [Algebra F B]

/-- **Dedekind's theorem, partition form.** Let `g` be monic and separable over the finite field
`F` with `q` elements, with `deg g` distinct roots in the domain `B`, and let `ρ` be a bijection
from a finite set `X` onto these roots carrying `π` to the `q`-power map. Then the cycle type of
`π`, fixed points counted as `1`-cycles, is the multiset of degrees of the irreducible factors of
`g`. -/
theorem partition_eq_normalizedFactors (π : Equiv.Perm X) {g : F[X]} (hg : g.Monic)
    (hsep : g.Separable) (hsplit : Multiset.card (g.aroots B) = g.natDegree)
    (hnd : (g.aroots B).Nodup) (ρ : X → B) (hinj : Function.Injective ρ)
    (hroot : ∀ x, ρ x ∈ g.aroots B) (hsurj : ∀ β ∈ g.aroots B, ∃ x, ρ x = β)
    (hfrob : ∀ x, ρ (π x) = ρ x ^ Nat.card F) :
    π.partition.parts = (normalizedFactors g).map natDegree := by
  classical
  have hper : ∀ x, Function.minimalPeriod π x = (minpoly F (ρ x)).natDegree := fun x => by
    rw [minimalPeriod_eq_of_semiconj (g := fun y : B => y ^ Nat.card F) hinj hfrob x]
    exact minimalPeriod_pow_card ⟨g, hg, by rw [← aeval_def]; exact (mem_aroots'.1 (hroot x)).2⟩
  apply partition_parts_eq_of_count
  · intro k hk
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 hk
    exact (irreducible_of_normalized_factor h hh).natDegree_pos
  · intro k _
    rw [count_factor_degrees_mul hg hsep hsplit hnd k]
    symm
    apply Finset.card_bij (fun x _ => ρ x)
    · intro x hx
      rw [mem_filter] at hx ⊢
      exact ⟨Multiset.mem_toFinset.2 (hroot x), by rw [← hper]; exact hx.2⟩
    · intro x _ y _ hxy
      exact hinj hxy
    · intro β hβ
      obtain ⟨hβR, hβk⟩ := mem_filter.1 hβ
      obtain ⟨x, rfl⟩ := hsurj β (Multiset.mem_toFinset.1 hβR)
      exact ⟨x, mem_filter.2 ⟨mem_univ x, by rw [hper]; exact hβk⟩, rfl⟩

end Partition

end GaloisGroups.E2E.NumberTheory
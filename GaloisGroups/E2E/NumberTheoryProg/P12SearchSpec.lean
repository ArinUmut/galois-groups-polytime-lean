import GaloisGroups.E2E.NumberTheoryProg.P12Search
import GaloisGroups.E2E.NumberTheoryProg.P12Quintic

/-!
# Proposition 1.2, E.3: specification of the prime search

* `goodPrime_spec`: a good prime `ℓ` with root `r` is a prime `ℓ ≥ 7`, `ℓ ∤ 30 disc h`,
  `ℓ | h(r)`, `r < ℓ`.
* `goodPrime_isSome`: every prime `ℓ ∤ 30 disc h` at which `h` has a root is good.
* `mem_primeList`, `primeList_pairwise`, `primeList_length`: the entries of `primeList` are good
  primes `≤ B` in increasing order, and there are three of them when three distinct good primes
  `≤ B` exist.
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {h : ℤ[X]}

theorem not_dvd_thirty {ℓ : ℕ} (hp : ℓ.Prime) (h7 : 7 ≤ ℓ) : ¬ ℓ ∣ 30 := by
  intro hd
  have h1 : ℓ ∣ 2 * (3 * 5) := by norm_num; exact hd
  rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | h2
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · rcases (Nat.Prime.dvd_mul hp).1 h2 with h3 | h3
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h3; omega

theorem goodPrime_spec (hm : h.Monic) (hpos : 0 < h.natDegree) {ℓ r : ℕ}
    (hg : goodPrime (coeffs h) ℓ = some r) :
    ℓ.Prime ∧ 7 ≤ ℓ ∧ ¬ ℓ ∣ 30 * h.discr.natAbs ∧ (ℓ : ℤ) ∣ h.eval (r : ℤ) ∧ r < ℓ := by
  unfold goodPrime at hg
  split_ifs at hg with hc
  obtain ⟨h7, hpr, hsep⟩ := hc
  have hp : ℓ.Prime := (isPrimeB_iff ℓ).1 hpr
  haveI : Fact ℓ.Prime := ⟨hp⟩
  have hD := (sepModB_iff hm hpos ℓ).1 hsep
  refine ⟨hp, h7, ?_, ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
    · exact not_dvd_thirty hp h7 h1
    · exact hD (Int.natCast_dvd.2 h1)
  · have := rootModP_spec hg
    rwa [peval_eq, toPoly_coeffs] at this
  · exact List.mem_range.1 (List.mem_of_find?_eq_some hg)

theorem goodPrime_isSome (hm : h.Monic) (hpos : 0 < h.natDegree) {ℓ : ℕ} (hp : ℓ.Prime)
    (hn : ¬ ℓ ∣ 30 * h.discr.natAbs) (hroot : ∃ _ : Fact ℓ.Prime, 0 < rootCountMod h ℓ) :
    (goodPrime (coeffs h) ℓ).isSome := by
  obtain ⟨hF, hr⟩ := hroot
  have h7 := ge_seven_of hp hn
  have hsep : sepModB (coeffs h) ℓ = true := (sepModB_iff hm hpos ℓ).2 (not_dvd_discr_of hn)
  unfold goodPrime
  rw [if_pos ⟨h7, (isPrimeB_iff ℓ).2 hp, hsep⟩]
  exact rootModP_isSome ℓ hr

/-- The list before truncation. -/
def goodList (hc : List ℤ) (B : ℕ) : List (ℕ × ℕ) :=
  (List.range (B + 1)).filterMap fun ℓ => (goodPrime hc ℓ).map fun r => (ℓ, r)

theorem primeList_eq (hc : List ℤ) (B : ℕ) : primeList hc B = (goodList hc B).take 3 := rfl

theorem mem_goodList {hc : List ℤ} {B ℓ r : ℕ} :
    (ℓ, r) ∈ goodList hc B ↔ ℓ ≤ B ∧ goodPrime hc ℓ = some r := by
  unfold goodList
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨ℓ', hℓ', hs⟩
    rw [Option.map_eq_some_iff] at hs
    obtain ⟨r', hr', he⟩ := hs
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨Nat.lt_succ_iff.1 (List.mem_range.1 hℓ'), hr'⟩
  · rintro ⟨hB, hs⟩
    exact ⟨ℓ, List.mem_range.2 (Nat.lt_succ_of_le hB), by rw [hs]; rfl⟩

theorem mem_primeList {hc : List ℤ} {B ℓ r : ℕ} (h1 : (ℓ, r) ∈ primeList hc B) :
    ℓ ≤ B ∧ goodPrime hc ℓ = some r :=
  mem_goodList.1 (List.mem_of_mem_take h1)

theorem goodList_pairwise (hc : List ℤ) (B : ℕ) :
    (goodList hc B).Pairwise fun p q => p.1 < q.1 := by
  unfold goodList
  refine List.Pairwise.filterMap _ ?_ (List.pairwise_lt_range (n := B + 1))
  intro a b hab p hp q hq
  rw [Option.map_eq_some_iff] at hp hq
  obtain ⟨_, -, rfl⟩ := hp
  obtain ⟨_, -, rfl⟩ := hq
  exact hab

theorem primeList_pairwise (hc : List ℤ) (B : ℕ) :
    (primeList hc B).Pairwise fun p q => p.1 < q.1 :=
  (goodList_pairwise hc B).sublist (List.take_sublist _ _)

theorem primeList_length {hc : List ℤ} {B : ℕ} {l₁ l₂ l₃ : ℕ} (h12 : l₁ ≠ l₂) (h13 : l₁ ≠ l₃)
    (h23 : l₂ ≠ l₃) (hl : ∀ l ∈ ({l₁, l₂, l₃} : Set ℕ), l ≤ B ∧ (goodPrime hc l).isSome) :
    (primeList hc B).length = 3 := by
  classical
  have hmem : ∀ l ∈ ({l₁, l₂, l₃} : Set ℕ), l ∈ (goodList hc B).map Prod.fst := by
    intro l hl'
    obtain ⟨hB, hs⟩ := hl l hl'
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
    exact List.mem_map.2 ⟨(l, r), mem_goodList.2 ⟨hB, hr⟩, rfl⟩
  have hpw : ((goodList hc B).map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.2 (goodList_pairwise hc B)
  have hnd : ((goodList hc B).map Prod.fst).Nodup := hpw.imp fun h => ne_of_lt h
  have hsub : ({l₁, l₂, l₃} : Finset ℕ) ⊆ ((goodList hc B).map Prod.fst).toFinset := by
    intro l hl'
    rw [List.mem_toFinset]
    apply hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with rfl | rfl | rfl <;> simp
  have hcard : ({l₁, l₂, l₃} : Finset ℕ).card = 3 := Finset.card_eq_three.2 ⟨_, _, _, h12, h13, h23, rfl⟩
  have hlen : 3 ≤ (goodList hc B).length := by
    have := Finset.card_le_card hsub
    rw [hcard, List.toFinset_card_of_nodup hnd, List.length_map] at this
    exact this
  rw [primeList_eq, List.length_take]
  omega
end GaloisGroups.E2E.NumberTheoryProg

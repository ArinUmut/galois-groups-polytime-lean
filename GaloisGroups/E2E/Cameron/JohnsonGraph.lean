import Mathlib
import GaloisGroups.E2E.Cameron.JohnsonRec
import GaloisGroups.CartesianPower

/-!
# Cartesian products, prime factorizations and Lemma 2.9

* `boxPi F`: the Cartesian product of a family of graphs `F c` on `V c`; `x ~ y` when `x` and `y` differ
  in exactly one coordinate `c` and `F c`-adjacent there. For a constant family over `Fin r` this is the
  repository's `powAdj` (`boxPi_const_adj`). `johnsonPow α k r = J(α, k)^{□r}`.
* `IsPrimeGraph`, `CartFactorization`: prime graphs and prime factorizations of a graph, with the
  coordinates of every vertex (the output of the factorization algorithm of [FHS85]).
* The literature enters as three hypotheses, stated as `Prop`s: `SabidussiUnique` [Sab60],
  `ImrichMillerPower` [HIK11, §6.2] and `FHSFactorization` [FHS85] (existence; the running time belongs
  to the cost interface).
* Lemma 2.9 (b): `johnson_connected`, `johnson_isPrimeGraph`.
* Lemma 2.9 (c): `johnson_aut_induced` (in `JohnsonRec`, proved from Lemma 3.2, no hypothesis) and,
  under `ImrichMillerPower`, `aut_johnsonPow`: every automorphism of `J(α, k)^{□r}` acts in product form
  `x ↦ (σ_c (x_{π c}))_c` with `σ_c ∈ Sym(α)`; `wreath_aut` is the converse.
-/

namespace GaloisGroups

open Finset

/-- The Cartesian product of a family of graphs. -/
def boxPi {ι : Type*} {V : ι → Type*} (F : ∀ c, SimpleGraph (V c)) : SimpleGraph (∀ c, V c) where
  Adj x y := ∃ c, (F c).Adj (x c) (y c) ∧ ∀ d, d ≠ c → x d = y d
  symm := ⟨fun _ _ ⟨c, h, h'⟩ => ⟨c, h.symm, fun d hd => (h' d hd).symm⟩⟩
  loopless := ⟨fun _ ⟨_, h, _⟩ => h.ne rfl⟩

theorem boxPi_adj {ι : Type*} {V : ι → Type*} {F : ∀ c, SimpleGraph (V c)} {x y : ∀ c, V c} :
    (boxPi F).Adj x y ↔ ∃ c, (F c).Adj (x c) (y c) ∧ ∀ d, d ≠ c → x d = y d := Iff.rfl

/-- For a constant family over `Fin r`, `boxPi` is the Cartesian power of `CartesianPower`. -/
theorem boxPi_const_adj {V : Type*} {r : ℕ} (F : SimpleGraph V) {x y : Fin r → V} :
    (boxPi fun _ : Fin r => F).Adj x y ↔ powAdj F x y := Iff.rfl

/-- Componentwise isomorphisms give an isomorphism of the products. -/
def boxPiCongr {ι : Type*} {V W : ι → Type*} {F : ∀ c, SimpleGraph (V c)}
    {F' : ∀ c, SimpleGraph (W c)} (φ : ∀ c, F c ≃g F' c) : boxPi F ≃g boxPi F' where
  toEquiv := Equiv.piCongrRight fun c => (φ c).toEquiv
  map_rel_iff' {x y} := by
    change (∃ c, (F' c).Adj (φ c (x c)) (φ c (y c)) ∧ ∀ d, d ≠ c → φ d (x d) = φ d (y d)) ↔ _
    simp only [(φ _).map_adj_iff, (φ _).injective.eq_iff]
    rfl

theorem boxPiCongr_apply {ι : Type*} {V W : ι → Type*} {F : ∀ c, SimpleGraph (V c)}
    {F' : ∀ c, SimpleGraph (W c)} (φ : ∀ c, F c ≃g F' c) (x : ∀ c, V c) (c : ι) :
    boxPiCongr φ x c = φ c (x c) := rfl

/-- Permuting the coordinates of a Cartesian power. -/
def boxPiPerm {ι V : Type*} (F : SimpleGraph V) (π : Equiv.Perm ι) :
    boxPi (fun _ : ι => F) ≃g boxPi (fun _ : ι => F) where
  toFun x c := x (π c)
  invFun x c := x (π.symm c)
  left_inv x := funext fun c => by simp
  right_inv x := funext fun c => by simp
  map_rel_iff' {x y} := by
    change (∃ c, F.Adj (x (π c)) (y (π c)) ∧ ∀ d, d ≠ c → x (π d) = y (π d)) ↔
      ∃ c, F.Adj (x c) (y c) ∧ ∀ d, d ≠ c → x d = y d
    constructor
    · rintro ⟨c, h, h'⟩
      refine ⟨π c, h, fun d hd => ?_⟩
      have := h' (π.symm d) fun e => hd (by rw [← e, Equiv.apply_symm_apply])
      rwa [Equiv.apply_symm_apply] at this
    · rintro ⟨c, h, h'⟩
      refine ⟨π.symm c, by rwa [Equiv.apply_symm_apply], fun d hd => h' (π d) fun e => hd ?_⟩
      rw [← e, Equiv.symm_apply_apply]

theorem boxPiPerm_apply {ι V : Type*} (F : SimpleGraph V) (π : Equiv.Perm ι) (x : ι → V) (c : ι) :
    boxPiPerm F π x c = x (π c) := rfl

/-- `J(α, k)^{□r}`. -/
abbrev johnsonPow (α : Type*) [DecidableEq α] (k r : ℕ) :
    SimpleGraph (Fin r → {S : Finset α // S.card = k}) :=
  boxPi fun _ : Fin r => johnsonGraph α k

/-! ### Prime graphs and prime factorizations -/

/-- A graph is prime if it is connected, has at least two vertices, and is not isomorphic to a
Cartesian product of two graphs with at least two vertices each. -/
def IsPrimeGraph {V : Type} (F : SimpleGraph V) : Prop :=
  F.Connected ∧ Nontrivial V ∧ ∀ (A B : Type) (G₁ : SimpleGraph A) (G₂ : SimpleGraph B),
    Nontrivial A → Nontrivial B → IsEmpty (F ≃g G₁ □ G₂)

/-- A factorization of `Γ` into prime graphs, with the coordinates of every vertex: the output of the
algorithm of Feigenbaum, Hershberger and Schäffer [FHS85]. -/
structure CartFactorization {Ω : Type} (Γ : SimpleGraph Ω) where
  /-- The number of factors. -/
  r : ℕ
  /-- The vertex types of the factors. -/
  V : Fin r → Type
  [fintype : ∀ c, Fintype (V c)]
  [decEq : ∀ c, DecidableEq (V c)]
  /-- The factors. -/
  F : ∀ c, SimpleGraph (V c)
  [decAdj : ∀ c, DecidableRel (F c).Adj]
  prime : ∀ c, IsPrimeGraph (F c)
  /-- The coordinates: an isomorphism `Γ ≅ F₁ □ ⋯ □ F_r`. -/
  iso : Γ ≃g boxPi F

attribute [instance] CartFactorization.fintype CartFactorization.decEq CartFactorization.decAdj

/-- **Sabidussi's theorem** [Sab60] (G. Sabidussi, *Graph multiplication*, Math. Z. 72 (1960),
446–457), as quoted in Lemma 2.9 (a): every connected graph has a unique factorization into prime graphs
with respect to the Cartesian product, up to the order of the factors. Used form, for finite graphs: two
prime factorizations of a connected finite graph have the same number of factors, and after a
permutation of the factors corresponding factors are isomorphic. -/
def SabidussiUnique : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (Γ : SimpleGraph Ω), Γ.Connected → ∀ P Q : CartFactorization Γ,
    ∃ π : Fin P.r ≃ Fin Q.r, ∀ c, Nonempty (P.F c ≃g Q.F (π c))

/-- **Imrich–Miller** [HIK11, §6.2] (R. Hammack, W. Imrich, S. Klavžar, *Handbook of Product Graphs*,
2nd ed., CRC Press 2011), as quoted in the proof of Lemma 2.9 (c): every automorphism of a connected graph
with prime factorization `F₁ □ ⋯ □ F_r` permutes the factors, acting by isomorphisms `F_{π(i)} → F_i` for a
permutation `π`. Used form: for a prime graph `F`, every automorphism of `F^{□r}` is
`x ↦ (ψ_c (x_{π c}))_c` with `π ∈ S_r` and `ψ_c ∈ Aut F`. -/
def ImrichMillerPower : Prop :=
  ∀ (V : Type) [Fintype V] (F : SimpleGraph V), IsPrimeGraph F → ∀ (r : ℕ)
    (φ : boxPi (fun _ : Fin r => F) ≃g boxPi (fun _ : Fin r => F)),
    ∃ (π : Equiv.Perm (Fin r)) (ψ : Fin r → (F ≃g F)), ∀ x c, φ x c = ψ c (x (π c))

/-- **Feigenbaum–Hershberger–Schäffer** [FHS85] (J. Feigenbaum, J. Hershberger, A. A. Schäffer, *A
polynomial time algorithm for finding the prime factors of Cartesian-product graphs*, Discrete Appl.
Math. 12 (1985), 123–138), as quoted in Lemma 2.9 (a): the prime factorization of a connected graph,
with the coordinates of every vertex, is computed in polynomial time. This `Prop` records the existence
of the output; the running time is part of the oracle specification of the cost interface. -/
def FHSFactorization : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (Γ : SimpleGraph Ω), Γ.Connected → Nonempty (CartFactorization Γ)

/-! ### Lemma 2.9 (b): `J(α, k)` is connected and prime -/

section Johnson

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem johnson_reachable {k : ℕ} (S R : {S : Finset α // S.card = k}) :
    (johnsonGraph α k).Reachable S R := by
  suffices h : ∀ n, ∀ S : {S : Finset α // S.card = k}, #(S.1 \ R.1) = n →
      (johnsonGraph α k).Reachable S R from h _ S rfl
  intro n
  induction n with
  | zero =>
    intro S hS
    have hsub : S.1 ⊆ R.1 := sdiff_eq_empty_iff_subset.1 (card_eq_zero.1 hS)
    have : S = R := Subtype.ext (eq_of_subset_of_card_le hsub (by rw [S.2, R.2]))
    rw [this]
  | succ n ih =>
    intro S hS
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < #(S.1 \ R.1))
    have hRS : 0 < #(R.1 \ S.1) := by
      have h1 := card_sdiff_add_card_inter S.1 R.1
      have h2 := card_sdiff_add_card_inter R.1 S.1
      rw [inter_comm] at h2
      have h3 := S.2
      have h4 := R.2
      omega
    obtain ⟨b, hb⟩ := card_pos.1 hRS
    have hex := jadj_exchange S.2 (mem_sdiff.1 ha).1 (mem_sdiff.1 hb).2
    let S' : {S : Finset α // S.card = k} := ⟨insert b (S.1.erase a), hex.2.1⟩
    have hadj : (johnsonGraph α k).Adj S S' := hex.2.2
    have hbR := (mem_sdiff.1 hb).1
    have heq : S'.1 \ R.1 = (S.1 \ R.1).erase a := by
      ext x
      simp only [S', mem_sdiff, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨hxa, hxS⟩, hxR⟩
        · exact absurd hbR hxR
        · exact ⟨hxa, hxS, hxR⟩
      · rintro ⟨hxa, hxS, hxR⟩
        exact ⟨Or.inr ⟨hxa, hxS⟩, hxR⟩
    have hS' : #(S'.1 \ R.1) = n := by
      rw [heq, card_erase_of_mem ha]
      omega
    exact hadj.reachable.trans (ih S' hS')

theorem johnson_nonempty {k : ℕ} (hm : k ≤ Fintype.card α) :
    Nonempty {S : Finset α // S.card = k} := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k) (by rw [card_univ]; exact hm)
  exact ⟨⟨S, hS⟩⟩

/-- **Lemma 2.9 (b), connectivity.** `J(α, k)` is connected for `k ≤ |α|`. -/
theorem johnson_connected {k : ℕ} (hm : k ≤ Fintype.card α) : (johnsonGraph α k).Connected := by
  have := johnson_nonempty (α := α) hm
  exact ⟨johnson_reachable⟩

theorem johnson_nontrivial {k : ℕ} (hk : 1 ≤ k) (hm : k < Fintype.card α) :
    Nontrivial {S : Finset α // S.card = k} := by
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset α)) (n := k) (by rw [card_univ]; omega)
  obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card
    (show #S < #(univ : Finset α) by rw [card_univ]; omega)
  obtain ⟨y, hy⟩ := card_pos.1 (show 0 < #S by omega)
  have hex := jadj_exchange hS hy hx
  exact ⟨⟨S, hS⟩, ⟨_, hex.2.1⟩, fun e => jadj_ne hex (congrArg Subtype.val e)⟩

end Johnson

/-- **Lemma 2.9 (b).** `J(α, k)` is a prime graph for `1 ≤ k < |α|`. -/
theorem johnson_isPrimeGraph {α : Type} [Fintype α] [DecidableEq α] {k : ℕ} (hk : 1 ≤ k)
    (hm : k < Fintype.card α) : IsPrimeGraph (johnsonGraph α k) := by
  have hconn := johnson_connected (α := α) (k := k) (by omega)
  have := johnson_nontrivial (α := α) hk hm
  refine ⟨hconn, inferInstance, fun A B G₁ G₂ hA hB => ⟨fun e => ?_⟩⟩
  have hprod : (G₁ □ G₂).Connected := e.connected_iff.1 hconn
  obtain ⟨S⟩ := johnson_nonempty (α := α) (k := k) (by omega)
  exact (johnson_prime hprod.ofBoxProdLeft hprod.ofBoxProdRight S).false e

/-! ### Lemma 2.9 (c): `Aut (J(α, k)^{□r}) = S_α ≀ S_r` -/

section Aut

variable {α : Type} [Fintype α] [DecidableEq α]

/-- **Lemma 2.9 (c), under Imrich–Miller.** For `1 ≤ k` and `|α| > 2k`, every automorphism of
`J(α, k)^{□r}` acts in product form: there are `π ∈ S_r` and `σ_c ∈ Sym(α)` with
`φ(x)_c = σ_c(x_{π c})`. The factor automorphisms are induced by `Sym(α)` by `johnson_aut_induced`. -/
theorem aut_johnsonPow (hIM : ImrichMillerPower) {k r : ℕ} (hk : 1 ≤ k)
    (hm : 2 * k < Fintype.card α) (φ : johnsonPow α k r ≃g johnsonPow α k r) :
    ∃ (π : Equiv.Perm (Fin r)) (σ : Fin r → Equiv.Perm α),
      ∀ x c, (φ x c).1 = (x (π c)).1.map (σ c).toEmbedding := by
  obtain ⟨π, ψ, hψ⟩ := hIM _ (johnsonGraph α k) (johnson_isPrimeGraph hk (by omega)) r φ
  choose σ hσ using fun c => johnson_aut_induced hk hm (ψ c)
  exact ⟨π, σ, fun x c => by rw [hψ x c, hσ c]⟩

/-- **Lemma 2.9 (c), converse.** Every element of `S_α ≀ S_r` in product action is an automorphism of
`J(α, k)^{□r}`. -/
def wreathAut {k r : ℕ} (π : Equiv.Perm (Fin r)) (σ : Fin r → Equiv.Perm α) :
    johnsonPow α k r ≃g johnsonPow α k r :=
  (boxPiPerm _ π).trans (boxPiCongr fun c => johnsonRelabel (σ c) k)

theorem wreathAut_apply {k r : ℕ} (π : Equiv.Perm (Fin r)) (σ : Fin r → Equiv.Perm α)
    (x : Fin r → {S : Finset α // S.card = k}) (c : Fin r) :
    (wreathAut π σ x c).1 = (x (π c)).1.map (σ c).toEmbedding := rfl

end Aut

end GaloisGroups

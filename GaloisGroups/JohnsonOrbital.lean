import Mathlib

/-!
# The Johnson orbital (Lemma 3.1)

**Part (a).** Let `Δ` have at least two points and let `G` be a group of permutations of `Δ^k` all
of whose elements are in product form, `g z (τ l) = σ l (z l)`; that is, `G ≤ Sym(Δ) ≀ S_k` in
product action. If `G` is primitive, then it acts transitively on the coordinates
(`top_transitive_of_isPreprimitive`). For a set `O` of coordinates that is invariant under the
coordinate action, the points that agree with a fixed point on `O` form a block.

**Part (b), the parity step.** Let `Sym(α)` act on a set. If some odd permutation fixes the point
`x`, then every point in the `Sym(α)`-orbit of `x` is reached from `x` by an even permutation
(`exists_alternating_smul_eq`). For a pair `(S, S')` of subsets of `α` (acting by images) whose union
misses at least two points, a transposition of two missed points fixes the pair
(`exists_even_pair`). The same holds for a single subset (`exists_even_finset`). With
`|S| = |S'| = k`, `|S ∩ S'| = k - 1` and `m - k - 1 ≥ 2`, this shows that `A_m` has the same orbits
as `S_m` on such pairs and on `k`-sets.
-/

namespace GaloisGroups

open Equiv

open scoped Pointwise

section Top

variable {Δ : Type*} {k : ℕ}

theorem productForm_mul {g₁ g₂ : Perm (Fin k → Δ)} {τ₁ τ₂ : Perm (Fin k)}
    {σ₁ σ₂ : Fin k → Perm Δ} (h₁ : ∀ z l, g₁ z (τ₁ l) = σ₁ l (z l))
    (h₂ : ∀ z l, g₂ z (τ₂ l) = σ₂ l (z l)) :
    ∀ z l, (g₁ * g₂) z ((τ₁ * τ₂) l) = (σ₁ (τ₂ l) * σ₂ l) (z l) := by
  intro z l
  simp only [Perm.mul_apply, h₁, h₂]

theorem productForm_inv {g : Perm (Fin k → Δ)} {τ : Perm (Fin k)} {σ : Fin k → Perm Δ}
    (h : ∀ z l, g z (τ l) = σ l (z l)) :
    ∀ z l, g⁻¹ z (τ⁻¹ l) = (σ (τ⁻¹ l))⁻¹ (z l) := by
  intro z l
  have h1 := h (g⁻¹ z) (τ⁻¹ l)
  have e1 : g (g⁻¹ z) = z := by simp
  have e2 : τ (τ⁻¹ l) = l := by simp
  rw [e1, e2] at h1
  rw [h1]
  simp

/-- **Lemma 3.1 (a).** Let `Δ` have at least two points, and let `G` be a primitive group of
permutations of `Δ^k` each of whose elements is in product form, that is, `G ≤ Sym(Δ) ≀ S_k` in
product action. Then `G` acts transitively on the coordinates. -/
theorem top_transitive_of_isPreprimitive [Nontrivial Δ] {G : Subgroup (Perm (Fin k → Δ))}
    [hG : MulAction.IsPreprimitive G (Fin k → Δ)]
    (hprod : ∀ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm Δ, ∀ z l, g z (τ l) = σ l (z l))
    (i j : Fin k) :
    ∃ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm Δ,
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j := by
  -- the coordinates reachable from `i`
  obtain ⟨O, hO⟩ : ∃ O : Set (Fin k), ∀ c, c ∈ O ↔ ∃ g ∈ G, ∃ τ : Perm (Fin k),
      ∃ σ : Fin k → Perm Δ, (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = c :=
    ⟨{c | ∃ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm Δ,
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = c}, fun _ => Iff.rfl⟩
  have hiO : i ∈ O := (hO i).2 ⟨1, G.one_mem, 1, fun _ => 1, fun _ _ => rfl, rfl⟩
  have hfwd : ∀ g ∈ G, ∀ (τ : Perm (Fin k)) (σ : Fin k → Perm Δ),
      (∀ z l, g z (τ l) = σ l (z l)) → ∀ c ∈ O, τ c ∈ O := by
    intro g hg τ σ hform c hc
    obtain ⟨g₀, hg₀, τ₀, σ₀, hform₀, hτ₀⟩ := (hO c).1 hc
    refine (hO _).2 ⟨g * g₀, G.mul_mem hg hg₀, τ * τ₀, _, productForm_mul hform hform₀, ?_⟩
    rw [Perm.mul_apply, hτ₀]
  have hbwd : ∀ g ∈ G, ∀ (τ : Perm (Fin k)) (σ : Fin k → Perm Δ),
      (∀ z l, g z (τ l) = σ l (z l)) → ∀ l, τ l ∈ O → l ∈ O := by
    intro g hg τ σ hform l hl
    have h1 := hfwd g⁻¹ (G.inv_mem hg) τ⁻¹ _ (productForm_inv hform) _ hl
    have e : τ⁻¹ (τ l) = l := by simp
    rwa [e] at h1
  by_contra hj
  have hjO : j ∉ O := fun h => hj ((hO j).1 h)
  obtain ⟨x⟩ : Nonempty (Fin k → Δ) := inferInstance
  obtain ⟨B, hBm⟩ : ∃ B : Set (Fin k → Δ), ∀ w, w ∈ B ↔ ∀ c ∈ O, w c = x c :=
    ⟨{w | ∀ c ∈ O, w c = x c}, fun _ => Iff.rfl⟩
  -- the translates of `B`
  have hchar : ∀ g : G, ∀ w, w ∈ g • B ↔ ∀ c ∈ O, w c = (g : Perm (Fin k → Δ)) x c := by
    intro g w
    obtain ⟨τ, σ, hform⟩ := hprod g g.2
    rw [Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩ c hc
      have e : τ (τ⁻¹ c) = c := by simp
      have hl : τ⁻¹ c ∈ O := hbwd g g.2 τ σ hform _ (by rw [e]; exact hc)
      calc (g • y) c = (g : Perm (Fin k → Δ)) y (τ (τ⁻¹ c)) := by rw [e]; rfl
        _ = σ (τ⁻¹ c) (y (τ⁻¹ c)) := hform y _
        _ = σ (τ⁻¹ c) (x (τ⁻¹ c)) := by rw [(hBm y).1 hy _ hl]
        _ = (g : Perm (Fin k → Δ)) x (τ (τ⁻¹ c)) := (hform x _).symm
        _ = (g : Perm (Fin k → Δ)) x c := by rw [e]
    · intro hw
      refine ⟨(g : Perm (Fin k → Δ))⁻¹ w, (hBm _).2 fun c hc => ?_, ?_⟩
      · have h1 := hform ((g : Perm (Fin k → Δ))⁻¹ w) c
        have e : (g : Perm (Fin k → Δ)) ((g : Perm (Fin k → Δ))⁻¹ w) = w := by simp
        rw [e, hw _ (hfwd g g.2 τ σ hform c hc), hform x c] at h1
        exact ((σ c).injective h1).symm
      · show (g : Perm (Fin k → Δ)) ((g : Perm (Fin k → Δ))⁻¹ w) = w
        simp
  have hB : MulAction.IsBlock G B := by
    rw [MulAction.isBlock_iff_smul_eq_or_disjoint]
    intro g
    by_cases hgx : ∀ c ∈ O, (g : Perm (Fin k → Δ)) x c = x c
    · left
      ext w
      rw [hchar, hBm]
      constructor
      · intro hw c hc
        rw [hw c hc, hgx c hc]
      · intro hw c hc
        rw [hgx c hc]
        exact hw c hc
    · right
      rw [Set.disjoint_left]
      intro w hw hwB
      apply hgx
      intro c hc
      rw [← (hchar g w).1 hw c hc]
      exact (hBm w).1 hwB c hc
  rcases hG.isTrivialBlock_of_isBlock hB with hsub | huniv
  · obtain ⟨d, hd⟩ := exists_ne (x j)
    have h1 : Function.update x j d ∈ B := by
      rw [hBm]
      intro c hc
      have hcj : c ≠ j := fun h => hjO (h ▸ hc)
      rw [Function.update_of_ne hcj]
    have h2 : x ∈ B := (hBm x).2 fun _ _ => rfl
    have h3 := congrFun (hsub h1 h2) j
    rw [Function.update_self] at h3
    exact hd h3
  · obtain ⟨d, hd⟩ := exists_ne (x i)
    have h1 : Function.update x i d ∈ B := by
      rw [huniv]
      exact Set.mem_univ _
    have h2 := (hBm _).1 h1 i hiO
    rw [Function.update_self] at h2
    exact hd h2

end Top

/-! ### The parity step -/

section Parity

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- If an odd permutation fixes `x`, every point of the orbit of `x` under `Sym(α)` is reached from `x`
by an even permutation. -/
theorem exists_alternating_smul_eq {X : Type*} [MulAction (Perm α) X] {x y : X}
    (hodd : ∃ ρ : Perm α, Perm.sign ρ = -1 ∧ ρ • x = x) {σ : Perm α} (hσ : σ • x = y) :
    ∃ τ ∈ alternatingGroup α, τ • x = y := by
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h
  · exact ⟨σ, Perm.mem_alternatingGroup.2 h, hσ⟩
  · obtain ⟨ρ, hρ, hρx⟩ := hodd
    refine ⟨σ * ρ, ?_, ?_⟩
    · rw [Perm.mem_alternatingGroup, Perm.sign_mul, h, hρ]
      decide
    · rw [mul_smul, hρx, hσ]

omit [Fintype α] in
/-- A transposition of two points outside `S` fixes `S`. -/
theorem swap_smul_finset {u v : α} {S : Finset α} (hu : u ∉ S) (hv : v ∉ S) :
    swap u v • S = S := by
  have h : ∀ s ∈ S, swap u v • s = s := fun s hs =>
    swap_apply_of_ne_of_ne (fun h => hu (h ▸ hs)) (fun h => hv (h ▸ hs))
  ext w
  rw [Finset.mem_smul_finset]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [h s hs]
    exact hs
  · intro hw
    exact ⟨w, hw, h w hw⟩

/-- Two distinct points outside a set that misses at least two points. -/
theorem exists_two_outside {U : Finset α} (h2 : U.card + 2 ≤ Fintype.card α) :
    ∃ u v, u ∉ U ∧ v ∉ U ∧ u ≠ v := by
  have h1 : U.card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]; omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h1
  have h3 : (insert u U).card < (Finset.univ : Finset α).card := by
    rw [Finset.card_univ]
    have := Finset.card_insert_le u U
    omega
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  rw [Finset.mem_insert, not_or] at hv
  exact ⟨u, v, hu, hv.2, Ne.symm hv.1⟩

/-- **Lemma 3.1 (b), parity step for pairs.** If `S ∪ S'` misses at least two points of `α`, then
any permutation mapping `(S, S')` to `(T, T')` can be replaced by an even one. -/
theorem exists_even_pair {S S' T T' : Finset α} (h2 : (S ∪ S').card + 2 ≤ Fintype.card α)
    {σ : Perm α} (hσ : σ • (S, S') = (T, T')) :
    ∃ τ ∈ alternatingGroup α, τ • (S, S') = (T, T') := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_two_outside h2
  rw [Finset.mem_union, not_or] at hu hv
  refine exists_alternating_smul_eq ⟨swap u v, Perm.sign_swap huv, ?_⟩ hσ
  rw [Prod.smul_mk, swap_smul_finset hu.1 hv.1, swap_smul_finset hu.2 hv.2]

/-- **Lemma 3.1 (b), parity step for single sets.** If `S` misses at least two points of `α`, any
permutation mapping `S` to `T` can be replaced by an even one. -/
theorem exists_even_finset {S T : Finset α} (h2 : S.card + 2 ≤ Fintype.card α) {σ : Perm α}
    (hσ : σ • S = T) : ∃ τ ∈ alternatingGroup α, τ • S = T := by
  obtain ⟨u, v, hu, hv, huv⟩ := exists_two_outside h2
  exact exists_alternating_smul_eq ⟨swap u v, Perm.sign_swap huv, swap_smul_finset hu hv⟩ hσ

end Parity

end GaloisGroups

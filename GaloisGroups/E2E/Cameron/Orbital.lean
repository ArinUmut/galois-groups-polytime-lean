import Mathlib
import GaloisGroups.E2E.Cameron.Branch
import GaloisGroups.JohnsonTransitive

/-!
# Lemma 3.1 (b): the Johnson orbital

For a Cameron group `G` of type `(m, k, r)` via `ι₀` (`A_m^r ≤ G ≤ S_m ≀ S_r` in product action), with
the coordinate action transitive (Lemma 3.1 (a)), the edge set of `Γ_J = J(m, k)^{□r}` (pulled back
along `ι₀`) is invariant under `G` (`gammaJ_invariant`), and `G` is transitive on its ordered edges
(`gammaJ_orbital`). So `Γ_J` is a self-paired orbital of `G`, and the graph is `J(m, k)^{□r}`
(`gammaJIso`). The two transitivity facts are the repository's `johnson_pair_alternating` and
`exists_alternating_smul_finset`.
-/

namespace GaloisGroups

open Equiv Finset

open scoped Pointwise

theorem smul_finset_eq_map {α : Type*} [DecidableEq α] (σ : Perm α) (S : Finset α) :
    σ • S = S.map σ.toEmbedding := by
  ext x
  rw [mem_smul_finset, mem_map_equiv]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨σ.symm x, h, by simp⟩

theorem actVia_apply {Ω : Type} {m k r : ℕ} (ι : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k}))
    (w : Wr m r) (ω : Ω) : ι (actVia ι w ω) = Wr.prodAct k w (ι ω) := by
  simp [actVia]

/-- Elements of `S_m ≀ S_r` preserve `Γ_J`; hence so does every `G ≤ S_m ≀ S_r`. -/
theorem gammaJ_invariant {Ω : Type} {m k r : ℕ}
    (ι : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k})) (w : Wr m r) (ω ω' : Ω) :
    (gammaJ ι).Adj (actVia ι w ω) (actVia ι w ω') ↔ (gammaJ ι).Adj ω ω' := by
  change (johnsonPow (Fin m) k r).Adj (ι _) (ι _) ↔ (johnsonPow (Fin m) k r).Adj (ι ω) (ι ω')
  rw [actVia_apply, actVia_apply, (Wr.prodAct k w).map_adj_iff]

/-- **Lemma 3.1 (b).** For a Cameron group as above (`1 ≤ k`, `2k < m`, `m ≥ 5`), `G` is transitive on
the ordered edges of `Γ_J`. -/
theorem gammaJ_orbital {Ω : Type} {G : Subgroup (Perm Ω)} {m k r : ℕ}
    {ι₀ : Ω ≃ (Fin r → {S : Finset (Fin m) // S.card = k})} (hk : 1 ≤ k) (hm : 2 * k < m)
    (h5 : 5 ≤ m) (hbase : (Wr.altBase m r).map (actVia ι₀) ≤ G)
    (htop : ∀ c c' : Fin r, ∃ w : Wr m r, actVia ι₀ w ∈ G ∧ w.right c = c')
    {ω₁ ω₂ ω₁' ω₂' : Ω} (h : (gammaJ ι₀).Adj ω₁ ω₂) (h' : (gammaJ ι₀).Adj ω₁' ω₂') :
    ∃ g ∈ G, g ω₁ = ω₁' ∧ g ω₂ = ω₂' := by
  obtain ⟨c, hc, hrest⟩ := h
  obtain ⟨c', hc', hrest'⟩ := h'
  obtain ⟨w, hwG, hwc⟩ := htop c c'
  set x₁ := Wr.prodAct k w (ι₀ ω₁)
  set y₁ := Wr.prodAct k w (ι₀ ω₂)
  have hwinv : w.right⁻¹ c' = c := by rw [Perm.inv_eq_iff_eq]; exact hwc.symm
  -- `x₁` and `y₁` agree outside `c'` and are adjacent at `c'`
  have hagree : ∀ d, d ≠ c' → x₁ d = y₁ d := by
    intro d hd
    apply Subtype.ext
    rw [Wr.prodAct_apply, Wr.prodAct_apply, hrest (w.right⁻¹ d) fun e => hd (by
      rw [← hwc, ← e]
      simp)]
  have hx₁ : x₁ c' = johnsonRelabel (w.left c') k (ι₀ ω₁ c) := by
    apply Subtype.ext
    rw [Wr.prodAct_apply, hwinv]
    rfl
  have hy₁ : y₁ c' = johnsonRelabel (w.left c') k (ι₀ ω₂ c) := by
    apply Subtype.ext
    rw [Wr.prodAct_apply, hwinv]
    rfl
  have hadj₁ : (johnsonGraph (Fin m) k).Adj (x₁ c') (y₁ c') := by
    rw [hx₁, hy₁, (johnsonRelabel (w.left c') k).map_adj_iff]
    exact hc
  -- the base element
  have hm3 : k + 3 ≤ Fintype.card (Fin m) := by rw [Fintype.card_fin]; omega
  have hm2 : ∀ d, (x₁ d).1.card + 2 ≤ Fintype.card (Fin m) := by
    intro d
    rw [(x₁ d).2, Fintype.card_fin]
    omega
  obtain ⟨t₀, ht₀, ht₀e⟩ := johnson_pair_alternating (x₁ c').2 (y₁ c').2 (ι₀ ω₁' c').2
    (ι₀ ω₂' c').2 ((johnsonGraph_adj_iff _ _).1 hadj₁).2.2 ((johnsonGraph_adj_iff _ _).1 hc').2.2 hm3
  choose t ht hte using fun d => exists_alternating_smul_finset
    (S := (x₁ d).1) (T := (ι₀ ω₁' d).1) (by rw [(x₁ d).2, (ι₀ ω₁' d).2]) (hm2 d)
  let u : Fin r → Perm (Fin m) := Function.update t c' t₀
  have hu : ∀ d, u d ∈ alternatingGroup (Fin m) := by
    intro d
    by_cases hd : d = c'
    · subst hd
      simpa [u] using ht₀
    · simpa [u, Function.update_of_ne hd] using ht d
  have hpair := ht₀e
  rw [Prod.smul_mk, Prod.mk.injEq, smul_finset_eq_map, smul_finset_eq_map] at hpair
  set n : Wr m r := SemidirectProduct.inl u
  have hnG : actVia ι₀ n ∈ G := hbase ⟨n, Wr.inl_mem_altBase hu, rfl⟩
  refine ⟨actVia ι₀ (n * w), by rw [map_mul]; exact G.mul_mem hnG hwG, ?_, ?_⟩
  · apply ι₀.injective
    rw [actVia_apply, Wr.prodAct_mul]
    funext d
    apply Subtype.ext
    rw [Wr.prodAct_apply]
    change (x₁ d).1.map (u d).toEmbedding = (ι₀ ω₁' d).1
    by_cases hd : d = c'
    · subst hd
      simp only [u, Function.update_self]
      exact hpair.1
    · simp only [u, Function.update_of_ne hd]
      rw [← smul_finset_eq_map]
      exact hte d
  · apply ι₀.injective
    rw [actVia_apply, Wr.prodAct_mul]
    funext d
    apply Subtype.ext
    rw [Wr.prodAct_apply]
    change (y₁ d).1.map (u d).toEmbedding = (ι₀ ω₂' d).1
    by_cases hd : d = c'
    · subst hd
      simp only [u, Function.update_self]
      exact hpair.2
    · simp only [u, Function.update_of_ne hd]
      rw [← hagree d hd, ← hrest' d hd, ← smul_finset_eq_map]
      exact hte d

end GaloisGroups

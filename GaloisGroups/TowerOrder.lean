import GaloisGroups.LemmaU
import GaloisGroups.MultiQuadratic

/-!
# The relation module of a level over `W_r` (Theorem 6.2 (a))

Let a group `G` act on a field `K` by ring automorphisms and on the leaves `Fin r → ZMod 2`, let
`δ : (Fin r → ZMod 2) → K` be equivariant with nonzero values, and let `s x ∈ E` be square roots of
the `δ x` in an extension `E` of `K`. In the paper, `K = L_{r-1}`, `G = Gal(L_{r-1}/ℚ)`, the leaves
are the embeddings of `K_{r-1}`, and `δ x` are the conjugates of `δ_{r-1}`; the Lean `r` is the
paper's `r - 1`.

* `relationModule_wreathW_invariant`: if every element of `W_r` is induced by an element of `G`,
  the relation module `R` of `δ` (`relationModule`, from `MultiQuadratic.lean`) is
  `W_r`-invariant.
* `relationModule_eq_Vspan_finrank`: under the same hypothesis, if `R ≠ 0`, then `R = V_j` with
  `j = dim R ≥ 1` (Lemma U), and `[K(s x : x) : K] = 2 ^ (2 ^ r - j)` (`finrank_adjoin_range`).
-/

namespace GaloisGroups

open IntermediateField Module

variable {r : ℕ}

/-- If every element of `W_r` is induced by an element of `G`, the relation module of an
equivariant family `δ` is `W_r`-invariant. -/
theorem relationModule_wreathW_invariant {K : Type*} [Field K] {G : Type*} [Group G]
    [MulSemiringAction G K] [MulAction G (Fin r → ZMod 2)]
    (δ : (Fin r → ZMod 2) → K) (hδ : ∀ x, δ x ≠ 0)
    (hequiv : ∀ (g : G) x, g • δ x = δ (g • x))
    (hW : ∀ w ∈ wreathW r, ∃ g : G, ∀ x, g • x = w x) :
    ∀ w ∈ wreathW r, ∀ f ∈ relationModule δ hδ, (fun x => f (w x)) ∈ relationModule δ hδ := by
  intro w hw f hf
  obtain ⟨g, hg⟩ := hW w⁻¹ ((wreathW r).inv_mem hw)
  have h : permAct g f = fun x => f (w x) := by
    funext x
    simp only [permAct]
    congr 1
    rw [inv_smul_eq_iff, hg]
    exact Equiv.Perm.eq_inv_iff_eq.mpr rfl
  rw [← h]
  exact permAct_mem_relationModule δ hδ hequiv g hf

/-- **Theorem 6.2 (a).** If every element of `W_r` is induced by an element of `G` and the
relation module `R` of `δ` is nonzero, then `R = V_j` with `j = dim R ≥ 1`, and
`[K(s x : x) : K] = 2 ^ (2 ^ r - j)`. -/
theorem relationModule_eq_Vspan_finrank {K E : Type*} [Field K] [Field E] [Algebra K E]
    {G : Type*} [Group G] [MulSemiringAction G K] [MulAction G (Fin r → ZMod 2)]
    (δ : (Fin r → ZMod 2) → K) (s : (Fin r → ZMod 2) → E)
    (hs : ∀ x, s x ^ 2 = algebraMap K E (δ x)) (hδ : ∀ x, δ x ≠ 0) (h2 : (2 : E) ≠ 0)
    (hequiv : ∀ (g : G) x, g • δ x = δ (g • x))
    (hW : ∀ w ∈ wreathW r, ∃ g : G, ∀ x, g • x = w x)
    (hne : relationModule δ hδ ≠ ⊥) :
    1 ≤ finrank (ZMod 2) (relationModule δ hδ) ∧
      relationModule δ hδ = Vspan r (finrank (ZMod 2) (relationModule δ hδ)) ∧
      finrank K (adjoin K (Set.range s)) =
        2 ^ (2 ^ r - finrank (ZMod 2) (relationModule δ hδ)) := by
  obtain ⟨h1, hR⟩ :=
    eq_Vspan_finrank_of_ne_bot _ (relationModule_wreathW_invariant δ hδ hequiv hW) hne
  refine ⟨h1, hR, ?_⟩
  rw [finrank_adjoin_range δ s hs hδ h2, Fintype.card_fun, ZMod.card, Fintype.card_fin]

end GaloisGroups

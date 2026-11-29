import Mathlib
import GaloisGroups.E2E.Cameron.Branch
import GaloisGroups.JohnsonOrbital

/-!
# Lemma 3.1 (a) for `pull G`

If `G ≤ Aut Γ` is primitive on the roots, the subgroup `pull G` of `S_m ≀ S_r` acts transitively on
the coordinates (`topTransitive_pull`). The proof transports `G` along `ι` to a primitive group of
permutations of `Δ_{m,k}^r` in product form (`IsPreprimitive.of_surjective`), applies the repository's
`top_transitive_of_isPreprimitive`, and uses that the coordinate permutation of an element in product
form is unique (`productForm_unique`).
-/

namespace GaloisGroups

open Equiv

/-- The coordinate permutation of an element in product form is unique when `|Δ| ≥ 2`. -/
theorem productForm_unique {Δ : Type*} [Nontrivial Δ] {k : ℕ} {g : Perm (Fin k → Δ)}
    {τ τ' : Perm (Fin k)} {σ σ' : Fin k → Perm Δ} (h : ∀ z l, g z (τ l) = σ l (z l))
    (h' : ∀ z l, g z (τ' l) = σ' l (z l)) : τ = τ' := by
  classical
  refine Equiv.ext fun l => ?_
  by_contra hne
  obtain ⟨z₀⟩ : Nonempty (Fin k → Δ) := ⟨fun _ => Classical.arbitrary Δ⟩
  obtain ⟨b, hb⟩ := exists_ne (z₀ l)
  set z₁ := Function.update z₀ l b
  set l'' := τ⁻¹ (τ' l)
  have hl'' : l'' ≠ l := by
    intro e
    apply hne
    have h2 := congrArg τ e
    simp [l''] at h2
    exact h2.symm
  have h1 : g z₀ (τ' l) ≠ g z₁ (τ' l) := by
    rw [h' z₀ l, h' z₁ l]
    intro e
    have := (σ' l).injective e
    simp [z₁] at this
    exact hb this.symm
  apply h1
  have e1 : τ' l = τ l'' := by simp [l'']
  rw [e1, h z₀ l'', h z₁ l'']
  simp [z₁, Function.update_of_ne hl'']

namespace ProductStructure

variable {Ω : Type} {Γ : SimpleGraph Ω} (S : ProductStructure Γ)

/-- **Lemma 3.1 (a) for `pull G`.** If `G ≤ Aut Γ` is primitive on the roots (and `1 ≤ k`, `2k < m`),
then `pull G` acts transitively on the coordinates (under Imrich–Miller). -/
theorem topTransitive_pull (hIM : ImrichMillerPower) (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m)
    (G : Subgroup (Perm Ω)) (hG : ∀ g ∈ G, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω')
    [hprim : MulAction.IsPreprimitive G Ω] : TopTransitive (S.pull G) := by
  set e : Ω ≃ (Fin S.r → {T : Finset (Fin S.m) // T.card = S.k}) := S.ι.toEquiv
  let G' : Subgroup (Perm (Fin S.r → {T : Finset (Fin S.m) // T.card = S.k})) :=
    G.map (Equiv.permCongrHom e).toMonoidHom
  let φ : G → G' := fun g => ⟨Equiv.permCongrHom e g, Subgroup.mem_map_of_mem _ g.2⟩
  let f : Ω →ₑ[φ] (Fin S.r → {T : Finset (Fin S.m) // T.card = S.k}) :=
    { toFun := e
      map_smul' := fun g ω => by
        change e ((g : Perm Ω) ω) = (Equiv.permCongrHom e (g : Perm Ω)) (e ω)
        simp [Equiv.permCongrHom, Equiv.permCongr_apply] }
  have hprim' : MulAction.IsPreprimitive G' (Fin S.r → {T : Finset (Fin S.m) // T.card = S.k}) :=
    MulAction.IsPreprimitive.of_surjective (f := f) e.surjective
  have hΔ := johnson_nontrivial (α := Fin S.m) (k := S.k) hk (by rw [Fintype.card_fin]; omega)
  -- every element of `G'` is `prodAct w` for some `w ∈ pull G`
  have hrep : ∀ g' ∈ G', ∃ w ∈ S.pull G, ∀ z, g' z = Wr.prodAct S.k w z := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨w, hw⟩ := S.aut_mem_range_toPerm hIM hk hm ⟨g, fun {a b} => hG g hg a b⟩
    refine ⟨w, show S.toPerm w ∈ G by rw [hw]; exact hg, fun z => ?_⟩
    have := S.iota_toPerm w (S.ι.symm z)
    rw [hw] at this
    simp only [RelIso.apply_symm_apply] at this
    change S.ι (g (S.ι.symm z)) = _
    exact this
  have hform : ∀ w : Wr S.m S.r, ∀ z l, Wr.prodAct S.k w z (w.right l) =
      (johnsonRelabel (w.left (w.right l)) S.k).toEquiv (z l) := by
    intro w z l
    apply Subtype.ext
    rw [Wr.prodAct_apply]
    simp [johnsonRelabel]
  have hprod : ∀ g' ∈ G', ∃ τ : Perm (Fin S.r),
      ∃ σ : Fin S.r → Perm {T : Finset (Fin S.m) // T.card = S.k}, ∀ z l, g' z (τ l) = σ l (z l) := by
    intro g' hg'
    obtain ⟨w, -, hw⟩ := hrep g' hg'
    exact ⟨w.right, fun l => (johnsonRelabel (w.left (w.right l)) S.k).toEquiv,
      fun z l => by rw [hw]; exact hform w z l⟩
  intro i j
  obtain ⟨g', hg', τ, σ, hτσ, hτ⟩ := top_transitive_of_isPreprimitive (G := G') hprod i j
  obtain ⟨w, hw, hwz⟩ := hrep g' hg'
  refine ⟨w, hw, ?_⟩
  have huniq := productForm_unique (g := g') (τ := w.right) (τ' := τ)
    (σ := fun l => (johnsonRelabel (w.left (w.right l)) S.k).toEquiv) (σ' := σ)
    (fun z l => by rw [hwz]; exact hform w z l) hτσ
  rw [huniq, hτ]

/-- **Lemma 3.5 for a primitive `G ≤ Aut Γ`**, read through the structure `S`: `A_m^r ≤ pull G` iff
conditions (a), (b), (c) hold (under Imrich–Miller and `AutAlternating`). -/
theorem certify_iff_of_primitive (hIM : ImrichMillerPower) (hAut : AutAlternating) (hk : 1 ≤ S.k)
    (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r) (G : Subgroup (Perm Ω))
    (hG : ∀ g ∈ G, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω') [MulAction.IsPreprimitive G Ω] :
    Wr.altBase S.m S.r ≤ S.pull G ↔ CondA (S.pull G) ∧ CondB (S.pull G) ∧ CondC (S.pull G) :=
  certify_iff hAut h5 hr (S.topTransitive_pull hIM hk hm G hG)

/-- **Theorem 3.8, correctness of an output, for primitive `G`.** If `G ≤ Aut Γ` is primitive and the
conditions of Lemma 3.5 hold for `pull G`, then `G = toPerm(π⁻¹(Ḡ))` with `Ḡ = π(pull G)`. -/
theorem cameronBranch_correct_of_primitive (hIM : ImrichMillerPower) (hAut : AutAlternating)
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r) (G : Subgroup (Perm Ω))
    (hG : ∀ g ∈ G, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω') [MulAction.IsPreprimitive G Ω]
    (hconds : CondA (S.pull G) ∧ CondB (S.pull G) ∧ CondC (S.pull G)) :
    G = ((((S.pull G).map (Wr.signHom S.m S.r)).comap (Wr.signHom S.m S.r))).map S.toPerm :=
  S.cameronBranch_correct hIM hAut hk hm h5 hr G hG (S.topTransitive_pull hIM hk hm G hG) hconds

end ProductStructure

end GaloisGroups
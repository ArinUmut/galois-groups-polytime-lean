import GaloisGroups.ProductPrimitive
import GaloisGroups.CertifySocle

/-!
# Proposition 1.2: the group-theoretic step (E.9)

Paper reference: Proposition 1.2, proof, last paragraph of "Its Galois group": "Normality of
`π_1(N)` in `π_1(G_1) = S_5` gives `π_1(N) ⊇ A_5`; the `A_5`-normal closure of a `5`-cycle placed in
coordinate `1` is `A_5`, so `N ⊇ A_5 × 1 × ⋯ × 1`, and by transitivity on the coordinates
`N ⊇ A_5^k`. By Lemma 5.1, `G` is primitive."

Groups act on `Fin k → Δ` in product form (`g z (τ l) = σ l (z l)`), as in the repository's
`ProductPrimitive`.

* `conj_baseElt_update`: conjugating an element supported on coordinate `i` by a product-form `g`
  gives an element supported on coordinate `τ i`.
* `alternating_base_le`: if the projection of the stabilizer of coordinate `i₀` contains `A_Δ`,
  `G` is transitive on the coordinates, and `G` contains a nontrivial element supported on
  coordinate `i₀` (the inertia element of E.8), then `A_Δ^k ≤ G` (`|Δ| ≥ 5`).
* `prop12_primitive`: for `Δ = Fin 5`, `G` is primitive (with the repository's `lemma51`).
-/

open Equiv

namespace GaloisGroups.E2E.NumberTheory

open GaloisGroups

variable {k : ℕ} {Δ : Type*} [DecidableEq Δ]

/-- Conjugation of an element supported on one coordinate. -/
theorem conj_baseElt_update {g : Perm (Fin k → Δ)} {τ : Perm (Fin k)} {σ : Fin k → Perm Δ}
    (hform : ∀ z l, g z (τ l) = σ l (z l)) (i : Fin k) (x : Perm Δ) :
    g * baseElt (Function.update 1 i x) * g⁻¹ =
      baseElt (Function.update 1 (τ i) (σ i * x * (σ i)⁻¹)) := by
  ext w m
  obtain ⟨l, rfl⟩ := τ.surjective m
  set z := g⁻¹ w with hz
  have hw : w = g z := by simp [hz]
  have hgz : g⁻¹ (g z) = z := by simp
  simp only [Perm.mul_apply]
  rw [hw, hgz, hform, baseElt_apply, baseElt_apply, hform]
  by_cases hl : l = i
  · subst hl
    simp [Perm.mul_apply]
  · rw [Function.update_of_ne hl, Function.update_of_ne (τ.injective.ne hl)]
    rfl

/-- The base group as a homomorphism from `(Perm Δ)^k`. -/
def baseHomP : (Fin k → Perm Δ) →* Perm (Fin k → Δ) where
  toFun := baseElt
  map_one' := by ext z j; rfl
  map_mul' σ σ' := by ext z j; rfl

omit [DecidableEq Δ] in
theorem baseHomP_mulSingle (i : Fin k) (h : Perm Δ) :
    baseHomP (Pi.mulSingle i h) = baseElt (Function.update 1 i h) := rfl

/-- **E.9, the base group.** -/
theorem alternating_base_le [Fintype Δ] (h5 : 5 ≤ Fintype.card Δ) {G : Subgroup (Perm (Fin k → Δ))}
    (i₀ : Fin k)
    (htop : ∀ i j : Fin k, ∃ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm Δ,
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j)
    (hcoord : ∀ h ∈ alternatingGroup Δ, ∃ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm Δ,
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i₀ = i₀ ∧ σ i₀ = h)
    (hinert : ∃ c : Perm Δ, c ≠ 1 ∧ baseElt (Function.update 1 i₀ c) ∈ G) :
    ∀ σ : Fin k → Perm Δ, (∀ j, σ j ∈ alternatingGroup Δ) → baseElt σ ∈ G := by
  -- the elements supported on coordinate `i`
  let Kc : Fin k → Subgroup (Perm Δ) := fun i =>
    (G.comap (baseHomP (Δ := Δ))).comap (MonoidHom.mulSingle (fun _ : Fin k => Perm Δ) i)
  have hKc : ∀ i x, x ∈ Kc i ↔ baseElt (Function.update 1 i x) ∈ G := fun i x => Iff.rfl
  -- the projection of the stabilizer of `i₀`
  let H : Subgroup (Perm Δ) := alternatingGroup Δ
  have hAH : alternatingGroup Δ ≤ H := le_rfl
  have hnorm : ∀ h ∈ H, ∀ x ∈ Kc i₀, h * x * h⁻¹ ∈ Kc i₀ := by
    intro h hh x hx
    have hh' : h ∈ alternatingGroup Δ := hh
    obtain ⟨g, hg, τ, σ, hform, hτ, hσ⟩ := hcoord h hh'
    rw [hKc] at hx ⊢
    have := G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
    rwa [conj_baseElt_update hform, hτ, hσ] at this
  have hne : Kc i₀ ≠ ⊥ := by
    obtain ⟨c, hc1, hc⟩ := hinert
    intro hbot
    have : c ∈ Kc i₀ := (hKc i₀ c).2 hc
    rw [hbot, Subgroup.mem_bot] at this
    exact hc1 this
  have hA0 : alternatingGroup Δ ≤ Kc i₀ := alternating_le_of_normal h5 hAH hnorm hne
  -- every coordinate, by transitivity on the coordinates
  have hAall : ∀ j, alternatingGroup Δ ≤ Kc j := by
    intro j y hy
    obtain ⟨g, hg, τ, σ, hform, hτ⟩ := htop i₀ j
    have hx : (σ i₀)⁻¹ * y * σ i₀ ∈ Kc i₀ := by
      apply hA0
      have := (inferInstance : (alternatingGroup Δ).Normal).conj_mem y hy (σ i₀)⁻¹
      simpa using this
    rw [hKc] at hx ⊢
    have := G.mul_mem (G.mul_mem hg hx) (G.inv_mem hg)
    rw [conj_baseElt_update hform, hτ] at this
    simpa [mul_assoc] using this
  -- the whole base group
  intro σ hσ
  have hpi : Subgroup.pi Set.univ (fun _ : Fin k => alternatingGroup Δ) ≤
      G.comap (baseHomP (Δ := Δ)) := by
    rw [Subgroup.pi_le_iff]
    intro j
    rintro _ ⟨y, hy, rfl⟩
    exact hAall j hy
  exact hpi (fun j _ => hσ j)

/-- **E.9 and Lemma 5.1: `G` is primitive.** -/
theorem prop12_primitive {G : Subgroup (Perm (Fin k → Fin 5))} (i₀ : Fin k)
    (htop : ∀ i j : Fin k, ∃ g ∈ G, ∃ τ : Perm (Fin k), ∃ σ : Fin k → Perm (Fin 5),
      (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j)
    (hcoord : ∀ h ∈ alternatingGroup (Fin 5), ∃ g ∈ G, ∃ τ : Perm (Fin k),
      ∃ σ : Fin k → Perm (Fin 5), (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i₀ = i₀ ∧ σ i₀ = h)
    (hinert : ∃ c : Perm (Fin 5), c ≠ 1 ∧ baseElt (Function.update 1 i₀ c) ∈ G) :
    MulAction.IsPreprimitive G (Fin k → Fin 5) :=
  lemma51 (alternating_base_le (by simp) i₀ htop hcoord hinert) htop

end GaloisGroups.E2E.NumberTheory

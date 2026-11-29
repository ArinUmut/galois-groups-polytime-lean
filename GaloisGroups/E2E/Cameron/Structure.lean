import Mathlib
import GaloisGroups.E2E.Cameron.JohnsonGraph

/-!
# Proposition 3.3: reconstructing the product structure

Given a connected graph `Γ` on the roots and a prime factorization `P` of `Γ` (the output of the
algorithm of [FHS85], `CartFactorization`), `structureAlg P` applies Lemma 3.2 to every factor, requires
that all factors give the same `(m, k)`, and checks `m ≥ 5`, `(k, r) ≠ (1, 1)` and `r ≥ 1`. The output is
a `ProductStructure`: integers `m, k, r` and an isomorphism `ι : Γ ≃ J(m, k)^{□r}`. The sets of the
paper are `W_{c,x} = {ω : x ∈ ι(ω)_c}` (`ProductStructure.W`), so `ι(ω) = ({x : ω ∈ W_{c,x}})_c` by
definition (`ProductStructure.mem_iota_iff`); the verification that `ι` is a bijection and an
isomorphism holds by construction.

* `structureAlg_sound`: every output has `m > 2k`, `k ≥ 1`, `m ≥ 5`, `(k, r) ≠ (1, 1)`, `r ≥ 1`.
* `ProductStructure.aut_W` (under `ImrichMillerPower`): every automorphism `φ` of `Γ` permutes the sets
  `W_{c,x}`: `φ(W_{π c, y}) = W_{c, σ_c y}`.
* `ProductStructure.aut_eq_wreath` and `ProductStructure.wreath_le_aut`: `Aut Γ = S_m ≀ S_r` acting
  through `ι` (under `ImrichMillerPower`; the inclusion `⊇` needs no hypothesis).
* `structureAlg_complete` (under `SabidussiUnique`): if `Γ ≅ J(m, k)^{□r}` with `m > 2k`, `m ≥ 5`,
  `(k, r) ≠ (1, 1)`, `r ≥ 1`, the algorithm does not reject, for every prime factorization `P`, and its
  output has these parameters.

The statement of the paper lists no condition on `(k, r)` in the completeness clause; for
`(k, r) = (1, 1)` the output condition `(k, r) ≠ (1, 1)` forces rejection, so the clause is proved for
`(k, r) ≠ (1, 1)`, which is the case of Cameron groups.
-/

namespace GaloisGroups

open Finset

/-- The output of Proposition 3.3: `(m, k, r)` and an isomorphism `ι : Γ ≃ J(m, k)^{□r}`. -/
structure ProductStructure {Ω : Type} (Γ : SimpleGraph Ω) where
  m : ℕ
  k : ℕ
  r : ℕ
  ι : Γ ≃g johnsonPow (Fin m) k r

namespace ProductStructure

variable {Ω : Type} {Γ : SimpleGraph Ω} (S : ProductStructure Γ)

/-- The set `W_{c,x}` of roots whose `c`-th coordinate contains `x`. -/
def W (c : Fin S.r) (x : Fin S.m) : Set Ω := {ω | x ∈ (S.ι ω c).1}

/-- `ι(ω) = ({x : ω ∈ W_{c,x}})_c`. -/
theorem mem_iota_iff (ω : Ω) (c : Fin S.r) (x : Fin S.m) : x ∈ (S.ι ω c).1 ↔ ω ∈ S.W c x :=
  Iff.rfl

end ProductStructure

/-- The isomorphism `F ≃ J(m, k)` produced by Lemma 3.2 on a factor, with the points relabelled by
`[m]`. -/
noncomputable def factorIso {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V}
    [DecidableRel F.Adj] {k m : ℕ}
    (h : ∃ 𝒱, johnsonRecognize (fGraphOf F) = some (k, 𝒱) ∧ #𝒱 = m) : F ≃g johnsonGraph (Fin m) k :=
  (johnsonRecognize_sound' h.choose_spec.1).2.2.choose.trans
    (johnsonRelabel (finCongr h.choose_spec.2) k)

/-- The acceptance condition of the algorithm of Proposition 3.3 with parameters `(k, m)`. -/
def StructureCond {Ω : Type} {Γ : SimpleGraph Ω} (P : CartFactorization Γ) (k m : ℕ) : Prop :=
  0 < P.r ∧ 2 * k < m ∧ 5 ≤ m ∧ (k, P.r) ≠ (1, 1) ∧
    ∀ c, ∃ 𝒱, johnsonRecognize (fGraphOf (P.F c)) = some (k, 𝒱) ∧ #𝒱 = m

open Classical in
/-- **Proposition 3.3, the algorithm.** Apply Lemma 3.2 to every prime factor, require the same `(m, k)`
for all of them, `m ≥ 5` and `(k, r) ≠ (1, 1)`, and combine the isomorphisms of the factors with the
coordinates of `P`. -/
noncomputable def structureAlg {Ω : Type} {Γ : SimpleGraph Ω} (P : CartFactorization Γ) :
    Option (ProductStructure Γ) :=
  if h : ∃ k m, StructureCond P k m then
    some ⟨h.choose_spec.choose, h.choose, P.r,
      P.iso.trans (boxPiCongr fun c => factorIso (h.choose_spec.choose_spec.2.2.2.2 c))⟩
  else none

theorem structureAlg_eq_some {Ω : Type} {Γ : SimpleGraph Ω} {P : CartFactorization Γ}
    {S : ProductStructure Γ} (h : structureAlg P = some S) :
    StructureCond P S.k S.m ∧ S.r = P.r := by
  unfold structureAlg at h
  split_ifs at h with hc
  simp only [Option.some.injEq] at h
  subst h
  exact ⟨hc.choose_spec.choose_spec, rfl⟩

/-- **Proposition 3.3, soundness.** Every output satisfies `m > 2k`, `k ≥ 1`, `m ≥ 5`,
`(k, r) ≠ (1, 1)` and `r ≥ 1`; `ι` is an isomorphism `Γ ≃ J(m, k)^{□r}` by its type. -/
theorem structureAlg_sound {Ω : Type} {Γ : SimpleGraph Ω} {P : CartFactorization Γ}
    {S : ProductStructure Γ} (h : structureAlg P = some S) :
    2 * S.k < S.m ∧ 1 ≤ S.k ∧ 5 ≤ S.m ∧ (S.k, S.r) ≠ (1, 1) ∧ 0 < S.r := by
  obtain ⟨⟨hr, hkm, h5, h11, hall⟩, hSr⟩ := structureAlg_eq_some h
  obtain ⟨𝒱, h𝒱, -⟩ := hall ⟨0, hr⟩
  refine ⟨hkm, (johnsonRecognize_sound h𝒱).1, h5, hSr ▸ h11, hSr ▸ hr⟩

/-! ### The action of `Aut Γ` -/

namespace ProductStructure

variable {Ω : Type} {Γ : SimpleGraph Ω} (S : ProductStructure Γ)

/-- **Proposition 3.3, `Aut Γ ⊆ S_m ≀ S_r` through `ι`** (under Imrich–Miller): every automorphism of
`Γ` acts on the coordinates as an element of `S_m ≀ S_r` in product action. -/
theorem aut_eq_wreath (hIM : ImrichMillerPower) (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m)
    (φ : Γ ≃g Γ) : ∃ (π : Equiv.Perm (Fin S.r)) (σ : Fin S.r → Equiv.Perm (Fin S.m)),
      ∀ ω c, (S.ι (φ ω) c).1 = (S.ι ω (π c)).1.map (σ c).toEmbedding := by
  obtain ⟨π, σ, h⟩ := aut_johnsonPow hIM hk (by rw [Fintype.card_fin]; exact hm)
    (S.ι.symm.trans (φ.trans S.ι))
  refine ⟨π, σ, fun ω c => ?_⟩
  have := h (S.ι ω) c
  simpa using this

/-- **Proposition 3.3, `S_m ≀ S_r ⊆ Aut Γ` through `ι`.** -/
noncomputable def wreathAutOf (π : Equiv.Perm (Fin S.r)) (σ : Fin S.r → Equiv.Perm (Fin S.m)) :
    Γ ≃g Γ :=
  S.ι.trans ((wreathAut π σ).trans S.ι.symm)

theorem wreathAutOf_apply (π : Equiv.Perm (Fin S.r)) (σ : Fin S.r → Equiv.Perm (Fin S.m)) (ω : Ω)
    (c : Fin S.r) : (S.ι (S.wreathAutOf π σ ω) c).1 = (S.ι ω (π c)).1.map (σ c).toEmbedding := by
  simp [wreathAutOf, wreathAut_apply]

/-- **Proposition 3.3, the family `(W_{c,x})` is permuted by `Aut Γ`** (under Imrich–Miller):
`φ(W_{π c, y}) = W_{c, σ_c y}`. -/
theorem aut_W (hIM : ImrichMillerPower) (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (φ : Γ ≃g Γ) :
    ∃ (π : Equiv.Perm (Fin S.r)) (σ : Fin S.r → Equiv.Perm (Fin S.m)),
      ∀ c y, φ '' S.W (π c) y = S.W c (σ c y) := by
  obtain ⟨π, σ, h⟩ := S.aut_eq_wreath hIM hk hm φ
  refine ⟨π, σ, fun c y => ?_⟩
  ext ω
  constructor
  · rintro ⟨ω₀, hω₀, rfl⟩
    change σ c y ∈ (S.ι (φ ω₀) c).1
    rw [h ω₀ c, mem_map_equiv, Equiv.symm_apply_apply]
    exact hω₀
  · intro hω
    refine ⟨φ.symm ω, ?_, by simp⟩
    change y ∈ (S.ι (φ.symm ω) (π c)).1
    have h1 := h (φ.symm ω) c
    rw [RelIso.apply_symm_apply] at h1
    change σ c y ∈ (S.ι ω c).1 at hω
    rw [h1, mem_map_equiv, Equiv.symm_apply_apply] at hω
    exact hω

end ProductStructure

/-! ### Completeness -/

/-- The prime factorization of `J(m, k)^{□r}` into `r` copies of `J(m, k)`, transported along an
isomorphism `e : Γ ≃ J(m, k)^{□r}`. -/
def standardFactorization {Ω : Type} {Γ : SimpleGraph Ω} {m k r : ℕ} (hk : 1 ≤ k) (hm : k < m)
    (e : Γ ≃g johnsonPow (Fin m) k r) : CartFactorization Γ where
  r := r
  V _ := {S : Finset (Fin m) // S.card = k}
  F _ := johnsonGraph (Fin m) k
  prime _ := johnson_isPrimeGraph hk (by rw [Fintype.card_fin]; exact hm)
  iso := e

/-- **Proposition 3.3, completeness** (under Sabidussi's theorem). If `Γ` is connected and
`Γ ≅ J(m, k)^{□r}` with `m > 2k ≥ 2`, `m ≥ 5`, `(k, r) ≠ (1, 1)` and `r ≥ 1`, then for every prime
factorization `P` of `Γ` the algorithm outputs a structure with parameters `(m, k, r)`. -/
theorem structureAlg_complete (hSab : SabidussiUnique) {Ω : Type} [Fintype Ω] {Γ : SimpleGraph Ω}
    (hΓ : Γ.Connected) {m k r : ℕ} (e : Γ ≃g johnsonPow (Fin m) k r) (hk : 1 ≤ k)
    (hm : 2 * k < m) (h5 : 5 ≤ m) (h11 : (k, r) ≠ (1, 1)) (hr : 0 < r) (P : CartFactorization Γ) :
    ∃ S, structureAlg P = some S ∧ S.m = m ∧ S.k = k ∧ S.r = r := by
  obtain ⟨π, hπ⟩ := hSab Ω Γ hΓ P (standardFactorization hk (by omega) e)
  have hPr : P.r = r := by
    have h := Fintype.card_congr π
    simp only [Fintype.card_fin] at h
    exact h
  have hfac : ∀ c, ∃ 𝒱, johnsonRecognize (fGraphOf (P.F c)) = some (k, 𝒱) ∧ #𝒱 = m := by
    intro c
    obtain ⟨ψ⟩ := hπ c
    have hcard : 2 * k < Fintype.card (Fin m) := by rw [Fintype.card_fin]; exact hm
    refine ⟨_, johnsonRecognize_of_iso ψ hk hcard, ?_⟩
    rw [card_family_of_iso ψ hk (by omega), Fintype.card_fin]
  have hcond : StructureCond P k m := ⟨hPr ▸ hr, hm, h5, hPr ▸ h11, hfac⟩
  have hex : ∃ k m, StructureCond P k m := ⟨k, m, hcond⟩
  cases hS : structureAlg P with
  | none =>
    unfold structureAlg at hS
    rw [dite_eq_left hex] at hS
    exact absurd hS (by simp)
  | some S =>
    refine ⟨S, rfl, ?_⟩
    obtain ⟨⟨hr', -, -, -, hall⟩, hSr⟩ := structureAlg_eq_some hS
    obtain ⟨𝒱, h𝒱, h𝒱m⟩ := hall ⟨0, hr'⟩
    obtain ⟨𝒲, h𝒲, h𝒲m⟩ := hfac ⟨0, hr'⟩
    rw [h𝒲] at h𝒱
    simp only [Option.some.injEq, Prod.mk.injEq] at h𝒱
    obtain ⟨hk', rfl⟩ := h𝒱
    exact ⟨h𝒱m.symm.trans h𝒲m, hk'.symm, hSr.trans hPr⟩

end GaloisGroups

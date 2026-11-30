import GaloisGroups.E2E.Geometry.RecognizeL2

/-!
# Proposition 4.8 for the families (P) and (L)

`recog G kP kL o F₀`: read the lines off `C_*`; if they satisfy the Veblen–Young axiom, coordinatize
projectively (`recogP`, dimension `kP + 3`), otherwise affinely (`recogL`, dimension `kL + 2`, origin
`o`), with coordinates in the reference field `F₀`.

`recog_P`, `recog_L`: in family (P) the projective branch is taken and returns
`S = ψ⁻¹ PSL_d(q) ψ ≤ G ≤ ψ⁻¹ PΓL_d(q) ψ = A`; in family (L) the affine branch is taken and returns
`S = ι⁻¹ ASL_a(q) ι ≤ G ≤ ι⁻¹ AΓL_a(q) ι = A`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

open Classical in
/-- **The recognition** for the families (P) and (L). -/
noncomputable def recog (G : Subgroup (Perm Ω)) (kP kL : ℕ) (o : Ω) (F₀ : Type) [Field F₀] :
    Option (Subgroup (Perm Ω) × Subgroup (Perm Ω)) :=
  if VYHolds (lineRel G) then recogP G kP F₀ else recogL G kL o F₀

/-- **Proposition 4.8, case (P).** -/
theorem recog_P (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {kP : ℕ} (ψ : Ω ≃ ℙ K (Fin (kP + 3) → K)) (hS : PSL K _ ≤ tr ψ G)
    (hA : tr ψ G ≤ PGammaL K _) (kL : ℕ) (o : Ω) {F₀ : Type} [Field F₀] (ρ₀ : K ≃+* F₀) :
    recog G kP kL o F₀ = some (tr ψ.symm (PSL K (Fin (kP + 3) → K)),
      tr ψ.symm (PGammaL K (Fin (kP + 3) → K))) := by
  have hψ := isLineIso_P hPSL (by omega) ψ hS hA
  have hvy : VYHolds (lineRel G) := (hψ.vy_iff).2 vy_proj
  unfold recog
  rw [if_pos hvy, recogP_correct hPSL ψ hS hA ρ₀]

/-- **Proposition 4.8, case (L).** -/
theorem recog_L (hSL : SLTransIndepPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {kL : ℕ} (hk : 1 ≤ kL) (hK : 3 ≤ Nat.card K) (ι : Ω ≃ (Fin (kL + 2) → K))
    (hS : ASL K _ ≤ tr ι G) (hA : tr ι G ≤ AGammaL K _) (kP : ℕ) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    recog G kP kL o F₀ = some (tr ι.symm (ASL K (Fin (kL + 2) → K)),
      tr ι.symm (AGammaL K (Fin (kL + 2) → K))) := by
  have hι : IsLineIso (lineRel G) (AffOnLine (K := K)) ι :=
    isLineIso_aff ι fun x y z hxy hxz hyz => cstar_iff_L hSL (by omega) ι hS hA hxy hxz hyz
  have hvy : ¬ VYHolds (lineRel G) := fun h =>
    not_vy_aff (exists_three_of_card hK) (by omega) ((hι.vy_iff).1 h)
  unfold recog
  rw [if_neg hvy, recogL_correct hSL hk hK ι hS hA o ρ₀]

/-- In both cases the recognized groups satisfy `S ≤ G ≤ A`. -/
theorem recog_le_P (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {kP : ℕ} (ψ : Ω ≃ ℙ K (Fin (kP + 3) → K)) (hS : PSL K _ ≤ tr ψ G)
    (hA : tr ψ G ≤ PGammaL K _) (kL : ℕ) (o : Ω) {F₀ : Type} [Field F₀] (ρ₀ : K ≃+* F₀) :
    ∃ S A, recog G kP kL o F₀ = some (S, A) ∧ S ≤ G ∧ G ≤ A :=
  ⟨_, _, recog_P hPSL ψ hS hA kL o ρ₀, by rw [tr_le_iff, Equiv.symm_symm]; exact hS,
    by rw [le_tr_iff, Equiv.symm_symm]; exact hA⟩

theorem recog_le_L (hSL : SLTransIndepPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {kL : ℕ} (hk : 1 ≤ kL) (hK : 3 ≤ Nat.card K) (ι : Ω ≃ (Fin (kL + 2) → K))
    (hS : ASL K _ ≤ tr ι G) (hA : tr ι G ≤ AGammaL K _) (kP : ℕ) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    ∃ S A, recog G kP kL o F₀ = some (S, A) ∧ S ≤ G ∧ G ≤ A :=
  ⟨_, _, recog_L hSL hk hK ι hS hA kP o ρ₀, by rw [tr_le_iff, Equiv.symm_symm]; exact hS,
    by rw [le_tr_iff, Equiv.symm_symm]; exact hA⟩

end GaloisGroups.E2E.Geometry

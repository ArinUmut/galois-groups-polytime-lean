import GaloisGroups.E2E.Geometry.RecognizeY
import GaloisGroups.E2E.Geometry.Recognize

/-!
# Proposition 4.8 for the families (P), (L), (Y) with `q ≥ 3`

`recogPLY G kP kL o F₀`: if the lines read off `C_*` satisfy the Veblen–Young axiom, the projective
recognition `recogP`; otherwise the affine recognition `recogAff`, which returns `V ⋊ Sp(B') ≤ V ⋊ ΓSp(B')`
when a nondegenerate alternating form with `G`-invariant zero set exists and `ASL ≤ AΓL` otherwise.

`recogPLY_P`, `recogPLY_L`, `recogPLY_Y`: the output in each family, with `S ≤ G ≤ A`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

open Classical in
/-- **The recognition** for the families (P), (L), (Y) with `q ≥ 3`. -/
noncomputable def recogPLY (G : Subgroup (Perm Ω)) (kP kL : ℕ) (o : Ω) (F₀ : Type) [Field F₀] :
    Option (Subgroup (Perm Ω) × Subgroup (Perm Ω)) :=
  if VYHolds (lineRel G) then recogP G kP F₀ else recogAff G kL o F₀

theorem recogPLY_P (hPSL : PSLTransNoncollinear) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {kP : ℕ} (ψ : Ω ≃ ℙ K (Fin (kP + 3) → K)) (hS : PSL K _ ≤ tr ψ G)
    (hA : tr ψ G ≤ PGammaL K _) (kL : ℕ) (o : Ω) {F₀ : Type} [Field F₀] (ρ₀ : K ≃+* F₀) :
    recogPLY G kP kL o F₀ = some (tr ψ.symm (PSL K (Fin (kP + 3) → K)),
      tr ψ.symm (PGammaL K (Fin (kP + 3) → K))) := by
  have hψ := isLineIso_P hPSL (by omega) ψ hS hA
  unfold recogPLY
  rw [if_pos ((hψ.vy_iff).2 vy_proj), recogP_correct hPSL ψ hS hA ρ₀]

theorem recogPLY_L (hSL : SLTransIndepPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K]
    [Finite K] {kL : ℕ} (hk : 1 ≤ kL) (hK : 3 ≤ Nat.card K) (ι : Ω ≃ (Fin (kL + 2) → K))
    (hS : ASL K _ ≤ tr ι G) (hA : tr ι G ≤ AGammaL K _) (kP : ℕ) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    recogPLY G kP kL o F₀ = some (tr ι.symm (ASL K (Fin (kL + 2) → K)),
      tr ι.symm (AGammaL K (Fin (kL + 2) → K))) := by
  have hι : IsLineIso (lineRel G) (AffOnLine (K := K)) ι :=
    isLineIso_aff ι fun x y z hxy hxz hyz => cstar_iff_L hSL (by omega) ι hS hA hxy hxz hyz
  have hvy : ¬ VYHolds (lineRel G) := fun h =>
    not_vy_aff (exists_three_of_card hK) (by omega) ((hι.vy_iff).1 h)
  unfold recogPLY
  rw [if_neg hvy, recogAff_L hSL hk hK ι hS hA o ρ₀]

theorem recogPLY_Y (hSp : SpTransPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K] [Finite K]
    {kL : ℕ} (hk : 2 ≤ kL) (hK : 3 ≤ Nat.card K) {B : LinearMap.BilinForm K (Fin (kL + 2) → K)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (ι : Ω ≃ (Fin (kL + 2) → K))
    (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B) (kP : ℕ) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    recogPLY G kP kL o F₀ = some (tr ι.symm (ASp K B), tr ι.symm (AGammaSp K B)) := by
  have hι : IsLineIso (lineRel G) (AffOnLine (K := K)) ι :=
    isLineIso_aff ι fun x y z hxy hxz hyz => cstar_iff_Y hSp (by omega) hBa hBn ι hS hA hxy hxz hyz
  have hvy : ¬ VYHolds (lineRel G) := fun h =>
    not_vy_aff (exists_three_of_card hK) (by omega) ((hι.vy_iff).1 h)
  unfold recogPLY
  rw [if_neg hvy, recogAff_Y hSp hk hK hBa hBn ι hS hA o ρ₀]

/-- In family (Y) the recognized groups satisfy `S ≤ G ≤ A`. -/
theorem recogPLY_le_Y (hSp : SpTransPairs) {G : Subgroup (Perm Ω)} {K : Type} [Field K] [Finite K]
    {kL : ℕ} (hk : 2 ≤ kL) (hK : 3 ≤ Nat.card K) {B : LinearMap.BilinForm K (Fin (kL + 2) → K)}
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (ι : Ω ≃ (Fin (kL + 2) → K))
    (hS : ASp K B ≤ tr ι G) (hA : tr ι G ≤ AGammaSp K B) (kP : ℕ) (o : Ω) {F₀ : Type} [Field F₀]
    (ρ₀ : K ≃+* F₀) :
    ∃ S A, recogPLY G kP kL o F₀ = some (S, A) ∧ S ≤ G ∧ G ≤ A :=
  ⟨_, _, recogPLY_Y hSp hk hK hBa hBn ι hS hA kP o ρ₀,
    by rw [tr_le_iff, Equiv.symm_symm]; exact hS, by rw [le_tr_iff, Equiv.symm_symm]; exact hA⟩

end GaloisGroups.E2E.Geometry

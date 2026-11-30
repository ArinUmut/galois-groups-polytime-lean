import GaloisGroups.E2E.Geometry.DispatchLine

/-!
# The dispatcher is correct on families (L) and (P) (step 2)

`GoodOut G r`: `r = some (gS, gA)` with `S = ⟨gS⟩ ≤ G`, `S ⊴ G`, `G ≤ A = ⟨gA⟩` and `GoodPair S A n`.
`recogLocal_L`, `recogLocal_P`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

/-- The properties of a correct output. -/
def GoodOut {n : ℕ} (G : Subgroup (Perm (Fin n)))
    (r : Option (List (Perm (Fin n)) × List (Perm (Fin n)))) : Prop :=
  ∃ gS gA, r = some (gS, gA) ∧ genGroup gS ≤ G ∧ ((genGroup gS).subgroupOf G).Normal ∧
    G ≤ genGroup gA ∧ GoodPair (genGroup gS) (genGroup gA) n

variable {n : ℕ} [NeZero n] {G : Subgroup (Perm (Fin n))}
  {out3 : List (List (Finset (Fin n)))} {outT3 : List (List (Fin 3 ↪ Fin n))}
  {outT4 : List (List (Fin 4 ↪ Fin n))}

theorem card_fin_arrow (K : Type) [Field K] [Finite K] (a : ℕ) (ι : Fin n ≃ (Fin a → K)) :
    n = Nat.card K ^ a := by
  have := Nat.card_congr ι
  simpa [Nat.card_fun] using this

theorem recogLocal_L (hSL : SLTransIndepPairs) (hOQ : OuterQuotientSpec) (hout : OrbitOK G out3)
    (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) {a : ℕ} (ha : 3 ≤ a)
    (hK : 3 ≤ Nat.card (GaloisField p e)) (ι : Fin n ≃ (Fin a → GaloisField p e))
    (hS : ASL (GaloisField p e) (Fin a → GaloisField p e) ≤ tr ι G)
    (hA : tr ι G ≤ AGammaL (GaloisField p e) (Fin a → GaloisField p e)) :
    GoodOut G (recogLocal n out3 outT3 outT4) := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 2 := ⟨a - 2, by omega⟩
  have : Finite (GaloisField p e) := inferInstance
  have hn := card_fin_arrow (GaloisField p e) (k + 2) ι
  have h2n : 2 ≤ n := by
    rw [hn]
    calc 2 ≤ 3 := by norm_num
      _ ≤ Nat.card (GaloisField p e) := hK
      _ = Nat.card (GaloisField p e) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have hι : IsLineIso (LR (lineB out3)) (AffOnLine (K := GaloisField p e)) ι := by
    rw [LR_lineB hout]
    exact isLineIso_aff ι fun x y z hxy hxz hyz =>
      cstar_iff_L hSL (by omega) ι hS hA hxy hxz hyz
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hline : Nat.card {c : Fin (k + 2) → GaloisField p e //
      AffOnLine (K := GaloisField p e) (ι ⟨0, by omega⟩) (ι ⟨1, by omega⟩) c} = Nat.card (GaloisField p e) :=
    card_affLine (ι.injective.ne h01)
  have hNE : cstarNEB out3 = true := three_le_of_collinear h2n ι hι (by rw [hline]; exact hK)
  have hvy : vyB (lineB out3) = false := by
    by_contra hne
    have hv := (vyB_iff _).1 (by simpa using hne)
    exact not_vy_aff (exists_three_of_card hK) (by omega) ((hι.vy_iff).1 hv)
  have hsize : lineSizeB out3 = Nat.card (GaloisField p e) := by
    rw [lineSizeB_eq h2n ι hι, hline]
  have hk : affK out3 = k := by
    unfold affK
    rw [hsize, hn, Nat.log_pow (by omega)]
    omega
  obtain ⟨S, A, h1, h2, hSG, hGA, hnorm, hgood⟩ := compAff_L hSL hOQ hout p he (k := k) (by omega)
    hK ι hS hA (dflt : Fin n)
  refine ⟨(affGens out3 k dflt).1, (affGens out3 k dflt).2, ?_, ?_, ?_, ?_, ?_⟩
  · unfold recogLocal
    rw [dif_neg (NeZero.ne n)]
    simp only [hNE, if_true, hvy, hk]
    rfl
  · rw [h1]; exact hSG
  · rw [h1]; exact hnorm
  · rw [h2]; exact hGA
  · rw [h1, h2]; exact hgood

theorem recogLocal_P (hPSL : PSLTransNoncollinear) (hOQ : OuterQuotientSpec) (hout : OrbitOK G out3)
    (p : ℕ) [Fact p.Prime] {e : ℕ} (he : 1 ≤ e) {d : ℕ} (hd : 3 ≤ d)
    (ψ : Fin n ≃ ℙ (GaloisField p e) (Fin d → GaloisField p e))
    (hS : PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ tr ψ G)
    (hA : tr ψ G ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e)) :
    GoodOut G (recogLocal n out3 outT3 outT4) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
  have : Finite (GaloisField p e) := inferInstance
  have hq2 : 2 ≤ Nat.card (GaloisField p e) := Finite.one_lt_card
  have hψ : IsLineIso (LR (lineB out3)) OnLine ψ := by
    rw [LR_lineB hout]
    exact isLineIso_P hPSL (by omega) ψ hS hA
  have hcard' := Projectivization.card' (GaloisField p e) (Fin (k + 3) → GaloisField p e)
  have hVcard : Nat.card (Fin (k + 3) → GaloisField p e) = Nat.card (GaloisField p e) ^ (k + 3) := by
    simp [Nat.card_fun]
  have hn : n = Nat.card (ℙ (GaloisField p e) (Fin (k + 3) → GaloisField p e)) := by
    rw [← Nat.card_congr ψ]; simp
  have h2n : 2 ≤ n := by
    by_contra hlt
    have hn1 : n ≤ 1 := by omega
    have hle : n * (Nat.card (GaloisField p e) - 1) ≤ 1 * (Nat.card (GaloisField p e) - 1) :=
      Nat.mul_le_mul_right _ hn1
    rw [hVcard, ← hn] at hcard'
    have hq2' : Nat.card (GaloisField p e) ^ 2 ≤ Nat.card (GaloisField p e) ^ (k + 3) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have hsq : Nat.card (GaloisField p e) ^ 2 = Nat.card (GaloisField p e) * Nat.card (GaloisField p e) := by ring
    have h5 : Nat.card (GaloisField p e) ^ (k + 3) ≤ Nat.card (GaloisField p e) := by omega
    have h6 : Nat.card (GaloisField p e) * Nat.card (GaloisField p e) ≤ Nat.card (GaloisField p e) := by
      rw [← hsq]; omega
    nlinarith [hq2]
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hline : Nat.card {c : ℙ (GaloisField p e) (Fin (k + 3) → GaloisField p e) //
      OnLine (ψ ⟨0, by omega⟩) (ψ ⟨1, by omega⟩) c} = Nat.card (GaloisField p e) + 1 :=
    card_line (ψ.injective.ne h01)
  have hNE : cstarNEB out3 = true := three_le_of_collinear h2n ψ hψ (by rw [hline]; omega)
  have hvy : vyB (lineB out3) = true :=
    (vyB_iff _).2 ((hψ.vy_iff).2 vy_proj)
  have hsize : lineSizeB out3 = Nat.card (GaloisField p e) + 1 := by
    rw [lineSizeB_eq h2n ψ hψ, hline]
  have hk : projK out3 = k := by
    unfold projK
    rw [hsize]
    have e1 : Nat.card (GaloisField p e) + 1 - 1 = Nat.card (GaloisField p e) := by omega
    have e2 : Nat.card (GaloisField p e) + 1 - 2 = Nat.card (GaloisField p e) - 1 := by omega
    rw [e1, e2]
    have e3 : n * (Nat.card (GaloisField p e) - 1) + 1 = Nat.card (GaloisField p e) ^ (k + 3) := by
      rw [hVcard, ← hn] at hcard'
      exact hcard'.symm
    rw [e3, Nat.log_pow (by omega)]
    omega
  obtain ⟨S, A, h1, h2, hSG, hGA, hnorm, hgood⟩ := compP_correct hPSL hOQ hout p he ψ hS hA
  refine ⟨transvList (lineB out3) (gFrame (lineB out3) k),
    gensA (lineB out3) (gFrame (lineB out3) k), ?_, ?_, ?_, ?_, ?_⟩
  · unfold recogLocal
    rw [dif_neg (NeZero.ne n)]
    simp only [hNE, if_true, hvy]
    rw [hk]
  · rw [h1]; exact hSG
  · rw [h1]; exact hnorm
  · rw [h2]; exact hGA
  · rw [h1, h2]; exact hgood

end GaloisGroups.E2E.Geometry

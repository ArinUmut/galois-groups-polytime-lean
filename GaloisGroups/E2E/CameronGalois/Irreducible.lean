import Mathlib
import GaloisGroups.E2E.CameronGalois.Certificate2

/-!
# Irreducibility of the resolvents in the Cameron case

The contracts `ResolventTupleOrbitsSpec` and `LandauLabSpec` take irreducible polynomials.

* `irreducible_of_transitive`: an integer polynomial `H = ∏_j (X - v_j)` (`v` injective) whose
  labelled Galois group is transitive is irreducible (through the relation `μ(X_{j₀}) = 0` for the
  minimal polynomial `μ` of a root, `mem_galPermGroup_iff_rel`).
* `pull_transitive_blocks`: if `pull G` is top-transitive and satisfies (a), it is transitive on
  `[r] × [m]` (`m ≥ 3`); then `H` is irreducible (`irreducible_H`), and `Hη` is irreducible whenever
  `pull G` is top-transitive (`irreducible_Heta`).
-/

namespace GaloisGroups

open Polynomial Equiv

/-- **An integer resolvent with transitive Galois group is irreducible.** -/
theorem irreducible_of_transitive {H : ℤ[X]} {N : ℕ} {v : Fin N → ℂ} (hv : Function.Injective v)
    (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (v j))) (hN : 0 < N)
    (htr : ∀ i j, ∃ π ∈ E2E.GalLab H (labelOfProd hv hH), π i = j) : Irreducible H := by
  set ℓH := labelOfProd hv hH
  have hdeg := natDegree_of_prod hH
  set i₀ : Fin H.natDegree := ⟨0, by omega⟩
  set α : ℂ := (ℓH i₀ : ℂ)
  have hP0 : E2E.fQ H ≠ 0 := (monic_of_prod hH).map _ |>.ne_zero
  have hαroot : aeval α (E2E.fQ H) = 0 := (mem_rootSet.1 (ℓH i₀).2).2
  have hint : IsIntegral ℚ α := (isAlgebraic_iff_isIntegral).1 ⟨_, hP0, hαroot⟩
  set μ := minpoly ℚ α
  have hroots : ∀ j, aeval (ℓH j : ℂ) μ = 0 := by
    intro j
    obtain ⟨π, hπ, hπj⟩ := htr i₀ j
    have hrel := (mem_galPermGroup_iff_rel (E2E.fQ H) ℓH π).1 hπ
    have h := hrel (Polynomial.aeval (MvPolynomial.X i₀) μ) (by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact minpoly.aeval ℚ α)
    rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, hπj] at h
    exact h
  have h1 : μ ∣ E2E.fQ H := minpoly.dvd ℚ α hαroot
  have h2 : (E2E.fQ H).map (algebraMap ℚ ℂ) ∣ μ.map (algebraMap ℚ ℂ) := by
    rw [map_fQ_of_prod hH]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C hv).set_pairwise _) fun j _ => ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map_algebraMap]
    have := hroots ((finCongr hdeg).symm j)
    rwa [labelOfProd_apply, Equiv.apply_symm_apply] at this
  have h3 : E2E.fQ H ∣ μ :=
    (map_dvd_map (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective ((monic_of_prod hH).map _)).1 h2
  have heq : E2E.fQ H = μ :=
    eq_of_monic_of_associated ((monic_of_prod hH).map _) (minpoly.monic hint)
      (associated_of_dvd_dvd h3 h1)
  have hirr : Irreducible (E2E.fQ H) := heq ▸ minpoly.irreducible hint
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic_of_prod hH).isPrimitive).2 hirr

/-- If `G ≤ S_m ≀ S_r` is top-transitive and `π_c(G_c) ⊇ A_m` (`m ≥ 3`), it is transitive on
`[r] × [m]`. -/
theorem pull_transitive_blocks {m r : ℕ} (hm : 3 ≤ m) {G : Subgroup (Wr m r)}
    (htop : TopTransitive G) (hA : CondA G) (p q : Fin r × Fin m) :
    ∃ w ∈ G, Wr.blockAct w p = q := by
  obtain ⟨w₁, hw₁, h₁⟩ := htop p.1 q.1
  set x' := (Wr.blockAct w₁ p).2
  have hAm := alternatingGroup.isPretransitive_of_three_le_card (Fin m)
    (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; exact hm)
  obtain ⟨t, ht⟩ := MulAction.exists_smul_eq (alternatingGroup (Fin m)) x' q.2
  obtain ⟨w₂, hw₂, h₂c, h₂t⟩ := hA q.1 t t.2
  refine ⟨w₂ * w₁, G.mul_mem hw₂ hw₁, ?_⟩
  rw [Wr.blockAct_mul]
  have hb : Wr.blockAct w₁ p = (q.1, x') := Prod.ext h₁ rfl
  rw [hb]
  refine Prod.ext h₂c ?_
  change w₂.left (w₂.right q.1) x' = q.2
  rw [h₂c, h₂t]
  exact ht

variable {f : ℤ[X]} (ℓ : E2E.Labelling f) {Γ : SimpleGraph (Fin f.natDegree)}
  (S : ProductStructure Γ) (hinj : Function.Injective S.toPerm)
  (hle : galPermGroup (E2E.fQ f) ℂ ℓ ≤ S.toPerm.range)
  {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (E2E.fQ f) ℂ ℓ S c₀))
  (hc₁ : Function.Injective (etaOf (E2E.fQ f) ℂ ℓ S c₀ c₁))
  {H Hη : ℤ[X]}
  (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (E2E.exprVal ℓ (thetaFun S c₀ j))))
  (hHη : Hη.map (Int.castRingHom ℂ) = ∏ c, (X - C (E2E.exprVal ℓ (etaFun S c₀ c₁ c))))

include hinj hle hc₀ hH in
/-- **`H` is irreducible** when `pull G` is top-transitive and satisfies (a). -/
theorem irreducible_H (hsep : (E2E.fQ f).Separable) (hm : 3 ≤ S.m) (hr : 0 < S.r)
    (htop : TopTransitive (S.pull (galPermGroup (E2E.fQ f) ℂ ℓ)))
    (hA : CondA (S.pull (galPermGroup (E2E.fQ f) ℂ ℓ))) : Irreducible H := by
  refine irreducible_of_transitive (thetaVal_injective ℓ S hc₀) hH (Nat.mul_pos hr (by omega))
    fun i j => ?_
  obtain ⟨w, hw, hwij⟩ := pull_transitive_blocks hm htop hA (hEnum ℓ S hH i) (hEnum ℓ S hH j)
  set π : Perm (Fin H.natDegree) :=
    (hEnum ℓ S hH).trans ((Wr.blockHom S.m S.r w).trans (hEnum ℓ S hH).symm)
  refine ⟨π, (mem_galLab_H ℓ S hinj hle hc₀ hH hsep (by omega) π).2 ⟨w, hw, fun k => ?_⟩, ?_⟩
  · simp [π, Wr.blockHom_apply]
  · simp [π, Wr.blockHom_apply, hwij]

include hinj hle in
/-- `Gal(Hη)` is `pull G` acting on the coordinates. -/
theorem mem_galLab_Heta (hsep : (E2E.fQ f).Separable) (π : Perm (Fin Hη.natDegree)) :
    π ∈ E2E.GalLab Hη (etaLab ℓ S hc₀ hc₁ hHη) ↔
      ∃ w ∈ S.pull (galPermGroup (E2E.fQ f) ℂ ℓ),
        ∀ i, w.right (finCongr (natDegree_of_prod hHη) i) = finCongr (natDegree_of_prod hHη) (π i) := by
  haveI := isGalois_splittingField (E2E.fQ f) hsep
  set D := coordSetting (E2E.fQ f) ℂ ℓ S hinj hle hc₀ hc₁
  have h := D.mem_galPermGroup_eta (E := ℂ) (E2E.fQ Hη) (map_fQ_Heta_L ℓ S hc₀ hHη)
    (finCongr (natDegree_of_prod hHη)) (etaLab ℓ S hc₀ hc₁ hHη)
    (fun i => by rw [etaLab, labelOfProd_apply, exprVal_etaFun ℓ S hc₀]; rfl) π
  rw [coordSetting_G] at h
  exact h

include hinj hle hc₀ hc₁ hHη in
/-- **`Hη` is irreducible** when `pull G` is top-transitive. -/
theorem irreducible_Heta (hsep : (E2E.fQ f).Separable) (hr : 0 < S.r)
    (htop : TopTransitive (S.pull (galPermGroup (E2E.fQ f) ℂ ℓ))) : Irreducible Hη := by
  refine irreducible_of_transitive (etaVal_injective ℓ S hc₀ hc₁) hHη hr fun i j => ?_
  set e := finCongr (natDegree_of_prod hHη)
  obtain ⟨w, hw, hwij⟩ := htop (e i) (e j)
  set π : Perm (Fin Hη.natDegree) := e.trans (w.right.trans e.symm)
  refine ⟨π, (mem_galLab_Heta ℓ S hinj hle hc₀ hc₁ hHη hsep π).2 ⟨w, hw, fun k => ?_⟩, ?_⟩
  · exact (Equiv.apply_symm_apply e _).symm
  · change e.symm (w.right (e i)) = j
    rw [hwij, Equiv.symm_apply_apply]

end GaloisGroups

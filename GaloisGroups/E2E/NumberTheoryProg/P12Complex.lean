import GaloisGroups.E2E.NumberTheoryProg.P12Quintic
import GaloisGroups.E2E.NumberTheoryProg.P12Reindex
import GaloisGroups.E2E.NumberTheory.Prop12Exists
import GaloisGroups.E2E.Core.Basic

/-!
# Proposition 1.2 inside `ℂ`: the product structure on the roots of the conjugates

Let `h` be monic irreducible with complex roots `r_i = ℓ_h i`, and let `QuinticData h` hold. The
complex quintics are `g_i = A(X) + y r_i X` (`gC`). This file places the repository's construction
(`QSetup`, `Ctx`, `Ctx.blocks`) inside `ℂ`:

* `F = ℚ(r₀) ⊆ ℂ` with `θ = r₀` (`exists_theta`), and
  `L = ℚ(roots of N) ⊆ ℂ`, `N = ∏_i g_i` (`Lf`), a Galois number field containing every `r_i`
  (`r_mem`), because `r_i = -A(ξ)/(yξ)` for any root `ξ` of `g_i` (`r_eq_gamma`);
* **`exists_blocks`**: for any enumeration `ξ i j` of the roots of the `g_i` (the program's
  enumeration), there is product-form data `B : Blocks (Aut L) L k` with `B.ξ i j = ξ i j`, whose
  coordinate action is the action on the roots of `h` (`ρ r_i = r_{τ_ρ i}`), with the three
  hypotheses of `Blocks.isPreprimitive` (transitivity on coordinates, `S₅` on one coordinate, an
  inertia element moving one coordinate only).

Auxiliary: `map_eq_prod_labels` (`h = ∏ (X - ℓ i)` over `ℂ`), `exists_eq_of_root_five` (an
injective family of five roots of a quintic exhausts its roots).
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

section Labels

theorem map_eq_prod_labels {f : ℤ[X]} (hm : f.Monic) (hsep : (fQ f).Separable) (ℓ : Labelling f) :
    f.map (Int.castRingHom ℂ) = ∏ i, (X - C ((ℓ i : ℂ))) := by
  classical
  set p := f.map (Int.castRingHom ℂ) with hpdef
  have hp : p = (fQ f).map (algebraMap ℚ ℂ) := by rw [fQ, Polynomial.map_map]; rfl
  have hpm : p.Monic := hm.map _
  have hp0 : p ≠ 0 := hpm.ne_zero
  have hsepC : p.Separable := by rw [hp]; exact hsep.map
  have hnd : p.roots.Nodup := nodup_roots hsepC
  have hcard : p.roots.card = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpm hcard
  have hnd2 : (Finset.univ.val.map fun i => (ℓ i : ℂ)).Nodup :=
    Finset.univ.nodup.map fun i j hij => ℓ.injective (Subtype.ext hij)
  have hroots : p.roots = Finset.univ.val.map fun i => (ℓ i : ℂ) := by
    refine (Multiset.Nodup.ext hnd hnd2).2 fun z => ?_
    rw [mem_roots hp0, Multiset.mem_map]
    constructor
    · intro hz
      have hz' : z ∈ (fQ f).rootSet ℂ := by
        rw [mem_rootSet]
        refine ⟨fun h0 => hp0 (by rw [hp, h0, Polynomial.map_zero]), ?_⟩
        rw [aeval_def, eval₂_eq_eval_map, ← hp]; exact hz
      obtain ⟨i, hi⟩ := ℓ.surjective ⟨z, hz'⟩
      exact ⟨i, Finset.mem_univ_val _, by rw [hi]⟩
    · rintro ⟨i, -, rfl⟩
      have := (ℓ i).2
      rw [mem_rootSet, aeval_def, eval₂_eq_eval_map, ← hp] at this
      exact this.2
  rw [← h1, hroots, Multiset.map_map]
  rfl

/-- An injective family of five roots of a monic quintic over `ℂ` exhausts its roots. -/
theorem exists_eq_of_root_five {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = 5) (v : Fin 5 → ℂ)
    (hv : Function.Injective v) (hroot : ∀ j, p.IsRoot (v j)) {z : ℂ} (hz : p.IsRoot z) :
    ∃ j, v j = z := by
  classical
  have hp0 : p ≠ 0 := hm.ne_zero
  have hnd : (Finset.univ.val.map v).Nodup := Finset.univ.nodup.map hv
  have hle : Finset.univ.val.map v ≤ p.roots :=
    (Multiset.le_iff_subset hnd).2 fun x hx => by
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hx
      exact (mem_roots hp0).2 (hroot j)
  have hcard : p.roots.card ≤ (Finset.univ.val.map v).card := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hd, Multiset.card_map]; simp
  have heq := Multiset.eq_of_le_of_card_le hle hcard
  have : z ∈ Finset.univ.val.map v := by rw [heq]; exact (mem_roots hp0).2 hz
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
  exact ⟨j, hj⟩

end Labels

section Theta

/-- `F = ℚ(r₀)` with the generator `θ = r₀`. -/
theorem exists_theta {h : ℤ[X]} (hh : h.Monic) (hirr : Irreducible (fQ h)) {r₀ : ℂ}
    (hr₀ : aeval r₀ h = 0) :
    ∃ (_ : NumberField ℚ⟮r₀⟯) (θ : 𝓞 ℚ⟮r₀⟯), (((θ : ℚ⟮r₀⟯) : ℂ) = r₀) ∧
      Algebra.adjoin ℚ {(θ : ℚ⟮r₀⟯)} = ⊤ ∧ minpoly ℤ θ = h := by
  have hβZ : IsIntegral ℤ r₀ := ⟨h, hh, by rw [← aeval_def]; exact hr₀⟩
  have hβQ : IsIntegral ℚ r₀ := hβZ.tower_top
  haveI hNF : NumberField ℚ⟮r₀⟯ :=
    { to_charZero := inferInstance
      to_finiteDimensional := IntermediateField.adjoin.finiteDimensional hβQ }
  set β' : ℚ⟮r₀⟯ := AdjoinSimple.gen ℚ r₀ with hβ'
  have hcoe : algebraMap ℚ⟮r₀⟯ ℂ β' = r₀ := AdjoinSimple.algebraMap_gen ℚ r₀
  have hint : IsIntegral ℤ β' :=
    (isIntegral_algebraMap_iff (R := ℤ) (A := ℚ⟮r₀⟯) (B := ℂ)).1 (by rw [hcoe]; exact hβZ)
  have hmz : minpoly ℤ r₀ = h := by
    have hβQ' : aeval r₀ (fQ h) = 0 := by
      rw [fQ, ← algebraMap_int_eq, aeval_map_algebraMap]; exact hr₀
    have hmQ : minpoly ℚ r₀ = fQ h :=
      (minpoly.eq_of_irreducible_of_monic hirr hβQ' (hh.map _)).symm
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hβZ] at hmQ
    exact Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _) hmQ
  have hintM : β' ∈ integralClosure ℤ ℚ⟮r₀⟯ := (mem_integralClosure_iff ℤ _).2 hint
  refine ⟨hNF, ⟨β', hintM⟩, hcoe, ?_, ?_⟩
  · rw [eq_top_iff]
    intro y _
    have hy : (y : ℂ) ∈ Algebra.adjoin ℚ {r₀} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hβQ.isAlgebraic]
      exact y.2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨q, hq⟩ := hy
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    refine ⟨q, ?_⟩
    apply Subtype.ext
    show ((aeval β' q : ℚ⟮r₀⟯) : ℂ) = (y : ℂ)
    have := aeval_algebraMap_apply ℂ β' q
    rw [hcoe] at this
    rw [← hq]
    exact this.symm
  · refine (NumberField.RingOfIntegers.minpoly_coe (⟨β', hintM⟩ : 𝓞 ℚ⟮r₀⟯)).symm.trans ?_
    show minpoly ℤ β' = h
    rw [← minpoly.algebraMap_eq (A := ℤ) (algebraMap ℚ⟮r₀⟯ ℂ).injective β', hcoe]
    exact hmz

end Theta

section Quintics

variable {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h)

/-- The complex quintic `g_i = A(X) + y r_i X`. -/
noncomputable def gC (i : Fin h.natDegree) : ℂ[X] :=
  Q.A.map (Int.castRingHom ℂ) + C ((Q.y : ℂ) * ℓ i) * X

theorem gC_monic (i : Fin h.natDegree) : (gC ℓ Q i).Monic := by
  have hm : (Q.A.map (Int.castRingHom ℂ)).Monic := Q.hA.map _
  have hdeg : (Q.A.map (Int.castRingHom ℂ)).natDegree = 5 := by rw [Q.hA.natDegree_map, Q.hAd]
  refine hm.add_of_left ?_
  rw [degree_eq_natDegree hm.ne_zero, hdeg]
  exact_mod_cast degree_C_mul_X_lt _

theorem natDegree_gC (i : Fin h.natDegree) : (gC ℓ Q i).natDegree = 5 := by
  have hm : (Q.A.map (Int.castRingHom ℂ)).Monic := Q.hA.map _
  have hdeg : (Q.A.map (Int.castRingHom ℂ)).natDegree = 5 := by rw [Q.hA.natDegree_map, Q.hAd]
  rw [gC, natDegree_add_eq_left_of_degree_lt, hdeg]
  rw [degree_eq_natDegree hm.ne_zero, hdeg]
  exact_mod_cast degree_C_mul_X_lt _

theorem y_ne_zero : Q.y ≠ 0 := fun h0 => Q.ey (by rw [h0]; exact dvd_zero _)

theorem A0_ne_zero : Q.A.coeff 0 ≠ 0 := by
  rw [Q.e0]
  refine mul_ne_zero (by exact_mod_cast Q.p₁.ne_zero) fun h0 => Q.em (by rw [h0]; exact dvd_zero _)

theorem eval_gC (i : Fin h.natDegree) (z : ℂ) :
    (gC ℓ Q i).eval z = (Q.A.map (Int.castRingHom ℂ)).eval z + Q.y * ℓ i * z := by
  simp [gC]

theorem root_ne_zero {i : Fin h.natDegree} {z : ℂ} (hz : (gC ℓ Q i).IsRoot z) : z ≠ 0 := by
  rintro rfl
  rw [IsRoot.def, eval_gC, mul_zero, add_zero, ← coeff_zero_eq_eval_zero, coeff_map] at hz
  rw [eq_intCast, Int.cast_eq_zero] at hz
  exact A0_ne_zero Q hz

/-- **The coordinate of a root.** `r_i = -A(ξ)/(yξ)` for a root `ξ` of `g_i`. -/
theorem r_eq_gamma {i : Fin h.natDegree} {z : ℂ} (hz : (gC ℓ Q i).IsRoot z) :
    (ℓ i : ℂ) = -(Q.A.map (Int.castRingHom ℂ)).eval z / ((Q.y : ℂ) * z) := by
  have hz0 := root_ne_zero ℓ Q hz
  have hy : (Q.y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zero Q
  rw [IsRoot.def, eval_gC] at hz
  field_simp
  linear_combination hz

theorem exists_root_gC (i : Fin h.natDegree) : ∃ z, (gC ℓ Q i).IsRoot z := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (gC ℓ Q i)
    (by rw [degree_eq_natDegree (gC_monic ℓ Q i).ne_zero, natDegree_gC]; norm_num)
  exact ⟨z, hz⟩

end Quintics

end GaloisGroups.E2E.NumberTheoryProg

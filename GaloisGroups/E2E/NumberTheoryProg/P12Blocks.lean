import GaloisGroups.E2E.NumberTheoryProg.P12Complex

/-!
# Proposition 1.2 inside `ℂ`: the field `L` and the product structure

* `Lf N = ℚ(roots of N) ⊆ ℂ`, a Galois number field (`numberField_Lf`, `isGalois_Lf`).
* `root_mem_L`, `r_mem_L`: the roots of every `g_i` and every root `r_i` of `h` lie in `L`
  (when `N = ∏ g_i`).
* `conjPoly_map_val`: the conjugate `g^σ` maps to `g_i` in `ℂ[X]` when `σ(θ) = r_i`.
* **`exists_blocks`**: product-form data on the program's enumeration `ξ i j` with the coordinate
  action equal to the action on the roots of `h` and the three hypotheses of
  `Blocks.isPreprimitive`.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

/-- `L = ℚ(roots of N) ⊆ ℂ`. -/
noncomputable abbrev Lf (N : ℤ[X]) : IntermediateField ℚ ℂ := Core.rootField (fQ N) ℂ

instance numberField_Lf (N : ℤ[X]) : NumberField (Lf N) :=
  { to_charZero := inferInstance
    to_finiteDimensional := IntermediateField.finiteDimensional_adjoin fun x hx =>
      (isAlgebraic_of_mem_rootSet hx).isIntegral }

instance isGalois_Lf (N : ℤ[X]) : IsGalois ℚ (Lf N) := by
  haveI : Algebra.IsAlgebraic ℚ (Lf N) := Algebra.IsAlgebraic.of_finite ℚ _
  exact ⟨⟩

theorem mem_L_of_eval {N : ℤ[X]} (hN0 : N.map (Int.castRingHom ℂ) ≠ 0) {z : ℂ}
    (hz : (N.map (Int.castRingHom ℂ)).eval z = 0) : z ∈ Lf N := by
  apply Core.mem_rootField
  have hp : N.map (Int.castRingHom ℂ) = (fQ N).map (algebraMap ℚ ℂ) := by
    rw [fQ, Polynomial.map_map]; rfl
  rw [mem_rootSet]
  refine ⟨fun h0 => hN0 (by rw [hp, h0, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_eq_eval_map, ← hp]; exact hz

theorem eval_int_mem {K : IntermediateField ℚ ℂ} {z : ℂ} (hz : z ∈ K) (p : ℤ[X]) :
    (p.map (Int.castRingHom ℂ)).eval z ∈ K := by
  have h1 : (p.map (Int.castRingHom ℂ)).eval z = aeval z (fQ p) := by
    rw [aeval_def, eval₂_eq_eval_map, fQ, Polynomial.map_map]; rfl
  rw [h1]
  have hle : Algebra.adjoin ℚ {z} ≤ K.toSubalgebra :=
    Algebra.adjoin_le (Set.singleton_subset_iff.2 hz)
  exact hle (Polynomial.aeval_mem_adjoin_singleton ℚ z)

section Roots

variable {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h) {N : ℤ[X]}
  (hN : N.map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i)
include hN

theorem N_ne_zero : N.map (Int.castRingHom ℂ) ≠ 0 := by
  rw [hN]; exact (monic_prod_of_monic _ _ fun i _ => gC_monic ℓ Q i).ne_zero

theorem root_mem_L {i : Fin h.natDegree} {z : ℂ} (hz : (gC ℓ Q i).IsRoot z) : z ∈ Lf N := by
  refine mem_L_of_eval (N_ne_zero ℓ Q hN) ?_
  rw [hN, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hz

theorem r_mem_L (i : Fin h.natDegree) : (ℓ i : ℂ) ∈ Lf N := by
  obtain ⟨z, hz⟩ := exists_root_gC ℓ Q i
  have hzL := root_mem_L ℓ Q hN hz
  rw [r_eq_gamma ℓ Q hz]
  exact (Lf N).div_mem ((Lf N).neg_mem (eval_int_mem hzL Q.A))
    ((Lf N).mul_mem (intCast_mem (Lf N) Q.y) hzL)

end Roots

section Conj

variable {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h) {F : Type} [Field F] [NumberField F]
  {L : IntermediateField ℚ ℂ} [NumberField L] [IsGalois ℚ L]

theorem conjPoly_map_val (θ : 𝓞 F) (σ : F →ₐ[ℚ] L) :
    (conjPoly (gF θ Q.A Q.y) σ).map (L.val : L →+* ℂ) =
      Q.A.map (Int.castRingHom ℂ) + C ((Q.y : ℂ) * ((σ (θ : F) : L) : ℂ)) * X := by
  unfold conjPoly gF
  rw [Polynomial.map_map, Polynomial.map_map]
  set φ : 𝓞 F →+* ℂ := ((L.val : L →+* ℂ).comp (σ : F →+* L)).comp (algebraMap (𝓞 F) F)
  rw [Polynomial.map_add, Polynomial.map_mul, map_C, map_X, Polynomial.map_map]
  have hφ : φ.comp (Int.castRingHom (𝓞 F)) = Int.castRingHom ℂ := RingHom.ext_int _ _
  rw [hφ, map_mul, map_intCast]
  rfl

end Conj

section Main

variable {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h) {N : ℤ[X]}

theorem eval_map_val {L : IntermediateField ℚ ℂ} (p : ℤ[X]) (x : L) :
    (p.map (Int.castRingHom ℂ)).eval (x : ℂ) = ((p.map (Int.castRingHom L)).eval x : L) := by
  have e : p.map (Int.castRingHom ℂ) = (p.map (Int.castRingHom L)).map (L.val : L →+* ℂ) := by
    rw [Polynomial.map_map]; congr 1
  rw [e, eval_map]
  exact eval₂_at_apply (p := p.map (Int.castRingHom L)) (L.val : L →+* ℂ) x

theorem eval_map_algEquiv {L : IntermediateField ℚ ℂ} (ρ : L ≃ₐ[ℚ] L) (p : ℤ[X]) (x : L) :
    ρ ((p.map (Int.castRingHom L)).eval x) = (p.map (Int.castRingHom L)).eval (ρ x) := by
  have e : (p.map (Int.castRingHom L)).map (ρ : L →+* L) = p.map (Int.castRingHom L) := by
    rw [Polynomial.map_map]; congr 1; exact RingHom.ext_int _ _
  calc ρ ((p.map (Int.castRingHom L)).eval x)
      = (p.map (Int.castRingHom L)).eval₂ (ρ : L →+* L) ((ρ : L →+* L) x) :=
        (eval₂_at_apply (p := p.map (Int.castRingHom L)) (ρ : L →+* L) x).symm
    _ = ((p.map (Int.castRingHom L)).map (ρ : L →+* L)).eval (ρ x) := (eval_map _ _).symm
    _ = _ := by rw [e]

/-- **Equivariance of the coordinate.** If `z` is a root of `g_i`, `ρ z` a root of `g_{i'}`, and
`r ∈ L` is `r_i`, then `ρ r = r_{i'}`. -/
theorem rho_r_eq {L : IntermediateField ℚ ℂ} (ρ : L ≃ₐ[ℚ] L) {z r : L} {i i' : Fin h.natDegree}
    (hz : (gC ℓ Q i).IsRoot (z : ℂ)) (hρz : (gC ℓ Q i').IsRoot ((ρ z : L) : ℂ))
    (hr : (r : ℂ) = ℓ i) : ((ρ r : L) : ℂ) = ℓ i' := by
  have hy : (Q.y : ℂ) ≠ 0 := by exact_mod_cast y_ne_zero Q
  have hz0 := root_ne_zero ℓ Q hρz
  rw [IsRoot.def, eval_gC] at hz hρz
  -- the relation in `L`
  have hL : (Q.A.map (Int.castRingHom L)).eval z + (Q.y : L) * r * z = 0 := by
    apply Subtype.val_injective
    rw [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_mul,
      ← eval_map_val, hr]
    simpa using hz
  have hρ := congrArg ρ hL
  rw [map_add, map_mul, map_mul, map_intCast, eval_map_algEquiv, map_zero] at hρ
  have hC := congrArg (fun w : L => (w : ℂ)) hρ
  simp only [IntermediateField.coe_add, IntermediateField.coe_mul, IntermediateField.coe_zero] at hC
  push_cast at hC
  rw [← eval_map_val] at hC
  have : (Q.y : ℂ) * ((ρ z : L) : ℂ) * (((ρ r : L) : ℂ) - ℓ i') = 0 := by
    linear_combination hC - hρz
  rcases mul_eq_zero.1 this with h1 | h1
  · exact absurd h1 (mul_ne_zero hy hz0)
  · exact sub_eq_zero.1 h1

theorem aeval_h_eq_zero_of_mem {z : ℂ} (hz : z ∈ (fQ h).rootSet ℂ) : aeval z h = 0 := by
  have := (mem_rootSet.1 hz).2
  rwa [fQ, ← algebraMap_int_eq, aeval_map_algebraMap] at this

theorem mem_rootSet_of_aeval {z : ℂ} (hh : h.Monic) (hz : aeval z h = 0) :
    z ∈ (fQ h).rootSet ℂ := by
  rw [mem_rootSet]
  refine ⟨fun h0 => (hh.map (Int.castRingHom ℚ)).ne_zero h0, ?_⟩
  rwa [fQ, ← algebraMap_int_eq, aeval_map_algebraMap]

set_option maxHeartbeats 1600000 in
theorem exists_blocks_aux (hh : h.Monic)
    (hN : N.map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i) (i₀₀ : Fin h.natDegree)
    {F : IntermediateField ℚ ℂ} [NumberField F] (θ : 𝓞 F) (hθc : (((θ : F) : ℂ)) = ℓ i₀₀)
    (hθ : Algebra.adjoin ℚ {(θ : F)} = ⊤) (hmin : minpoly ℤ θ = h) (hFL : F ≤ Lf N) :
    ∃ (B : Blocks (Lf N ≃ₐ[ℚ] Lf N) (Lf N) h.natDegree) (i₀ : Fin h.natDegree),
      (∀ i j, (gC ℓ Q i).IsRoot (B.ξ i j : ℂ)) ∧
      (∀ (ρ : Lf N ≃ₐ[ℚ] Lf N) i,
        ((ρ ⟨ℓ i, r_mem_L ℓ Q hN i⟩ : Lf N) : ℂ) = ℓ (B.τ ρ i)) ∧
      (∀ i j, ∃ g, B.τ g i = j) ∧
      (∀ a : Equiv.Perm (Fin 5), ∃ g, B.τ g i₀ = i₀ ∧ B.s g i₀ = a) ∧
      (∃ g, ∃ c : Equiv.Perm (Fin 5), c ≠ 1 ∧ B.τ g = 1 ∧ B.s g i₀ = c ∧
        ∀ l, l ≠ i₀ → B.s g l = 1) := by
  classical
  obtain ⟨S, -, hSg, hgsep, hsymm⟩ := exists_qsetup Q θ hθ hmin
  set ι₀ : F →ₐ[ℚ] Lf N := IntermediateField.inclusion hFL
  -- embeddings send `θ` to roots of `h`
  have hθh : aeval (θ : F) h = 0 := by
    have h1 := minpoly.aeval ℤ θ
    rw [hmin] at h1
    have h2 := congrArg (algebraMap (𝓞 F) F) h1
    rwa [← aeval_algebraMap_apply, map_zero] at h2
  have hσroot : ∀ σ : F →ₐ[ℚ] Lf N, (((σ (θ : F)) : Lf N) : ℂ) ∈ (fQ h).rootSet ℂ := by
    intro σ
    apply mem_rootSet_of_aeval hh
    have e1 := Polynomial.aeval_algHom_apply ((σ : F →+* Lf N).toIntAlgHom) (θ : F) h
    rw [hθh, map_zero] at e1
    have e2 := Polynomial.aeval_algHom_apply (((Lf N).val : Lf N →+* ℂ).toIntAlgHom)
      (σ (θ : F)) h
    change aeval (σ (θ : F)) h = 0 at e1
    rw [e1, map_zero] at e2
    exact e2
  -- the conjugates over `L`
  have hconj : ∀ σ : F →ₐ[ℚ] Lf N, ∀ i, (ℓ i : ℂ) = ((σ (θ : F) : Lf N) : ℂ) →
      (conjPoly S.g σ).map ((Lf N).val : Lf N →+* ℂ) = gC ℓ Q i := by
    intro σ i hi
    rw [hSg, conjPoly_map_val, gC, hi]
  have hSplitN : ((fQ N).map (algebraMap ℚ (Lf N))).Splits :=
    (adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)).splits
  have hN0 : (fQ N).map (algebraMap ℚ (Lf N)) ≠ 0 := by
    intro h0
    apply N_ne_zero ℓ Q hN
    have : ((fQ N).map (algebraMap ℚ (Lf N))).map ((Lf N).val : Lf N →+* ℂ) = 0 := by
      rw [h0, Polynomial.map_zero]
    rwa [Polynomial.map_map, fQ, Polynomial.map_map] at this
  have hNval : ((fQ N).map (algebraMap ℚ (Lf N))).map ((Lf N).val : Lf N →+* ℂ) =
      N.map (Int.castRingHom ℂ) := by
    rw [Polynomial.map_map, fQ, Polynomial.map_map]; rfl
  have hι₀ : ((ι₀ (θ : F) : Lf N) : ℂ) = ℓ i₀₀ := hθc
  have C : Ctx S ι₀ :=
    { hspl := by
        refine hSplitN.of_dvd hN0 ?_
        rw [← map_dvd_map' ((Lf N).val : Lf N →+* ℂ), hNval, hconj ι₀ i₀₀ hι₀.symm, hN]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ _)
      hgsep := hgsep
      hsymm := by
        letI : Algebra F (Lf N) := ι₀.toRingHom.toAlgebra
        haveI : IsScalarTower ℚ F (Lf N) :=
          IsScalarTower.of_algebraMap_eq (fun x => (ι₀.commutes x).symm)
        haveI : IsGalois F (Lf N) := IsGalois.tower_top_of_isGalois ℚ F (Lf N)
        intro hF
        exact hsymm (Lf N) }
  -- the coordinates
  have hkabs : Nat.card (F →ₐ[ℚ] Lf N) = h.natDegree := by
    rw [natCard_embeddings θ hθ ι₀, hmin]
  let κf : Fin (Nat.card (F →ₐ[ℚ] Lf N)) → Fin h.natDegree := fun a =>
    ℓ.symm ⟨((embEquiv F (Lf N) a (θ : F) : Lf N) : ℂ), hσroot _⟩
  have hκf : ∀ a, (ℓ (κf a) : ℂ) = ((embEquiv F (Lf N) a (θ : F) : Lf N) : ℂ) := fun a => by
    simp [κf]
  have hκinj : Function.Injective κf := by
    intro a b hab
    have h1 : ((embEquiv F (Lf N) a (θ : F) : Lf N) : ℂ) =
        ((embEquiv F (Lf N) b (θ : F) : Lf N) : ℂ) := by rw [← hκf, ← hκf, hab]
    apply (embEquiv F (Lf N)).injective
    apply AlgHom.ext_of_adjoin_eq_top hθ
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact Subtype.val_injective h1
  have hκbij : Function.Bijective κf := by
    refine (Fintype.bijective_iff_injective_and_card κf).2 ⟨hκinj, ?_⟩
    rw [Fintype.card_fin, Fintype.card_fin, hkabs]
  let κ := Equiv.ofBijective κf hκbij
  have hxi : ∀ a j, (gC ℓ Q (κ a)).IsRoot ((C.xi a j : Lf N) : ℂ) := by
    intro a j
    have h1 := (C.isRoot_xi a j).map (f := ((Lf N).val : Lf N →+* ℂ))
    rwa [hconj _ (κ a) (hκf a)] at h1
  let B := Blocks'.reindex C.blocks κ (fun _ => 1)
  have hBroot : ∀ i j, (gC ℓ Q i).IsRoot ((B.ξ i j : Lf N) : ℂ) := by
    intro i j
    obtain ⟨a, rfl⟩ := κ.surjective i
    have e : B.ξ (κ a) j = C.xi a j := by
      have := Blocks'.reindex_ξ C.blocks κ (fun _ => 1) a j
      simp only [Equiv.Perm.coe_one, id] at this
      exact this
    rw [e]; exact hxi a j
  refine ⟨B, κ ((embEquiv F (Lf N)).symm ι₀), hBroot, ?_, ?_, ?_, ?_⟩
  · intro ρ i
    have hz := hBroot i 0
    have hρz : (gC ℓ Q (B.τ ρ i)).IsRoot (((ρ (B.ξ i 0)) : Lf N) : ℂ) := by
      have : ρ (B.ξ i 0) = B.ξ (B.τ ρ i) (B.s ρ i 0) := B.act ρ i 0
      rw [this]; exact hBroot _ _
    exact rho_r_eq ℓ Q ρ hz hρz rfl
  · exact Blocks'.reindex_htop C.blocks κ _ C.htop
  · exact Blocks'.reindex_hcoord C.blocks κ _ _ C.hcoord
  · exact Blocks'.reindex_hinert C.blocks κ _ _ C.hinert

/-- **The product structure on the roots of the conjugates** (some enumeration). -/
theorem exists_blocks0 (hh : h.Monic) (hirr : Irreducible h) (hk : 1 ≤ h.natDegree)
    (hN : N.map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i) :
    ∃ (B : Blocks (Lf N ≃ₐ[ℚ] Lf N) (Lf N) h.natDegree) (i₀ : Fin h.natDegree),
      (∀ i j, (gC ℓ Q i).IsRoot (B.ξ i j : ℂ)) ∧
      (∀ (ρ : Lf N ≃ₐ[ℚ] Lf N) i,
        ((ρ ⟨ℓ i, r_mem_L ℓ Q hN i⟩ : Lf N) : ℂ) = ℓ (B.τ ρ i)) ∧
      (∀ i j, ∃ g, B.τ g i = j) ∧
      (∀ a : Equiv.Perm (Fin 5), ∃ g, B.τ g i₀ = i₀ ∧ B.s g i₀ = a) ∧
      (∃ g, ∃ c : Equiv.Perm (Fin 5), c ≠ 1 ∧ B.τ g = 1 ∧ B.s g i₀ = c ∧
        ∀ l, l ≠ i₀ → B.s g l = 1) := by
  have hirrQ : Irreducible (fQ h) := by
    have := (hh.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).1 hirr
    rwa [algebraMap_int_eq] at this
  have hr₀ : aeval (ℓ ⟨0, hk⟩ : ℂ) h = 0 := aeval_h_eq_zero_of_mem (ℓ ⟨0, hk⟩).2
  obtain ⟨hNF, θ, hθc, hθ, hmin⟩ := exists_theta hh hirrQ hr₀
  exact exists_blocks_aux ℓ Q hh hN ⟨0, hk⟩ θ hθc hθ hmin
    (adjoin_simple_le_iff.2 (r_mem_L ℓ Q hN ⟨0, hk⟩))

/-- **The product structure on the program's enumeration.** Let `ξ i j` enumerate the roots of
`g_i` (injective in `j`). Then there is product-form data on `ξ` for `Gal(L/ℚ)`, `L = ℚ(roots of N)`,
whose coordinate action is the action on the roots of `h`, with the three hypotheses of
`Blocks.isPreprimitive`. -/
theorem exists_blocks (hh : h.Monic) (hirr : Irreducible h) (hk : 1 ≤ h.natDegree)
    (hN : N.map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i)
    (ξ : Fin h.natDegree → Fin 5 → ℂ) (hξ : ∀ i j, (gC ℓ Q i).IsRoot (ξ i j))
    (hξi : ∀ i, Function.Injective (ξ i)) :
    ∃ (B : Blocks (Lf N ≃ₐ[ℚ] Lf N) (Lf N) h.natDegree) (i₀ : Fin h.natDegree),
      (∀ i j, (B.ξ i j : ℂ) = ξ i j) ∧
      (∀ (ρ : Lf N ≃ₐ[ℚ] Lf N) i,
        ((ρ ⟨ℓ i, r_mem_L ℓ Q hN i⟩ : Lf N) : ℂ) = ℓ (B.τ ρ i)) ∧
      (∀ i j, ∃ g, B.τ g i = j) ∧
      (∀ a : Equiv.Perm (Fin 5), ∃ g, B.τ g i₀ = i₀ ∧ B.s g i₀ = a) ∧
      (∃ g, ∃ c : Equiv.Perm (Fin 5), c ≠ 1 ∧ B.τ g = 1 ∧ B.s g i₀ = c ∧
        ∀ l, l ≠ i₀ → B.s g l = 1) := by
  classical
  obtain ⟨B₀, i₀, hroot, hτr, htop, hcoord, hinert⟩ := exists_blocks0 ℓ Q hh hirr hk hN
  have hex : ∀ a j, ∃ j', ξ a j' = ((B₀.ξ a j : Lf N) : ℂ) := fun a j =>
    exists_eq_of_root_five (gC_monic ℓ Q _) (natDegree_gC ℓ Q _) (ξ a) (hξi _)
      (fun j' => hξ _ j') (hroot a j)
  let πf : Fin h.natDegree → Fin 5 → Fin 5 := fun a j => Classical.choose (hex a j)
  have hπf : ∀ a j, ξ a (πf a j) = ((B₀.ξ a j : Lf N) : ℂ) := fun a j =>
    Classical.choose_spec (hex a j)
  have hπinj : ∀ a, Function.Injective (πf a) := by
    intro a j j' hjj
    have h1 : B₀.ξ a j = B₀.ξ a j' := Subtype.val_injective (by rw [← hπf, ← hπf, hjj])
    exact (B₀.inj _ _ _ _ h1).2
  let π : Fin h.natDegree → Equiv.Perm (Fin 5) := fun a =>
    Equiv.ofBijective (πf a) (Finite.injective_iff_bijective.1 (hπinj a))
  let B := Blocks'.reindex B₀ (Equiv.refl _) π
  have hBτ : ∀ ρ i, B.τ ρ i = B₀.τ ρ i := fun ρ i => Blocks'.reindex_τ B₀ (Equiv.refl _) π ρ i
  refine ⟨B, i₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    obtain ⟨j₀, rfl⟩ := (π i).surjective j
    have := Blocks'.reindex_ξ B₀ (Equiv.refl _) π i j₀
    simp only [Equiv.refl_apply] at this
    rw [this]
    exact (hπf i j₀).symm
  · intro ρ i; rw [hBτ]; exact hτr ρ i
  · exact Blocks'.reindex_htop B₀ (Equiv.refl _) π htop
  · exact Blocks'.reindex_hcoord B₀ (Equiv.refl _) π i₀ hcoord
  · exact Blocks'.reindex_hinert B₀ (Equiv.refl _) π i₀ hinert
end Main

end GaloisGroups.E2E.NumberTheoryProg
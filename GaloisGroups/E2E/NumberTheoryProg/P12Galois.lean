import GaloisGroups.E2E.NumberTheoryProg.P12Blocks
import GaloisGroups.E2E.NumberTheoryProg.P12Readoff

/-!
# Proposition 1.2: labelled Galois groups through `Gal(L/ℚ)`, and the norm polynomial `N`

* **`galLab_iff_L`**: if all complex roots of `p` lie in a normal `L ⊆ ℂ`, then `π ∈ GalLab p e`
  iff some `ρ ∈ Gal(L/ℚ)` maps `e i` to `e (π i)` for all `i` (restriction and extension of
  automorphisms along `ℚ(roots of p) ⊆ L`).
* `irreducible_of_transitive`: a monic `p ∈ ℤ[X]`, separable over `ℚ`, whose roots are permuted
  transitively by `Gal(L/ℚ)`, is irreducible.
* For the norm polynomial `N = ∏_i g_i` (`hN`): `N_monic`, `natDegree_N`, `N_separable`
  (`5k` distinct roots), `N_irreducible` (`Gal(L/ℚ)` transitive on them),
  `exists_coord` (every root of `N` is a root of exactly one `g_i`), `gC_separable`.
-/

open Polynomial NumberField IntermediateField

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

section Bridge

/-- **Labelled Galois groups through a normal field.** -/
theorem galLab_iff_L {p : ℤ[X]} (e : Labelling p) (L : IntermediateField ℚ ℂ) [Normal ℚ L]
    (hmem : ∀ i, (e i : ℂ) ∈ L) (π : Equiv.Perm (Fin p.natDegree)) :
    π ∈ GalLab p e ↔ ∃ ρ : L ≃ₐ[ℚ] L, ∀ i, ((ρ ⟨e i, hmem i⟩ : L) : ℂ) = e (π i) := by
  classical
  set R := Core.rootField (fQ p) ℂ
  have hRL : R ≤ L := by
    show IntermediateField.adjoin ℚ _ ≤ L
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    obtain ⟨i, hi⟩ := e.surjective ⟨z, hz⟩
    have := hmem i
    rwa [hi] at this
  letI : Algebra R L := (IntermediateField.inclusion hRL).toRingHom.toAlgebra
  haveI : IsScalarTower ℚ R L :=
    IsScalarTower.of_algebraMap_eq (fun x => ((IntermediateField.inclusion hRL).commutes x).symm)
  have halg : ∀ x : R, ((algebraMap R L x : L) : ℂ) = (x : ℂ) := fun x => rfl
  unfold GalLab
  rw [Core.mem_galPermGroup_iff_adjoin]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.liftNormal L, fun i => ?_⟩
    have h1 := AlgEquiv.liftNormal_commutes φ L ⟨e i, Core.mem_rootField _ _ (e i).2⟩
    have h2 : algebraMap R L ⟨e i, Core.mem_rootField _ _ (e i).2⟩ = ⟨e i, hmem i⟩ := rfl
    rw [h2] at h1
    rw [h1, halg, hφ i]
  · rintro ⟨ρ, hρ⟩
    refine ⟨ρ.restrictNormal R, fun i => ?_⟩
    have h1 := AlgEquiv.restrictNormal_commutes ρ R ⟨e i, Core.mem_rootField _ _ (e i).2⟩
    have h2 : algebraMap R L ⟨e i, Core.mem_rootField _ _ (e i).2⟩ = ⟨e i, hmem i⟩ := rfl
    rw [h2] at h1
    rw [← halg, h1, hρ i]

end Bridge

section Irred

/-- A monic, separable `p ∈ ℤ[X]` whose roots are permuted transitively by `Gal(L/ℚ)` is
irreducible. -/
theorem irreducible_of_transitive {p : ℤ[X]} (hm : p.Monic) (hsep : (fQ p).Separable)
    (L : IntermediateField ℚ ℂ) (hmem : ∀ z ∈ (fQ p).rootSet ℂ, z ∈ L)
    (htr : ∀ x y : L, (x : ℂ) ∈ (fQ p).rootSet ℂ → (y : ℂ) ∈ (fQ p).rootSet ℂ →
      ∃ ρ : L ≃ₐ[ℚ] L, ρ x = y)
    (hpos : 0 < p.natDegree) : Irreducible p := by
  classical
  have hp0 : fQ p ≠ 0 := (hm.map _).ne_zero
  have hdeg : (fQ p).natDegree = p.natDegree := hm.natDegree_map _
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root ((fQ p).map (algebraMap ℚ ℂ))
    (by rw [degree_map, degree_eq_natDegree hp0, hdeg]; exact_mod_cast hpos.ne')
  have hxr : x ∈ (fQ p).rootSet ℂ := by
    rw [mem_rootSet]; exact ⟨hp0, by rwa [aeval_def, eval₂_eq_eval_map]⟩
  have hint : IsIntegral ℚ x := (isAlgebraic_of_mem_rootSet hxr).isIntegral
  set q := minpoly ℚ x
  have hqd : q ∣ fQ p := minpoly.dvd ℚ x (mem_rootSet.1 hxr).2
  -- every root of `p` is a root of `q`
  have hsub : (fQ p).rootSet ℂ ⊆ q.rootSet ℂ := by
    intro y hy
    obtain ⟨ρ, hρ⟩ := htr ⟨x, hmem x hxr⟩ ⟨y, hmem y hy⟩ hxr hy
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    have h1 : aeval (⟨x, hmem x hxr⟩ : L) q = 0 := by
      apply (L.val : L →+* ℂ).injective
      rw [map_zero]
      have := aeval_algHom_apply L.val (⟨x, hmem x hxr⟩ : L) q
      exact this.symm.trans (minpoly.aeval ℚ x)
    have h2 := aeval_algHom_apply (ρ : L →ₐ[ℚ] L) (⟨x, hmem x hxr⟩ : L) q
    rw [h1, map_zero, AlgEquiv.coe_algHom, hρ] at h2
    have h3 := aeval_algHom_apply L.val (⟨y, hmem y hy⟩ : L) q
    rw [h2, map_zero] at h3
    exact h3
  have hq : Fintype.card (q.rootSet ℂ) ≤ q.natDegree := by
    classical
    rw [← Set.toFinset_card]
    calc (q.rootSet ℂ).toFinset.card ≤ (q.aroots ℂ).toFinset.card :=
          Finset.card_le_card (by intro z hz; simpa [Polynomial.rootSet_def] using hz)
      _ ≤ (q.aroots ℂ).card := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := (card_roots' _).trans natDegree_map_le
  have hcard : (fQ p).natDegree ≤ q.natDegree := by
    have e1 := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep (IsAlgClosed.splits _)
    calc (fQ p).natDegree = Fintype.card ((fQ p).rootSet ℂ) := e1.symm
      _ ≤ Fintype.card (q.rootSet ℂ) := Set.card_le_card hsub
      _ ≤ q.natDegree := hq
  have hqm : q.Monic := minpoly.monic hint
  have heq : fQ p = q := eq_of_monic_of_dvd_of_natDegree_le hqm (hm.map _) hqd hcard
  have hirrQ : Irreducible (fQ p) := by rw [heq]; exact minpoly.irreducible hint
  have := (hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)).2
  apply this
  rwa [algebraMap_int_eq]
end Irred

section NFacts

theorem eq_prod_of_root_five {p : ℂ[X]} (hm : p.Monic) (hd : p.natDegree = 5) (v : Fin 5 → ℂ)
    (hv : Function.Injective v) (hroot : ∀ j, p.IsRoot (v j)) : p = ∏ j, (X - C (v j)) := by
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
  have h1 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  rw [← h1, ← heq, Multiset.map_map]
  rfl

/-- Over `ℂ`, polynomials without a common root are coprime. -/
theorem isCoprime_of_no_common_root {p q : ℂ[X]} (hp : p ≠ 0)
    (h : ∀ z, p.IsRoot z → q.IsRoot z → False) : IsCoprime p q := by
  refine isCoprime_of_irreducible_dvd (fun h0 => hp h0.1) fun d hd hdp hdq => ?_
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root d (degree_pos_of_irreducible hd).ne'
  obtain ⟨e, rfl⟩ := hdp
  obtain ⟨e', he'⟩ := hdq
  apply h z
  · simp [IsRoot.def, hz.eq_zero]
  · rw [he']; simp [IsRoot.def, hz.eq_zero]

variable {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h) {N : ℤ[X]}

set_option maxHeartbeats 800000 in
/-- **The norm polynomial `N`.** For `N = ∏ g_i` over `ℂ`: `N` is monic of degree `5k`, separable,
irreducible; each `g_i` is separable, every root of `N` is a root of exactly one `g_i`. -/
theorem N_facts (hh : h.Monic) (hirr : Irreducible h) (hk : 1 ≤ h.natDegree)
    (hN : N.map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i) :
    N.Monic ∧ N.natDegree = 5 * h.natDegree ∧ (fQ N).Separable ∧ Irreducible N ∧
      (∀ i, (gC ℓ Q i).Separable) ∧
      (∀ z, (N.map (Int.castRingHom ℂ)).IsRoot z ↔ ∃ i, (gC ℓ Q i).IsRoot z) ∧
      (∀ i i' z, (gC ℓ Q i).IsRoot z → (gC ℓ Q i').IsRoot z → i = i') := by
  classical
  obtain ⟨B, i₀, hroot, -, htop, hcoord, -⟩ := exists_blocks0 ℓ Q hh hirr hk hN
  set v : Fin h.natDegree → Fin 5 → ℂ := fun i j => (B.ξ i j : ℂ)
  have hvinj : ∀ i j i' j', v i j = v i' j' → i = i' ∧ j = j' := fun i j i' j' hv =>
    B.inj _ _ _ _ (Subtype.val_injective hv)
  have hgprod : ∀ i, gC ℓ Q i = ∏ j, (X - C (v i j)) := fun i =>
    eq_prod_of_root_five (gC_monic ℓ Q i) (natDegree_gC ℓ Q i) (v i)
      (fun j j' hj => (hvinj i j i j' hj).2) (hroot i)
  have hex : ∀ i z, (gC ℓ Q i).IsRoot z → ∃ j, v i j = z := fun i z hz =>
    exists_eq_of_root_five (gC_monic ℓ Q i) (natDegree_gC ℓ Q i) (v i)
      (fun j j' hj => (hvinj i j i j' hj).2) (hroot i) hz
  have hdisj : ∀ i i' z, (gC ℓ Q i).IsRoot z → (gC ℓ Q i').IsRoot z → i = i' := by
    intro i i' z hz hz'
    obtain ⟨j, rfl⟩ := hex i z hz
    obtain ⟨j', hj'⟩ := hex i' _ hz'
    exact (hvinj _ _ _ _ hj'.symm).1
  have hsepg : ∀ i, (gC ℓ Q i).Separable := fun i => by
    rw [hgprod i]
    exact (separable_prod_X_sub_C_iff' (s := Finset.univ) (f := v i)).2
      (fun j _ j' _ hj => (hvinj i j i j' hj).2)
  -- `N` over `ℂ`

  have hNC : N.map (Int.castRingHom ℂ) = (fQ N).map (algebraMap ℚ ℂ) := by
    rw [fQ, Polynomial.map_map]; rfl
  have hmonC : (N.map (Int.castRingHom ℂ)).Monic := by
    rw [hN]; exact monic_prod_of_monic _ _ fun i _ => gC_monic ℓ Q i
  have hNm : N.Monic := monic_of_injective (RingHom.injective_int _) hmonC
  have hsepC : (N.map (Int.castRingHom ℂ)).Separable := by
    rw [hN]
    refine separable_prod' (fun i _ i' _ hii => ?_) (fun i _ => hsepg i)
    exact isCoprime_of_no_common_root (gC_monic ℓ Q i).ne_zero
      (fun z hz hz' => hii (hdisj i i' z hz hz'))
  have hsepQ : (fQ N).Separable := by
    rw [hNC] at hsepC; exact (Polynomial.separable_map _).1 hsepC
  have hdeg : N.natDegree = 5 * h.natDegree := by
    have := congrArg natDegree hN
    rw [natDegree_map_eq_of_injective (RingHom.injective_int _),
      natDegree_prod_of_monic _ _ fun i _ => gC_monic ℓ Q i] at this
    rw [this]
    simp [natDegree_gC, mul_comm]
  have hrootN : ∀ z, (N.map (Int.castRingHom ℂ)).IsRoot z ↔ ∃ i, (gC ℓ Q i).IsRoot z := by
    intro z
    rw [hN, IsRoot.def, eval_prod, Finset.prod_eq_zero_iff]
    simp [IsRoot.def]
  -- irreducibility from transitivity
  have hmemN : ∀ z ∈ (fQ N).rootSet ℂ, z ∈ Lf N := fun z hz => Core.mem_rootField _ _ hz
  have hrootset : ∀ z, z ∈ (fQ N).rootSet ℂ → ∃ i j, v i j = z := by
    intro z hz
    have h1 : (N.map (Int.castRingHom ℂ)).IsRoot z := by
      rw [mem_rootSet, aeval_def, eval₂_eq_eval_map, ← hNC] at hz; exact hz.2
    obtain ⟨i, hi⟩ := (hrootN z).1 h1
    obtain ⟨j, hj⟩ := hex i z hi
    exact ⟨i, j, hj⟩
  have htr : ∀ x y : Lf N, (x : ℂ) ∈ (fQ N).rootSet ℂ → (y : ℂ) ∈ (fQ N).rootSet ℂ →
      ∃ ρ : Lf N ≃ₐ[ℚ] Lf N, ρ x = y := by
    intro x y hx hy
    obtain ⟨i, j, hij⟩ := hrootset _ hx
    obtain ⟨i', j', hij'⟩ := hrootset _ hy
    have ex : x = B.ξ i j := Subtype.val_injective hij.symm
    have ey : y = B.ξ i' j' := Subtype.val_injective hij'.symm
    obtain ⟨g₁, hg₁⟩ := htop i₀ i
    obtain ⟨g₂, hg₂⟩ := htop i₀ i'
    set j₁ := (B.s g₁ i₀).symm j
    set j₂ := (B.s g₂ i₀).symm j'
    obtain ⟨g, hgτ, hgs⟩ := hcoord (Equiv.swap j₁ j₂)
    have a1 : g₁ (B.ξ i₀ j₁) = B.ξ i j := by
      have := B.act g₁ i₀ j₁
      rw [hg₁] at this
      simpa [j₁] using this
    have a2 : g₂ (B.ξ i₀ j₂) = B.ξ i' j' := by
      have := B.act g₂ i₀ j₂
      rw [hg₂] at this
      simpa [j₂] using this
    have a3 : g (B.ξ i₀ j₁) = B.ξ i₀ j₂ := by
      have := B.act g i₀ j₁
      rw [hgτ, hgs, Equiv.swap_apply_left] at this
      exact this
    refine ⟨g₁.symm.trans (g.trans g₂), ?_⟩
    rw [ex, ey, AlgEquiv.trans_apply, AlgEquiv.trans_apply, ← a1, AlgEquiv.symm_apply_apply, a3, a2]
  have hpos : 0 < N.natDegree := by rw [hdeg]; omega
  exact ⟨hNm, hdeg, hsepQ, irreducible_of_transitive hNm hsepQ (Lf N) hmemN htr hpos, hsepg,
    hrootN, hdisj⟩

end NFacts

end GaloisGroups.E2E.NumberTheoryProg
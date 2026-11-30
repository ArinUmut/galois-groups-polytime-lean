import Mathlib
import GaloisGroups.E2E.Galois.Labels

/-!
# The labelled Galois group through the relations of the roots

For `q ∈ F[X]` with roots in `E` labelled by `e : ι ≃ rootSet q E`, a permutation `π` of the labels
lies in the labelled Galois group `galPermGroup q E e` iff every polynomial relation over `F` among
the labelled roots is also a relation among the permuted roots (`mem_galPermGroup_iff_rel`). This is
the classical description of the Galois group as the stabilizer of the ideal of relations. The
condition does not mention the splitting field, so it is invariant under an isomorphism of base
fields and an injective map of root fields (`relStable_map_iff`, `galPermGroup_eq_of_map`).

This carries statements about Galois groups over subfields of the splitting field of `f` to the
fields `ℚ(θ) ⊆ ℂ` of the oracle contracts.
-/

namespace GaloisGroups

open Polynomial

section Relations

variable {F : Type*} [Field F] {E : Type*} [Field E] [Algebra F E] {ι : Type*}

/-- Every relation over `F` among the values `v i` is a relation among the values `v (π i)`. -/
def RelStable (v : ι → E) (π : Equiv.Perm ι) : Prop :=
  ∀ P : MvPolynomial ι F, MvPolynomial.aeval v P = 0 → MvPolynomial.aeval (fun i => v (π i)) P = 0

variable (q : F[X]) [Fact ((q.map (algebraMap F E)).Splits)]

theorem rootsEquivRootsAux_val (x : q.rootSet q.SplittingField) :
    ((Gal.rootsEquivRootsAux q E x : q.rootSet E) : E) = algebraMap q.SplittingField E x :=
  rfl

/-- **The labelled Galois group is the stabilizer of the relations among the roots.** -/
theorem mem_galPermGroup_iff_rel (e : ι ≃ q.rootSet E) (π : Equiv.Perm ι) :
    π ∈ galPermGroup q E e ↔ RelStable (F := F) (fun i => (e i : E)) π := by
  set SF := q.SplittingField
  set j : SF →ₐ[F] E := IsScalarTower.toAlgHom F SF E with hj
  have hjinj : Function.Injective j := j.toRingHom.injective
  set y : ι → SF := fun i => ((Gal.rootsEquivRootsAux q E).symm (e i) : SF) with hy
  have hjy : ∀ i, j (y i) = e i := fun i => by
    have h := rootsEquivRootsAux_val (E := E) q ((Gal.rootsEquivRootsAux q E).symm (e i))
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  have hev : ∀ (w : ι → SF) (P : MvPolynomial ι F),
      MvPolynomial.aeval (fun i => j (w i)) P = j (MvPolynomial.aeval w P) := fun w P =>
    (MvPolynomial.comp_aeval_apply w j P).symm
  rw [mem_galPermGroup_iff]
  constructor
  · rintro ⟨τ, hτ⟩ P hP
    have hval : ∀ i, (e (π i) : E) = j (τ (y i)) := by
      intro i
      rw [← hτ i, Gal.smul_def]
      rfl
    simp_rw [hval]
    have hP' : MvPolynomial.aeval y P = 0 := by
      apply hjinj
      rw [← hev, map_zero]
      simpa only [hjy] using hP
    have hτP : MvPolynomial.aeval (fun i => τ (y i)) P = τ (MvPolynomial.aeval y P) :=
      (MvPolynomial.comp_aeval_apply y τ.toAlgHom P).symm
    rw [hev (fun i => τ (y i)), hτP, hP', map_zero, map_zero]
  · intro hrel
    -- the evaluation at the roots in the splitting field is onto
    set f : MvPolynomial ι F →ₐ[F] SF := MvPolynomial.aeval y with hf
    have hrange : Set.range y = q.rootSet SF := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact ((Gal.rootsEquivRootsAux q E).symm (e i)).2
      · intro hz
        refine ⟨e.symm (Gal.rootsEquivRootsAux q E ⟨z, hz⟩), ?_⟩
        simp [hy]
    have hsurj : Function.Surjective f := by
      rw [← AlgHom.range_eq_top, hf, MvPolynomial.aeval_range, hrange]
      exact SplittingField.adjoin_rootSet q
    set g : MvPolynomial ι F →ₐ[F] SF := MvPolynomial.aeval fun i => y (π i) with hg
    have hker : ∀ P, P ∈ RingHom.ker f → g P = 0 := by
      intro P hP
      rw [RingHom.mem_ker] at hP
      have h1 : MvPolynomial.aeval (fun i => (e i : E)) P = 0 := by
        simp_rw [← hjy]
        rw [hev, ← hf, hP, map_zero]
      have h2 := hrel P h1
      apply hjinj
      rw [map_zero, hg, ← hev]
      simpa only [hjy] using h2
    set τ₀ : SF →ₐ[F] SF := (Ideal.Quotient.liftₐ (RingHom.ker f) g hker).comp
      (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom with hτ₀
    have hτ₀f : ∀ P, τ₀ (f P) = g P := by
      intro P
      rw [hτ₀, AlgHom.comp_apply]
      have : (Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.toAlgHom (f P) =
          Ideal.Quotient.mk _ P := by
        apply (Ideal.quotientKerAlgEquivOfSurjective hsurj).injective
        simp
      rw [this]
      exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (RingHom.ker f) g hker) P
    set τ : q.Gal := AlgEquiv.ofBijective τ₀ (AlgHom.normal_bijective F SF SF τ₀)
    refine ⟨τ, fun i => ?_⟩
    have hτy : τ (y i) = y (π i) := by
      have h := hτ₀f (MvPolynomial.X i)
      simp only [hf, hg, MvPolynomial.aeval_X] at h
      exact h
    apply Subtype.ext
    rw [Gal.smul_def]
    change j (τ (y i)) = _
    rw [hτy, hjy]

/-- Two labellings with the same relation-stabilizers give the same labelled Galois group. -/
theorem galPermGroup_eq_of_rel {F' : Type*} [Field F'] {E' : Type*} [Field E'] [Algebra F' E']
    (q' : F'[X]) [Fact ((q'.map (algebraMap F' E')).Splits)] (e : ι ≃ q.rootSet E)
    (e' : ι ≃ q'.rootSet E')
    (h : ∀ π, RelStable (F := F) (fun i => (e i : E)) π ↔
      RelStable (F := F') (fun i => (e' i : E')) π) :
    galPermGroup q E e = galPermGroup q' E' e' := by
  ext π
  rw [mem_galPermGroup_iff_rel, mem_galPermGroup_iff_rel, h]

end Relations

section Transport

variable {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E'] [Algebra F E] [Algebra F' E']
  {ι : Type*}

/-- Relations are preserved by an isomorphism `ψ : F ≃ F'` of base fields and an injective map
`j : E → E'` compatible with it. -/
theorem relStable_map_iff (ψ : F ≃+* F') (j : E →+* E')
    (hj : ∀ a : F, j (algebraMap F E a) = algebraMap F' E' (ψ a)) (v : ι → E)
    (π : Equiv.Perm ι) :
    RelStable (F := F) v π ↔ RelStable (F := F') (fun i => j (v i)) π := by
  have key : ∀ (w : ι → E) (P : MvPolynomial ι F'),
      MvPolynomial.aeval (fun i => j (w i)) P =
        j (MvPolynomial.aeval w (MvPolynomial.map (ψ.symm : F' →+* F) P)) := by
    intro w P
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      MvPolynomial.eval₂_comp_left]
    congr 1
    ext a
    simp [hj]
  have key' : ∀ (w : ι → E) (P : MvPolynomial ι F),
      j (MvPolynomial.aeval w P) =
        MvPolynomial.aeval (fun i => j (w i)) (MvPolynomial.map (ψ : F →+* F') P) := by
    intro w P
    rw [key, MvPolynomial.map_map]
    simp
  have hjinj : Function.Injective j := j.injective
  constructor
  · intro h P hP
    rw [key] at hP ⊢
    rw [← map_zero j] at hP ⊢
    exact congrArg j (h _ (hjinj hP))
  · intro h P hP
    apply hjinj
    rw [map_zero, key' (fun i => v (π i))]
    apply h
    rw [← key', hP, map_zero]

/-- **Transport of labelled Galois groups** along an isomorphism of base fields and an injective
map of root fields. -/
theorem galPermGroup_eq_of_map (ψ : F ≃+* F') (j : E →+* E')
    (hj : ∀ a : F, j (algebraMap F E a) = algebraMap F' E' (ψ a)) (q : F[X]) (q' : F'[X])
    [Fact ((q.map (algebraMap F E)).Splits)] [Fact ((q'.map (algebraMap F' E')).Splits)]
    (e : ι ≃ q.rootSet E) (e' : ι ≃ q'.rootSet E') (he : ∀ i, (e' i : E') = j (e i)) :
    galPermGroup q E e = galPermGroup q' E' e' := by
  apply galPermGroup_eq_of_rel
  intro π
  rw [relStable_map_iff ψ j hj]
  simp_rw [he]

end Transport

end GaloisGroups

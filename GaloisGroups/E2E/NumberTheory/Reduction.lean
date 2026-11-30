import GaloisGroups.E2E.NumberTheory.FrobCycle

/-!
# Reduction of roots modulo a prime not dividing the discriminant

Paper references: §2.1 (the `p`-adic setting "as soon as `p` does not divide the discriminant of
the relevant resolvent", B.9), Proposition 4.9 ("reduction modulo `𝔓` is a bijection … that
carries `C_*` to `C_p`, since the resolvent values remain distinct modulo `p`", D.22),
Theorem C2 (`q ∤ disc f`).

## Main results

* `separable_map_of_discr`: if `φ (disc f) ≠ 0` for a monic `f` and a ring map `φ` to a field,
  then `f.map φ` is separable.
* `nodup_map_mk_of_discr`: if `disc f ∉ Q ∩ R` and all roots of the monic `f` lie in the domain
  `S`, then the roots stay distinct modulo `Q`.
* `aeval_mk_eq_zero_iff_of_dvd`: for a monic factor `h ∣ f`, a root `a` of `f` is a root of `h`
  exactly when `a mod Q` is a root of `h mod Q` (the structure `C_*` defined by factors of a
  resolvent is carried to `C_p`).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

section Discr

variable {R K : Type*} [CommRing R] [Field K]

/-- A monic polynomial whose discriminant does not vanish under `φ : R →+* K` stays separable
under `φ`. -/
theorem separable_map_of_discr {f : R[X]} (hf : f.Monic) (φ : R →+* K) (hd : φ f.discr ≠ 0) :
    (f.map φ).Separable := by
  set g := f.map φ with hg
  have hgm : g.Monic := hf.map φ
  have hdeg : g.natDegree = f.natDegree := hf.natDegree_map φ
  rcases Nat.eq_zero_or_pos f.natDegree with h0 | hpos
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hgm (by rw [hdeg, h0])]
    exact separable_one
  have hfdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hpos
  have hres : resultant f (derivative f) f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr :=
    resultant_deriv hfdeg
  have hmap : resultant g (derivative g) f.natDegree (f.natDegree - 1) =
      φ (resultant f (derivative f) f.natDegree (f.natDegree - 1)) := by
    rw [hg, derivative_map, resultant_map_map]
  have hne : resultant g (derivative g) f.natDegree (f.natDegree - 1) ≠ 0 := by
    rw [hmap, hres, hf.leadingCoeff, mul_one, map_mul, map_pow, map_neg, map_one]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) hd
  have hdd : (derivative g).natDegree ≤ f.natDegree - 1 := by
    rw [← hdeg]; exact natDegree_derivative_le g
  have hcoeff : g.coeff f.natDegree = 1 := by
    rw [← hdeg]; exact hgm.coeff_natDegree
  have hdef : resultant g (derivative g) f.natDegree (f.natDegree - 1) =
      resultant g (derivative g) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdd
    rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, hcoeff, one_pow, one_mul, hdeg]
  rw [hdef] at hne
  have := (not_congr resultant_eq_zero_iff).1 hne
  push Not at this
  exact this (Or.inl hgm.ne_zero)

/-- Conversely, if `f.map φ` is separable for a monic `f`, the discriminant of `f` survives `φ`. -/
theorem discr_map_ne_zero_of_separable {f : R[X]} (hf : f.Monic) (φ : R →+* K)
    (hsep : (f.map φ).Separable) (hpos : 0 < f.natDegree) : φ f.discr ≠ 0 := by
  set g := f.map φ with hg
  have hgm : g.Monic := hf.map φ
  have hdeg : g.natDegree = f.natDegree := hf.natDegree_map φ
  have hfdeg : 0 < f.degree := natDegree_pos_iff_degree_pos.1 hpos
  have hres : resultant f (derivative f) f.natDegree (f.natDegree - 1) =
      (-1) ^ (f.natDegree * (f.natDegree - 1) / 2) * f.leadingCoeff * f.discr :=
    resultant_deriv hfdeg
  have hmap : resultant g (derivative g) f.natDegree (f.natDegree - 1) =
      φ (resultant f (derivative f) f.natDegree (f.natDegree - 1)) := by
    rw [hg, derivative_map, resultant_map_map]
  have hdd : (derivative g).natDegree ≤ f.natDegree - 1 := by
    rw [← hdeg]; exact natDegree_derivative_le g
  have hcoeff : g.coeff f.natDegree = 1 := by
    rw [← hdeg]; exact hgm.coeff_natDegree
  have hdef : resultant g (derivative g) f.natDegree (f.natDegree - 1) =
      resultant g (derivative g) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hdd
    rw [hk, resultant_add_right_deg _ _ _ _ k le_rfl, hcoeff, one_pow, one_mul, hdeg]
  have hne : resultant g (derivative g) ≠ 0 := by
    rw [Ne, resultant_eq_zero_iff]
    push Not
    exact fun _ => hsep
  intro h0
  apply hne
  rw [← hdef, hmap, hres, hf.leadingCoeff, mul_one, map_mul, h0, mul_zero]

end Discr

section Nodup

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]

/-- If all roots of the monic `f` lie in `S` and `f` becomes separable under `ψ ∘ (R → S)` for a
ring map `ψ` from `S` to a domain, then the images of the roots under `ψ` are distinct. -/
theorem nodup_aroots_map_of_separable {T : Type*} [CommRing T] [IsDomain T] {f : R[X]}
    (hf : f.Monic) (hsplit : Multiset.card (f.aroots S) = f.natDegree) (ψ : S →+* T)
    (hsep : (f.map (ψ.comp (algebraMap R S))).Separable) :
    ((f.aroots S).map ψ).Nodup := by
  have hprod : f.map (algebraMap R S) = ((f.aroots S).map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf.map _)
      (by rw [hf.natDegree_map]; exact hsplit)).symm
  have hmap : f.map (ψ.comp (algebraMap R S)) = (((f.aroots S).map ψ).map fun a => X - C a).prod := by
    rw [← Polynomial.map_map, hprod, Polynomial.map_multiset_prod, Multiset.map_map,
      Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro a _
    simp
  have := nodup_roots hsep
  rwa [hmap, roots_multiset_prod_X_sub_C] at this

/-- **Reduction is injective on roots (D.22, B.9).** If `disc f ∉ Q ∩ R` and all roots of the
monic `f` lie in the domain `S`, then the roots of `f` stay distinct modulo the prime `Q`. -/
theorem nodup_map_mk_of_discr (Q : Ideal S) [Q.IsPrime] {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree) (hdisc : f.discr ∉ Q.under R) :
    ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup := by
  set K := FractionRing (S ⧸ Q)
  set ψ : S →+* K := (algebraMap (S ⧸ Q) K).comp (Ideal.Quotient.mk Q)
  have hsep : (f.map (ψ.comp (algebraMap R S))).Separable := by
    apply separable_map_of_discr hf
    intro h0
    apply hdisc
    rw [Ideal.mem_comap, ← Ideal.Quotient.eq_zero_iff_mem]
    have hinj : Function.Injective (algebraMap (S ⧸ Q) K) := IsFractionRing.injective _ _
    exact hinj (by simpa [ψ] using h0)
  have := nodup_aroots_map_of_separable hf hsplit ψ hsep
  rw [show ⇑ψ = ⇑(algebraMap (S ⧸ Q) K) ∘ ⇑(Ideal.Quotient.mk Q) from rfl, ← Multiset.map_map] at this
  exact Multiset.Nodup.of_map _ this

/-- The roots of `f` modulo `ψ`, when all roots of the monic `f` lie in `S`. -/
theorem roots_map_comp_eq {T : Type*} [CommRing T] [IsDomain T] {f : R[X]}
    (hf : f.Monic) (hsplit : Multiset.card (f.aroots S) = f.natDegree) (ψ : S →+* T) :
    (f.map (ψ.comp (algebraMap R S))).roots = (f.aroots S).map ψ := by
  have hprod : f.map (algebraMap R S) = ((f.aroots S).map fun a => X - C a).prod :=
    (prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hf.map _)
      (by rw [hf.natDegree_map]; exact hsplit)).symm
  rw [← Polynomial.map_map, hprod, Polynomial.map_multiset_prod, Multiset.map_map,
    show ((Polynomial.map ψ) ∘ fun a => X - C a) = fun a => X - C (ψ a) by
      funext a; simp,
    show (fun a => X - C (ψ a)) = (fun b => X - C b) ∘ ψ from rfl, ← Multiset.map_map,
    roots_multiset_prod_X_sub_C]

/-- **The structure defined by a factor is preserved (D.22, B.9).** Let all roots of the monic
`f` lie in `S` and stay distinct modulo `Q`, and let `h ∣ f`. A root `a` of `f` is a root of `h`
exactly when `a mod Q` is a root of `h mod Q`. With `f` a resolvent and `h` the product of its
factors defining `C_*`, this says that reduction carries `C_*` to `C_p`. -/
theorem aeval_mk_eq_zero_iff_of_dvd (Q : Ideal S) [Q.IsPrime] {f h : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup) (hdvd : h ∣ f)
    {a : S} (ha : a ∈ f.aroots S) :
    aeval (Ideal.Quotient.mk Q a) h = 0 ↔ aeval a h = 0 := by
  classical
  have hmk : ∀ p : R[X], aeval (Ideal.Quotient.mk Q a) p = Ideal.Quotient.mk Q (aeval a p) :=
    fun p => Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ R Q) a p
  refine ⟨fun h0 => ?_, fun h0 => by rw [hmk, h0, map_zero]⟩
  obtain ⟨h', rfl⟩ := hdvd
  by_contra hne
  have ha0 : aeval a (h * h') = 0 := (mem_aroots'.1 ha).2
  rw [map_mul] at ha0
  have h'0 : aeval a h' = 0 := (mul_eq_zero.1 ha0).resolve_left hne
  set φ : R →+* S ⧸ Q := (Ideal.Quotient.mk Q).comp (algebraMap R S)
  have hF : ((h * h').map φ) ≠ 0 := (hf.map φ).ne_zero
  have hroot : ∀ p : R[X], aeval (Ideal.Quotient.mk Q a) p = 0 → (p.map φ).IsRoot
      (Ideal.Quotient.mk Q a) := by
    intro p hp
    rw [IsRoot, ← eval₂_eq_eval_map, ← hp, aeval_def]
    rfl
  rw [Polynomial.map_mul] at hF
  have h1 := (rootMultiplicity_pos (left_ne_zero_of_mul hF)).2 (hroot h h0)
  have h2 := (rootMultiplicity_pos (right_ne_zero_of_mul hF)).2
    (hroot h' (by rw [hmk, h'0, map_zero]))
  have hmul := rootMultiplicity_mul (x := Ideal.Quotient.mk Q a) hF
  have hcount : ((h * h').map φ).roots.count (Ideal.Quotient.mk Q a) ≤ 1 := by
    rw [roots_map_comp_eq hf hsplit]
    exact Multiset.nodup_iff_count_le_one.1 hnodup _
  rw [count_roots, Polynomial.map_mul, hmul] at hcount
  omega

end Nodup

end GaloisGroups.E2E.NumberTheory

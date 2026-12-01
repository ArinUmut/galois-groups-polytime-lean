import GaloisGroups.E2E.OuterSubs.ResidueEval
import GaloisGroups.E2E.NumberTheory.Reduction
import GaloisGroups.E2E.NumberTheory.FrobLab

/-!
# Transport of the factor test to the residue field

For `f : ℤ[X]`, a prime `p`, `m` with `m mod p` monic irreducible, residue roots `R`,
`φ : ℤ[roots] →+* 𝔽_p[x]/(m)` and residue labels `ℓ'` (`ResidueCompatible ℓ' φ ρ`), this file proves
that the parametrised test `h(θ_x) = 0` of a tuple value `θ_x = Σ_i c^i R_{x i}` in `𝔽_p[x]/(m)` is
equivalent to the vanishing of the complex tuple value `exprVal ℓ' (tupleExpr c x)` at `h`:

* `phi_aeval_mv`: `φ (aeval (rootElt ∘ ℓ') E) = aeval ρ E` for multivariate expressions `E`;
* `phi_aeval_int`: `φ (aeval z h) = aeval (φ z) (h mod p)` for `z ∈ ℤ[roots]`, `h ∈ ℤ[X]`;
* `sem_tupleValModT_eq_phi`: `sem θ_x = φ (aeval (rootElt ∘ ℓ') (tupleExpr c x))`;
* `eqMod_evalModC_iff_complex`: for a factor `h ∣ Rc` of the tuple resolvent `Rc` with `p ∤ disc Rc`
  and the tuple value of `x` a root of `Rc`, `h(θ_x) = 0` in `𝔽_p[x]/(m)` iff `h` vanishes at the
  complex value `exprVal ℓ' (tupleExpr c x)`.

The last point is the reduction lemma `aeval_mk_eq_zero_iff_of_dvd` applied to the prime `ker φ` of
`ℤ[roots]` (D.22/B.9): the roots of `Rc` stay distinct modulo `p` because `p ∤ disc Rc`.
-/

open Polynomial

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.NumberTheory GaloisGroups.E2E.NumberTheoryProg

variable {f : ℤ[X]} {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}

/-! ### Multivariate and univariate transport -/

/-- The residue labels of the roots, as elements of `𝔽_p[x]/(m)`. -/
noncomputable def resRho (p : ℕ) (m : ℤ[X]) {n : ℕ} (R : List ℤ[X]) :
    Fin n → AdjoinRoot (mP p m) :=
  fun i => AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))

/-- **(M1)** Ring homomorphisms commute with the evaluation of multivariate integer expressions:
`φ (E(α_i)) = E(φ α_i)`. -/
theorem phi_aeval_mv {ℓ' : Labelling f} {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (resRho p m R))
    (E : MvPolynomial (Fin f.natDegree) ℤ) :
    φ (MvPolynomial.aeval (fun i => rootElt (ℓ' i)) E) =
      MvPolynomial.aeval (resRho p m R) E := by
  rw [ringHom_aeval_int φ (fun i => rootElt (ℓ' i)) E]
  exact congrArg (fun g => MvPolynomial.aeval g E) (funext fun i => hcomp i)

/-- **Univariate transport**: `φ (h(z)) = h(φ z) mod p`. -/
theorem phi_aeval_int (φ : rootRing f →+* AdjoinRoot (mP p m)) (z : rootRing f) (h : ℤ[X]) :
    φ (aeval z h) = aeval (φ z) (h.map (Int.castRingHom (ZMod p))) := by
  have h1 : φ.comp (algebraMap ℤ (rootRing f)) = algebraMap ℤ (AdjoinRoot (mP p m)) :=
    RingHom.ext_int _ _
  have h2 : (algebraMap (ZMod p) (AdjoinRoot (mP p m))).comp (Int.castRingHom (ZMod p)) =
      algebraMap ℤ (AdjoinRoot (mP p m)) := RingHom.ext_int _ _
  rw [aeval_def, aeval_def]
  rw [hom_eval₂, h1, eval₂_map, h2]

/-! ### The value in `𝔽_p[x]/(m)` of the tuple expression -/

/-- `aeval ρ` of a tuple expression is the corresponding linear combination of the residue roots. -/
theorem aeval_resRho_tupleExpr {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin f.natDegree) :
    MvPolynomial.aeval (resRho p m R) (tupleExpr c x) =
      ∑ i : Fin t, ((c : AdjoinRoot (mP p m)) ^ (i : ℕ)) * resRho p m R (x i) := by
  rw [tupleExpr]
  simp only [map_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finsupp.prod_single_index (by simp), pow_one]
  push_cast
  ring

/-- **The residue value of the tuple is the reduction of the root-ring value.** -/
theorem sem_tupleValModT_eq_phi {t : ℕ} (hm : (mP p m).Monic) {ℓ' : Labelling f}
    {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (resRho p m R))
    (c : ℕ) (x : Fin t ↪ Fin f.natDegree) (hlen : ∀ i, (x i : ℕ) < R.length) :
    sem p m (tupleValModT t f.natDegree p (modBE p m) c R x) =
      φ (MvPolynomial.aeval (fun i => rootElt (ℓ' i)) (tupleExpr c x)) := by
  rw [sem_tupleValModT hm t c R x hlen]
  have hρ : ∀ i : Fin f.natDegree,
      sem p m (NumberTheoryProg.coeffs (R.getD i 0)) = resRho p m R i := fun i => by
    rw [sem_coeffs]
    rfl
  simp only [hρ]
  rw [← aeval_resRho_tupleExpr]
  exact (phi_aeval_mv hcomp _).symm

/-! ### The complex value of the root-ring tuple -/

/-- The root-ring element `Σ_i c^i α_{x_i}` of the tuple, as an element of `rootRing f`. -/
noncomputable def tupleRoot (ℓ' : Labelling f) {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin f.natDegree) :
    rootRing f :=
  MvPolynomial.aeval (fun i => rootElt (ℓ' i)) (tupleExpr c x)

/-- The coercion of the root-ring tuple value is the complex tuple value. -/
theorem coe_tupleRoot {t : ℕ} (ℓ' : Labelling f) (c : ℕ) (x : Fin t ↪ Fin f.natDegree) :
    ((tupleRoot ℓ' c x : rootRing f) : ℂ) = exprVal ℓ' (tupleExpr c x) := by
  rw [tupleRoot, exprVal]
  have key := MvPolynomial.comp_aeval_apply (Subalgebra.val (rootRing f))
    (tupleExpr c x) (f := fun i => rootElt (ℓ' i))
  exact key.trans rfl

/-- **`p ∤ disc F` keeps `disc F` outside every prime containing `p`**, for any `ℤ`-algebra `S`
(generalisation of `GaloisGroups.E2E.NumberTheory.discr_not_mem_under` to a ring not tied to `F`). -/
theorem discr_not_mem_under_general {S : Type*} [CommRing S] [Algebra ℤ S] {F : ℤ[X]} {p : ℕ}
    (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ F.discr) (Q : Ideal S) [Q.IsPrime] (hpQ : (p : S) ∈ Q) :
    F.discr ∉ Q.under ℤ := by
  intro hmem
  obtain ⟨a, b, hab⟩ :=
    ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd).2 hd
  apply Ideal.IsPrime.ne_top' (I := Q)
  rw [Ideal.eq_top_iff_one]
  have h1 : algebraMap ℤ S (a * p + b * F.discr) ∈ Q := by
    rw [map_add, map_mul, map_mul]
    refine Q.add_mem (Q.mul_mem_left _ ?_) (Q.mul_mem_left _ hmem)
    simpa using hpQ
  rwa [hab, map_one] at h1

set_option maxHeartbeats 1000000 in
/-- **The factor test transports.** For a monic `Rc` whose roots lie in `ℤ[roots]` (all of them, counted
with multiplicity `Rc.natDegree`), a prime `p ∤ disc Rc`, a factor `h ∣ Rc`, and a tuple `x` whose
value is a root of `Rc`, the residue test `h(θ_x) = 0` in `𝔽_p[x]/(m)` is equivalent to the vanishing
of `h` at the complex tuple value `exprVal ℓ' (tupleExpr c x)`. -/
theorem eqMod_factor_iff_complex
    (hR : ResRootsOK f p m R) {ℓ' : Labelling f} {φ : rootRing f →+* AdjoinRoot (mP p m)}
    (hcomp : ResidueCompatible ℓ' φ (resRho p m R))
    {Rc : ℤ[X]} (hRm : Rc.Monic)
    (hsplit : (Rc.aroots (rootRing f)).card = Rc.natDegree)
    (hdisc : ¬ (p : ℤ) ∣ Rc.discr)
    {h : ℤ[X]} (hdvd : h ∣ Rc)
    {t : ℕ} (c : ℕ) (x : Fin t ↪ Fin f.natDegree)
    (hlen : ∀ i, (x i : ℕ) < R.length)
    (ha : tupleRoot ℓ' c x ∈ Rc.aroots (rootRing f)) :
    aeval (sem p m (tupleValModT t f.natDegree p (modBE p m) c R x))
        (h.map (Int.castRingHom (ZMod p))) = 0 ↔
      aeval (exprVal ℓ' (tupleExpr c x)) h = 0 := by
  haveI hIrr : Fact (Irreducible (mP p m)) := ⟨hR.2.1⟩
  have hQprime : (RingHom.ker φ).IsPrime := (ker_facts hR.2.1 φ).1
  have hpQ : (p : rootRing f) ∈ RingHom.ker φ := (ker_facts hR.2.1 φ).2
  haveI := hQprime
  -- (1) the residue value of the tuple is `φ a`
  have h1 : aeval (sem p m (tupleValModT t f.natDegree p (modBE p m) c R x))
      (h.map (Int.castRingHom (ZMod p))) = 0 ↔ φ (aeval (tupleRoot ℓ' c x) h) = 0 := by
    rw [sem_tupleValModT_eq_phi hR.1 hcomp c x hlen, phi_aeval_int]
    rfl
  -- (2) `φ (aeval a h) = 0` iff the class of `a` is a root
  have h2 : φ (aeval (tupleRoot ℓ' c x) h) = 0 ↔
      aeval (Ideal.Quotient.mk (RingHom.ker φ) (tupleRoot ℓ' c x)) h = 0 := by
    have e3 : aeval (Ideal.Quotient.mk (RingHom.ker φ) (tupleRoot ℓ' c x)) h =
        Ideal.Quotient.mk (RingHom.ker φ) (aeval (tupleRoot ℓ' c x) h) :=
      aeval_algHom_apply (Ideal.Quotient.mkₐ ℤ (RingHom.ker φ)) (tupleRoot ℓ' c x) h
    rw [e3, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker]
  -- (3) the reduction lemma at the prime `ker φ`
  have hnodup := nodup_map_mk_of_discr (RingHom.ker φ) hRm hsplit
    (discr_not_mem_under_general hp.out hdisc (RingHom.ker φ) hpQ)
  have h3 : aeval (Ideal.Quotient.mk (RingHom.ker φ) (tupleRoot ℓ' c x)) h = 0 ↔
      aeval (tupleRoot ℓ' c x) h = 0 :=
    aeval_mk_eq_zero_iff_of_dvd (RingHom.ker φ) hRm hsplit hnodup hdvd ha
  -- (4) the complex value of `a`
  have h4 : aeval (tupleRoot ℓ' c x) h = 0 ↔ aeval (exprVal ℓ' (tupleExpr c x)) h = 0 := by
    have e : ((aeval (tupleRoot ℓ' c x) h : rootRing f) : ℂ) =
        aeval ((tupleRoot ℓ' c x : rootRing f) : ℂ) h :=
      aeval_subalgebra_coe h (rootRing f) (tupleRoot ℓ' c x)
    rw [show ((tupleRoot ℓ' c x : rootRing f) : ℂ) = exprVal ℓ' (tupleExpr c x) from
      coe_tupleRoot ℓ' c x] at e
    constructor
    · intro h0
      rw [h0] at e
      simpa using e.symm
    · intro h0
      have h5 : ((aeval (tupleRoot ℓ' c x) h : rootRing f) : ℂ) = 0 := by rw [e, h0]
      exact Subtype.val_injective (by simpa using h5)
  exact h1.trans (h2.trans (h3.trans h4))

end GaloisGroups.E2E.OuterSubs

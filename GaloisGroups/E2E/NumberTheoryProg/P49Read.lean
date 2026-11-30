import GaloisGroups.E2E.NumberTheoryProg.P49Run

/-!
# Proposition 4.9: readings are conjugates of Frobenius elements (D.22, D.25)

* `galLabEquiv_relab`: changing the labels conjugates by `relab ℓ ℓ'`;
* `frobPerm_eq_galLab`: on residue labels `ℓ'` along `φ`, the computed permutation `R_i ↦ R_i^p` is the
  Frobenius element at `ker φ` (as a permutation of the labels `ℓ'`);
* **`reading_conj`** (D.22): a reading `F = ι_p φ_p ι_p⁻¹` equals `c (ι₀ π ι₀⁻¹) c⁻¹` with `c ∈ A`
  and `π` the Frobenius at a given prime `𝔓 ∋ p` (`relab`, `ModelOK`);
* **`twist_mem`** (D.25): at the chosen prime `p₀`, `F_{p₀}` lies in the group on the residue
  labels of every labelling compatible with `R`, and `ι_{p₀} ε ι₀⁻¹ ∈ A`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

variable {f : ℤ[X]}

theorem galLabEquiv_relab (ℓ ℓ' : Labelling f) (σ : (fQ f).Gal) :
    (galLabEquiv ℓ' σ : Perm (Fin f.natDegree)) =
      relab ℓ ℓ' * (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) * (relab ℓ ℓ')⁻¹ := by
  ext i
  apply congrArg Fin.val
  apply ℓ'.injective
  rw [galLabEquiv_apply]
  simp only [relab, Perm.mul_apply, Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [galLabEquiv_apply, Equiv.apply_symm_apply]

theorem getD_map_coeffs {R : List ℤ[X]} {i : ℕ} (hi : i < R.length) :
    (R.map coeffs).getD i [] = coeffs (R.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi), List.getElem_map,
    List.getD_eq_getElem _ _ hi]

/-- **The computed Frobenius permutation on residue labels.** -/
theorem frobPerm_eq_galLab {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]} {R : List ℤ[X]}
    (hR : ResRootsOK f p m R) (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f)
    (hcomp : ResidueCompatible ℓ' φ fun i =>
      AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p))))
    (σ : (fQ f).Gal) (hσ : ∀ α : (fQ f).rootSet ℂ, φ (rootElt (σ • α) - rootElt α ^ p) = 0) :
    frobPerm p m R = (galLabEquiv ℓ' σ : Perm (Fin f.natDegree)) := by
  obtain ⟨hm, -, hlen, hnd, -⟩ := hR
  have hsem : ∀ i : Fin f.natDegree, sem p m ((R.map coeffs).getD i []) = φ (rootElt (ℓ' i)) := by
    intro i
    rw [getD_map_coeffs (by rw [hlen]; exact i.2), sem_coeffs, hcomp i]
  apply frobPerm_eq hm R
  · intro i j hij
    simp only [hsem] at hij
    have hi : AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p))) =
        φ (rootElt (ℓ' i)) := (hcomp i).symm
    have hj : AdjoinRoot.mk (mP p m) ((R.getD j 0).map (Int.castRingHom (ZMod p))) =
        φ (rootElt (ℓ' j)) := (hcomp j).symm
    rw [← hi, ← hj] at hij
    have h1 : (R.map fun r => AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p))))[i.1]'
        (by rw [List.length_map, hlen]; exact i.2) =
        (R.map fun r => AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p))))[j.1]'
        (by rw [List.length_map, hlen]; exact j.2) := by
      simp only [List.getElem_map]
      rw [← List.getD_eq_getElem _ 0, ← List.getD_eq_getElem _ 0]
      exact hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).1 h1)
  · intro i
    rw [hsem, hsem, galLabEquiv_apply, ← map_pow]
    have := hσ (ℓ' i)
    rw [map_sub, sub_eq_zero] at this
    exact this

/-- `ker φ` for `φ` into `𝔽_p[x]/(m)` is a prime containing `p`. -/
theorem ker_facts {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]} (hirr : Irreducible (mP p m))
    (φ : rootRing f →+* AdjoinRoot (mP p m)) :
    (RingHom.ker φ).IsPrime ∧ (p : rootRing f) ∈ RingHom.ker φ := by
  haveI : Fact (Irreducible (mP p m)) := ⟨hirr⟩
  refine ⟨RingHom.ker_isPrime φ, ?_⟩
  rw [RingHom.mem_ker, map_natCast, ← map_natCast (algebraMap (ZMod p) (AdjoinRoot (mP p m))) p,
    ZMod.natCast_self, map_zero]

section Model

variable {ℓ : Labelling f} {A : Subgroup (Perm (Fin f.natDegree))} {ι₀ : Perm (Fin f.natDegree)}
  {co : ℕ → ℤ[X] → List ℤ[X] → Option (Perm (Fin f.natDegree))}

/-- **A reading is an `A`-conjugate of a Frobenius element (D.22).** -/
theorem reading_conj (hf : f.Monic)
    (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr → ∀ m R, ResRootsOK f p m R →
      ∃ ιp, co p m R = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ A)
    {p : ℕ} [hp : Fact p.Prime] (hd : ¬ (p : ℤ) ∣ f.discr) {m : ℤ[X]} {R : List ℤ[X]}
    (hR : ResRootsOK f p m R) {ι : Perm (Fin f.natDegree)} (hι : co p m R = some ι)
    (𝔓 : Ideal (rootRing f)) [𝔓.IsPrime] (hp𝔓 : (p : rootRing f) ∈ 𝔓) (σ : (fQ f).Gal)
    (hσ : ∀ α : (fQ f).rootSet ℂ, rootElt (σ • α) - rootElt α ^ p ∈ 𝔓) :
    ∃ c ∈ A, ι * frobPerm p m R * ι⁻¹ =
      c * (ι₀ * (galLabEquiv ℓ σ : Perm (Fin f.natDegree)) * ι₀⁻¹) * c⁻¹ := by
  haveI := isMaximal_quot hf 𝔓 hp𝔓
  haveI : CharP (rootRing f ⧸ 𝔓) p := charP_quot 𝔓 hp𝔓
  letI : Algebra (ZMod p) (rootRing f ⧸ 𝔓) := (ZMod.castHom (dvd_refl p) _).toAlgebra
  obtain ⟨φ, ℓ', hφ𝔓, hcomp⟩ := exists_compat hf ℓ hd 𝔓 hp𝔓 hR
  obtain ⟨ιp, hιp, hA⟩ := hco p hd m R hR
  rw [hι] at hιp
  obtain rfl := Option.some.inj hιp
  have hc := hA φ ℓ' hcomp
  have hF := frobPerm_eq_galLab hR φ ℓ' hcomp σ fun α => hφ𝔓 _ (hσ α)
  refine ⟨ι * relab ℓ ℓ' * ι₀⁻¹, hc, ?_⟩
  rw [hF, galLabEquiv_relab ℓ ℓ' σ]
  group

/-- **The twist (D.25).** -/
theorem twist_mem (hf : f.Monic) (hco : ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ f.discr →
      ∀ m R, ResRootsOK f p m R → ∃ ιp, co p m R = some ιp ∧
        ∀ (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f),
          ResidueCompatible ℓ' φ (fun i =>
            AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) →
          ιp * relab ℓ ℓ' * ι₀⁻¹ ∈ A)
    {p : ℕ} [hp : Fact p.Prime] (hd : ¬ (p : ℤ) ∣ f.discr) {m : ℤ[X]} {R : List ℤ[X]}
    (hR : ResRootsOK f p m R) {ι : Perm (Fin f.natDegree)} (hι : co p m R = some ι)
    (φ : rootRing f →+* AdjoinRoot (mP p m)) (ℓ' : Labelling f)
    (hcomp : ResidueCompatible ℓ' φ fun i =>
      AdjoinRoot.mk (mP p m) ((R.getD i 0).map (Int.castRingHom (ZMod p)))) :
    ι * relab ℓ ℓ' * ι₀⁻¹ ∈ A ∧ ι * frobPerm p m R * ι⁻¹ ∈ conjSub ι (GalLab f ℓ') := by
  obtain ⟨ιp, hιp, hA⟩ := hco p hd m R hR
  rw [hι] at hιp
  obtain rfl := Option.some.inj hιp
  refine ⟨hA φ ℓ' hcomp, ?_⟩
  obtain ⟨hprime, hpker⟩ := ker_facts hR.2.1 φ
  haveI := hprime
  obtain ⟨σ, hσ⟩ := exists_frob_at hf hd (RingHom.ker φ) hpker
  rw [frobPerm_eq_galLab hR φ ℓ' hcomp σ fun α => RingHom.mem_ker.1 (hσ α), mem_conjSub]
  have : ι⁻¹ * (ι * (galLabEquiv ℓ' σ : Perm (Fin f.natDegree)) * ι⁻¹) * ι =
      (galLabEquiv ℓ' σ : Perm (Fin f.natDegree)) := by group
  rw [this]
  exact (galLabEquiv ℓ' σ).2

end Model

end GaloisGroups.E2E.NumberTheoryProg

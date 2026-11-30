import GaloisGroups.E2E.NumberTheoryProg.P49Prog

/-!
# Proposition 4.9: arithmetic in `𝔽_p[x]/(m)` and the Frobenius permutation

For `m` with `m mod p` monic of positive degree, `sem p m l = (Σ l_i x^i mod p) ∈ 𝔽_p[x]/(m)`:

* `sem_remLE`, `sem_mulMod`, `sem_powMod`: reduction, products and powers are computed correctly;
* `eqMod_iff`: `eqMod p (modBE p m) a b = true ↔ sem a = sem b`;
* `frobPerm_eq`: if the residue roots `R_i` are distinct and `R_i^p` is a residue root for every `i`,
  then `frobPerm p m R` is the permutation `i ↦ j` with `R_j = R_i^p`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.Core

variable {p : ℕ} [hp : Fact p.Prime] {m : ℤ[X]}

/-- `m mod p`. -/
noncomputable abbrev mP (p : ℕ) (m : ℤ[X]) : (ZMod p)[X] := m.map (Int.castRingHom (ZMod p))

/-- The value of a coefficient list in `𝔽_p[x]/(m)`. -/
noncomputable def sem (p : ℕ) (m : ℤ[X]) (l : List ℤ) : AdjoinRoot (mP p m) :=
  AdjoinRoot.mk (mP p m) ((toPoly l).map (Int.castRingHom (ZMod p)))

theorem sem_coeffs (r : ℤ[X]) : sem p m (coeffs r) =
    AdjoinRoot.mk (mP p m) (r.map (Int.castRingHom (ZMod p))) := by
  rw [sem, toPoly_coeffs]

theorem tpBE_modBE (p : ℕ) (m : ℤ[X]) : tpBE p (modBE p m) = mP p m := by
  rw [modBE, tpBE_normBE, tpBE_reverse, toPoly_coeffs]

theorem modBE_cons (hm : (mP p m).Monic) : ∃ y ys, modBE p m = y :: ys ∧ (y : ZMod p) ≠ 0 := by
  rcases h : modBE p m with _ | ⟨y, ys⟩
  · have := tpBE_modBE p m
    rw [h, tpBE_nil] at this
    exact absurd this.symm hm.ne_zero
  · exact ⟨y, ys, rfl, head_ne_zero_normBE hp.out.pos h⟩

theorem length_modBE (hm : (mP p m).Monic) : (modBE p m).length = (mP p m).natDegree + 1 := by
  obtain ⟨y, ys, h, hy⟩ := modBE_cons hm
  have h1 := degree_tpBE_cons (p := p) y ys hy
  have h2 : (mP p m).degree = ys.length := by rw [← tpBE_modBE, h]; exact h1
  rw [degree_eq_natDegree hm.ne_zero] at h2
  have h3 : (mP p m).natDegree = ys.length := by exact_mod_cast h2
  rw [h, List.length_cons, h3]

theorem sem_remLE (hm : (mP p m).Monic) (l : List ℤ) :
    sem p m (remLE p (modBE p m) l) = sem p m l := by
  obtain ⟨y, ys, h, hy⟩ := modBE_cons hm
  obtain ⟨Q, hQ, -⟩ := remBE_spec (p := p) y ys hy l.length (normBE p l.reverse)
    ((length_normBE_le _).trans (by simp))
  unfold sem remLE
  rw [← tpBE_reverse, List.reverse_reverse, ← tpBE_reverse, h]
  have hy' : tpBE p (y :: ys) = mP p m := by rw [← h]; exact tpBE_modBE p m
  rw [tpBE_normBE, hy'] at hQ
  rw [hQ, map_add, map_mul, AdjoinRoot.mk_self, zero_mul, zero_add]

theorem length_remLE_lt (hm : (mP p m).Monic) (l : List ℤ) :
    (remLE p (modBE p m) l).length < (modBE p m).length := by
  obtain ⟨y, ys, h, hy⟩ := modBE_cons hm
  obtain ⟨Q, -, hlt⟩ := remBE_spec (p := p) y ys hy l.length (normBE p l.reverse)
    ((length_normBE_le _).trans (by simp))
  unfold remLE
  rw [List.length_reverse, h]
  exact hlt

theorem sem_mulMod (hm : (mP p m).Monic) (a b : List ℤ) :
    sem p m (mulMod p (modBE p m) a b) = sem p m a * sem p m b := by
  rw [mulMod, sem_remLE hm]
  unfold sem
  rw [toPoly_pmul, Polynomial.map_mul, map_mul]

theorem sem_one : sem p m [1] = 1 := by
  unfold sem; simp [toPoly]

theorem sem_powMod (hm : (mP p m).Monic) (a : List ℤ) :
    ∀ k : ℕ, sem p m (powMod p (modBE p m) a k) = sem p m a ^ k
  | 0 => by rw [powMod, sem_one, pow_zero]
  | k + 1 => by rw [powMod, sem_mulMod hm, sem_powMod hm a k, pow_succ]

theorem sem_psub (a b : List ℤ) : sem p m (psub a b) = sem p m a - sem p m b := by
  unfold sem
  rw [toPoly_psub, Polynomial.map_sub, map_sub]

theorem map_toPoly_eq_zero_iff (l : List ℤ) :
    (toPoly l).map (Int.castRingHom (ZMod p)) = 0 ↔ ∀ z ∈ l, (z : ZMod p) = 0 := by
  constructor
  · intro h z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have := congrArg (fun q => q.coeff i) h
    simp only [coeff_map, coeff_toPoly, coeff_zero] at this
    rw [List.getD_eq_getElem _ _ hi] at this
    simpa using this
  · intro h
    ext i
    rw [coeff_map, coeff_toPoly, coeff_zero]
    rcases Nat.lt_or_ge i l.length with hi | hi
    · rw [List.getD_eq_getElem _ _ hi]; simpa using h _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ hi]; simp

theorem eqMod_iff (hm : (mP p m).Monic) (a b : List ℤ) :
    eqMod p (modBE p m) a b = true ↔ sem p m a = sem p m b := by
  have hzero : ∀ z : ℤ, (z % (p : ℤ) == 0) = true ↔ (z : ZMod p) = 0 := fun z => by
    rw [beq_iff_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨Int.dvd_of_emod_eq_zero, Int.emod_eq_zero_of_dvd⟩
  rw [eqMod, List.all_eq_true]
  simp only [hzero]
  rw [← map_toPoly_eq_zero_iff, ← sub_eq_zero (a := sem p m a) (b := sem p m b), ← sem_psub,
    ← sem_remLE hm (psub a b)]
  set r := remLE p (modBE p m) (psub a b)
  constructor
  · intro h; unfold sem; rw [h, map_zero]
  · intro h
    unfold sem at h
    rw [AdjoinRoot.mk_eq_zero] at h
    by_contra hne
    have hdeg := natDegree_le_of_dvd h hne
    have hlt : r.length < (modBE p m).length := length_remLE_lt hm (psub a b)
    rw [length_modBE hm] at hlt
    have h2 : ((toPoly r).map (Int.castRingHom (ZMod p))).degree < (r.length : WithBot ℕ) := by
      rw [← tpBE_reverse]
      have := degree_tpBE_lt (p := p) r.reverse
      rwa [List.length_reverse] at this
    rw [degree_eq_natDegree hne] at h2
    have h3 : ((toPoly r).map (Int.castRingHom (ZMod p))).natDegree < r.length := by
      exact_mod_cast h2
    omega

/-! ### The Frobenius permutation -/

theorem frobFun_spec {n : ℕ} (hm : (mP p m).Monic) (R : List ℤ[X]) (i j : Fin n)
    (hj : sem p m ((R.map coeffs).getD j []) = sem p m ((R.map coeffs).getD i []) ^ p) :
    sem p m ((R.map coeffs).getD (frobFun p (modBE p m) (R.map coeffs) i) []) =
      sem p m ((R.map coeffs).getD i []) ^ p := by
  unfold frobFun
  rcases hf : (List.finRange n).find? (fun j : Fin n => eqMod p (modBE p m)
      ((R.map coeffs).getD j.1 []) (powMod p (modBE p m) ((R.map coeffs).getD i.1 []) p)) with _ | k
  · exfalso
    have := List.find?_eq_none.1 hf j (List.mem_finRange j)
    rw [eqMod_iff hm, sem_powMod hm] at this
    exact this hj
  · have := List.find?_some hf
    rw [eqMod_iff hm, sem_powMod hm] at this
    simpa using this

/-- **The computed Frobenius permutation.** -/
theorem frobPerm_eq {n : ℕ} (hm : (mP p m).Monic) (R : List ℤ[X])
    (hinj : Function.Injective fun i : Fin n => sem p m ((R.map coeffs).getD i []))
    (π : Perm (Fin n))
    (hπ : ∀ i, sem p m ((R.map coeffs).getD (π i) []) = sem p m ((R.map coeffs).getD i []) ^ p) :
    frobPerm p m R = π := by
  have hfun : ∀ i, frobFun p (modBE p m) (R.map coeffs) i = π i := fun i =>
    hinj ((frobFun_spec hm R i (π i) (hπ i)).trans (hπ i).symm)
  have hinjF : Function.Injective (frobFun (n := n) p (modBE p m) (R.map coeffs)) := by
    intro i j h
    rw [hfun, hfun] at h
    exact π.injective h
  ext i
  rw [frobPerm, Geometry.permOfFun_apply hinjF, hfun]

end GaloisGroups.E2E.NumberTheoryProg

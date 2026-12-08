import GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN.BoseMesner

/-!
# Shared Even-Characteristic Orthogonal `K_{SN}` Bridge: Computable Constructors
(`OuterShared.Orth2fKSN.Construct`)

This module constructs all `M_proj` bridge components computably in polynomial time from the
geometric input `Orth2fGeomInput` (`q, m₀, ε, ops, qMat, sReps`), eliminating the caller-supplied
`(ψ, B₁, W_θ, V_S, z₀)` oracle gap:

1. `buildPsi`: cyclotomic modulus `Φ_{p₀}` (`p₀ = smallestOddPrimeDiv (q + 1)`), with proved
   irreducibility and root-power linear independence over `ℚ`
   (`irreducible_cycPsi_append`, `exists_root_buildPsi`).
2. `buildAdjSInt`, `buildB1Block`, `buildVSBlock`: integer `Adj_S` matrices `A - r_S I` and
   `(A - s₂ I)(S I - J)` followed by `selectIndepRowDataInt` (`buildB1Block_srg_spec`,
   `buildVSBlock_srg_spec`).
3. `buildEThetaInt`, `buildWThetaBlock`: general `q = 2^f` Artin–Schreier / `μ_{q+1}` integer
   cyclotomic projector `E_θ^int` and basis selection `selectIndepRowDataCyc`.
4. `evalRingEntriesAtZ`, `findHyperbolicPairs`, `buildZ0Witness`: deterministic witness search
   certified by `matRankCyc`, proving `det M_proj(z₀) ≠ 0` at every root of `Φ_{p₀}`
   (`det_ne_zero_of_matRankCyc_eq`).
5. `orth2fKSNGeomBuildP`: full computable constructor with proved soundness
   (`orth2fKSNGeomBuildP_sound`) and uniform `PolyB` cost (`orth2fKSNGeomBuildP_cost`).
-/

set_option autoImplicit false

open scoped BigOperators
open Polynomial Matrix Equiv

namespace GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.Omega2fSLP
open GaloisGroups.E2E.Primitive.OuterShared

/-! ## 1. Cyclotomic Modulus `buildPsi` -/

section CyclotomicPsi

/-- Computable cyclotomic coefficient list `ψ = [1, ..., 1]` of length `p₀ - 1`, where
`p₀ = smallestOddPrimeDiv (q + 1)`. -/
def buildPsi (q : ℕ) : List ℤ :=
  cycPsi (smallestOddPrimeDiv (q + 1))

theorem buildPsi_length (q : ℕ) :
    (buildPsi q).length = smallestOddPrimeDiv (q + 1) - 1 := by
  simp [buildPsi]

theorem two_le_buildPsi_length {q : ℕ} (hq : 2 ≤ q) (hqeven : 2 ∣ q) :
    2 ≤ (buildPsi q).length := by
  have hp := three_le_smallestOddPrimeDiv_add_one hq hqeven
  rw [buildPsi_length]
  omega

private theorem coeff_toPolyQ (p : List ℚ) (k : ℕ) : (toPolyQ p).coeff k = p.getD k 0 := by
  induction p generalizing k with
  | nil => simp
  | cons a t ih =>
    cases k with
    | zero => simp [toPolyQ_cons]
    | succ k => simp [toPolyQ_cons, ih]

theorem toPolyQ_cycPsi_append_one (p₀ : ℕ) (_hp : 1 ≤ p₀) :
    toPolyQ ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)) =
      (monicPolyOfList (cycPsi p₀)).map (Int.castRingHom ℚ) := by
  ext k
  rw [coeff_toPolyQ, Polynomial.coeff_map, monicPolyOfList, cycPsi_length,
    Polynomial.coeff_add, Polynomial.coeff_X_pow, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  have hsum_int : (∑ x ∈ Finset.range (p₀ - 1),
      if k = x then (cycPsi p₀).getD x 0 else 0) =
      if k < p₀ - 1 then (1 : ℤ) else 0 := by
    have h1' : ∀ j ∈ Finset.range (p₀ - 1),
        (if k = j then (cycPsi p₀).getD j 0 else 0) =
          if k = j then (1 : ℤ) else 0 := fun j hj => by
      split_ifs with hkj
      · rw [cycPsi_getD (Finset.mem_range.1 hj)]
      · rfl
    rw [Finset.sum_congr rfl h1']
    by_cases hk : k < p₀ - 1
    · rw [Finset.sum_eq_single k]
      · simp [hk]
      · intro j _ hjk; simp [Ne.symm hjk]
      · intro hk'; exact absurd (Finset.mem_range.2 hk) hk'
    · rw [Finset.sum_eq_zero]
      · simp [hk]
      · intro j hj
        have : k ≠ j := fun h => hk (h ▸ Finset.mem_range.1 hj)
        simp [this]
  have hL : (((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)).getD k 0) =
      if k < p₀ - 1 then (1 : ℚ) else if k = p₀ - 1 then (1 : ℚ) else 0 := by
    by_cases hk1 : k < p₀ - 1
    · have hlen : k < ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)).length := by
        simp [cycPsi_length]; omega
      rw [List.getD_eq_getElem _ _ hlen, List.getElem_map,
        List.getElem_append_left (by rw [cycPsi_length]; exact hk1),
        show (cycPsi p₀)[k]'(by rw [cycPsi_length]; exact hk1) = 1 from by
          simp [cycPsi, List.getElem_replicate]]
      simp [hk1]
    · by_cases hk2 : k = p₀ - 1
      · have hlen : k < ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)).length := by
          simp [cycPsi_length]; omega
        rw [List.getD_eq_getElem _ _ hlen, List.getElem_map,
          List.getElem_append_right (by rw [cycPsi_length]; omega)]
        simp [cycPsi_length, hk2]
      · rw [List.getD, List.getElem?_eq_none (by simp [cycPsi_length]; omega)]
        simp [hk1, hk2]
  rw [hL, hsum_int]
  split_ifs with h1' h2' <;> first | (simp; done) | omega

theorem irreducible_toPolyQ_cycPsi {p₀ : ℕ} (hp : p₀.Prime) :
    Irreducible (toPolyQ ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ))) := by
  rw [toPolyQ_cycPsi_append_one p₀ hp.one_le]
  exact irreducible_cycPsi hp

theorem polyEvalC_cycPsi_eq_zero_iff {p₀ : ℕ} (hp : 1 ≤ p₀) (α : ℂ) :
    polyEvalC ((cycPsi p₀ ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0 ↔
      Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0 := by
  rw [← aeval_toPolyQ, toPolyQ_cycPsi_append_one p₀ hp]
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
  rfl

theorem linearIndependent_powers_of_aeval_cycPsi {p₀ : ℕ} (hp : p₀.Prime) {α : ℂ}
    (hα : Polynomial.aeval α (monicPolyOfList (cycPsi p₀)) = 0) :
    LinearIndependent ℚ (fun j : Fin (cycPsi p₀).length => α ^ j.1) := by
  have hirr : Irreducible (Polynomial.cyclotomic p₀ ℚ) := Polynomial.cyclotomic.irreducible_rat hp.pos
  have hcyc : Polynomial.aeval α (Polynomial.cyclotomic p₀ ℚ) = 0 := by
    rw [← Polynomial.map_cyclotomic_int, ← monicPolyOfList_cycPsi hp]
    rw [Polynomial.aeval_def, Polynomial.eval₂_map,
      show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    exact hα
  have hmin : minpoly ℚ α = Polynomial.cyclotomic p₀ ℚ :=
    (minpoly.eq_of_irreducible_of_monic hirr hcyc (Polynomial.cyclotomic.monic p₀ ℚ)).symm
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let P : ℚ[X] := ∑ k : Fin (cycPsi p₀).length, Polynomial.C (g k) * Polynomial.X ^ k.1
  have hP_aeval : Polynomial.aeval α P = 0 := by
    simp only [P, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
    simpa [Algebra.smul_def, mul_comm] using hg
  have hdvd : Polynomial.cyclotomic p₀ ℚ ∣ P := by
    rw [← hmin]
    exact minpoly.dvd ℚ α hP_aeval
  have hdeg_cyc : (Polynomial.cyclotomic p₀ ℚ).natDegree = p₀ - 1 := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
  have hP_zero : P = 0 := by
    by_contra hne
    have hle : p₀ - 1 ≤ P.natDegree := by
      rw [← hdeg_cyc]
      exact Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : P.natDegree < p₀ - 1 := by
      have hp2 : 2 ≤ p₀ := hp.two_le
      have hdeg_le : P.natDegree ≤ p₀ - 2 := by
        refine Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun k _ => ?_
        calc (Polynomial.C (g k) * Polynomial.X ^ k.1).natDegree
            ≤ (Polynomial.C (g k)).natDegree + (Polynomial.X ^ k.1).natDegree := Polynomial.natDegree_mul_le
          _ ≤ 0 + k.1 := Nat.add_le_add (by simp) (Polynomial.natDegree_X_pow_le k.1)
          _ ≤ p₀ - 2 := by
            have hk : k.1 < p₀ - 1 := cycPsi_length p₀ ▸ k.2
            omega
      omega
    omega
  have hcoeff := congrArg (fun Q : ℚ[X] => Q.coeff j.1) hP_zero
  rw [← Polynomial.lcoeff_apply, map_sum] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single j] at hcoeff
  · simpa using hcoeff
  · intro k _ hkj
    have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hkj.symm
    simp [hne]
  · intro hj'; exact absurd (Finset.mem_univ j) hj'

end CyclotomicPsi

/-! ## 2. `B₁` and `V_S` Integer Matrix Builders -/

section B1AndVSBuilders

/-- Integer `S × S` adjacency matrix `Adj_S` of the collinearity graph on `inp.sReps`. -/
def buildAdjSInt (inp : Orth2fGeomInput) : List (List ℤ) :=
  let sRepsFn : Fin inp.sReps.length → Fin (2 * inp.m₀) → Fin inp.q :=
    fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)
  (buildAdjS inp.ops inp.qMat sRepsFn).map (List.map fun b => if b then 1 else 0)

theorem buildAdjSInt_dims (inp : Orth2fGeomInput) :
    (buildAdjSInt inp).length = inp.sReps.length ∧
      ∀ r ∈ buildAdjSInt inp, r.length = inp.sReps.length := by
  simp only [buildAdjSInt, buildAdjS, List.length_map, List.length_finRange, true_and]
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨row, hrow, rfl⟩ := hr
  rw [List.mem_map] at hrow
  obtain ⟨_, _, rfl⟩ := hrow
  simp

/-- Integer matrix `A - r_S I` (`r_S = ε q^{m₀ - 1} - 1`), whose row space equals `U₁ = 1 ⊕ V₂`. -/
def buildB1RawMat (inp : Orth2fGeomInput) : List (List ℤ) :=
  let S := inp.sReps.length
  let A := buildAdjSInt inp
  let rS : ℤ := inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1
  (List.range S).map fun i =>
    (List.range S).map fun j =>
      ((A.getD i []).getD j 0) - if i = j then rS else 0

/-- Integer matrix `(A - s₂ I) * (S I - J)` (`s₂ = -ε q^{m₀ - 2} - 1`), whose row space equals `V_S`. -/
def buildVSRawMat (inp : Orth2fGeomInput) : List (List ℤ) :=
  let S := inp.sReps.length
  let A := buildAdjSInt inp
  let s2 : ℤ := -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1
  (List.range S).map fun i =>
    (List.range S).map fun j =>
      let rowA := A.getD i []
      let rowSum : ℤ := (List.range S).foldl (fun acc k => acc + rowA.getD k 0) 0
      (S : ℤ) * (rowA.getD j 0 - if i = j then s2 else 0) - (rowSum - s2)

/-- Computable integer basis block `B₁` for `U₁ = 1 ⊕ V₂`, built via `selectIndepRowDataInt`. -/
def buildB1Block (inp : Orth2fGeomInput) : List (List ℤ) :=
  selectIndepRowDataInt inp.sReps.length (buildB1RawMat inp)

/-- Computable integer basis block `V_S` for the singular eigenspace, built via `selectIndepRowDataInt`. -/
def buildVSBlock (inp : Orth2fGeomInput) : List (List ℤ) :=
  selectIndepRowDataInt inp.sReps.length (buildVSRawMat inp)

theorem buildB1RawMat_dims (inp : Orth2fGeomInput) :
    (buildB1RawMat inp).length = inp.sReps.length ∧
      ∀ r ∈ buildB1RawMat inp, r.length = inp.sReps.length := by
  simp only [buildB1RawMat, List.length_map, List.length_range, true_and]
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

theorem buildVSRawMat_dims (inp : Orth2fGeomInput) :
    (buildVSRawMat inp).length = inp.sReps.length ∧
      ∀ r ∈ buildVSRawMat inp, r.length = inp.sReps.length := by
  simp only [buildVSRawMat, List.length_map, List.length_range, true_and]
  intro r hr
  rw [List.mem_map] at hr
  obtain ⟨_, _, rfl⟩ := hr
  simp

private theorem list_foldl_range_sum (row : List ℤ) (n : ℕ) :
    (List.range n).foldl (fun acc k => acc + row.getD k 0) 0 =
      ∑ k : Fin n, row.getD k.1 0 := by
  have hgen : ∀ (m : ℕ) (init : ℤ),
      (List.range m).foldl (fun acc k => acc + row.getD k 0) init =
        init + ∑ k : Fin m, row.getD k.1 0 := by
    intro m
    induction m with
    | zero => intro init; simp
    | succ m ih =>
      intro init
      rw [List.range_succ, List.foldl_append, ih init]
      simp [Fin.sum_univ_castSucc]
      ring
  simpa using hgen n 0

theorem buildB1Block_srg_spec (inp : Orth2fGeomInput) (hm : 3 ≤ inp.m₀ ∨ (inp.m₀ = 2 ∧ inp.ε = 1))
    (hq : 2 ≤ inp.q) (hε : inp.ε = 1 ∨ inp.ε = -1)
    (hS_eq : (inp.sReps.length : ℤ) = orthSCard inp.m₀ inp.q inp.ε)
    (hS_pos : 0 < inp.sReps.length)
    (A : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ)
    (hA_eq : ∀ i j : Fin inp.sReps.length,
      A i j = (((buildAdjSInt inp).getD i.1 []).getD j.1 0 : ℂ))
    (hSymm : Aᵀ = A) (htr : A.trace = 0)
    (hreg : A * allOnesMat inp.sReps.length ℂ =
      ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) • allOnesMat inp.sReps.length ℂ)
    {μ : ℂ}
    (hsrg : (A - ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ) • 1) *
        (A - ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ) • 1) =
      μ • allOnesMat inp.sReps.length ℂ) :
    let B₁ := buildB1Block inp
    let VS := buildVSBlock inp
    let rS : ℂ := ((inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 : ℤ) : ℂ)
    let s2 : ℂ := ((-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 : ℤ) : ℂ)
    let J := allOnesMat inp.sReps.length ℂ
    let PS : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ :=
      (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • ((A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J))
    B₁.length = (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat ∧
      VS.length = (orthDS inp.m₀ inp.q inp.ε).toNat ∧
      LinearIndependent ℂ (fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
        ((B₁[i].getD j.1 0 : ℤ) : ℂ)) ∧
      Submodule.span ℂ (Set.range fun i : Fin B₁.length => fun j : Fin inp.sReps.length =>
        ((B₁[i].getD j.1 0 : ℤ) : ℂ)) = LinearMap.ker PS.toLin' ∧
      LinearIndependent ℂ (fun i : Fin VS.length => fun j : Fin inp.sReps.length =>
        ((VS[i].getD j.1 0 : ℤ) : ℂ)) ∧
      Submodule.span ℂ (Set.range fun i : Fin VS.length => fun j : Fin inp.sReps.length =>
        ((VS[i].getD j.1 0 : ℤ) : ℂ)) = LinearMap.range PS.toLin' := by
  intro B₁ VS rS s2 J PS
  have hk_ne := orth_srg_params inp.m₀ inp.q inp.ε hε hm hq
  obtain ⟨hrs_z, hkr_z, hks_z, hds_z, hsum_z⟩ := hk_ne
  have hrsC : rS ≠ s2 := by dsimp only [rS, s2]; exact_mod_cast hrs_z
  have hkrC : ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) ≠ rS := by
    dsimp only [rS]
    exact_mod_cast hkr_z
  have hksC : ((inp.q : ℂ) * (orthSCard (inp.m₀ - 1) inp.q inp.ε : ℂ)) ≠ s2 := by
    dsimp only [s2]
    exact_mod_cast hks_z
  obtain ⟨hsum1, _, hPSS, _, _, _, _, _, _, _, _, hPS_t, _, hPS_tr, _, _, hrange_Ar, hrange_PS⟩ :=
    srg_eigenspace_decomp hS_pos A hSymm htr hrsC hkrC hksC hreg hsrg
  have hPS_dim : (Module.finrank ℂ (LinearMap.range PS.toLin') : ℂ) = (orthDS inp.m₀ inp.q inp.ε : ℂ) := by
    rw [idem_finrank_eq_trace PS hPSS, hPS_tr]
    have hS0 : (rS - s2) ≠ 0 := sub_ne_zero.2 hrsC
    rw [div_eq_iff hS0]
    have hS_c : (inp.sReps.length : ℂ) = (orthSCard inp.m₀ inp.q inp.ε : ℂ) := by exact_mod_cast hS_eq
    rw [hS_c]
    dsimp only [rS, s2]
    exact_mod_cast hds_z
  have hPS_dim_nat : Module.finrank ℂ (LinearMap.range PS.toLin') = (orthDS inp.m₀ inp.q inp.ε).toNat := by
    have h1 : (Module.finrank ℂ (LinearMap.range PS.toLin') : ℤ) = orthDS inp.m₀ inp.q inp.ε :=
      Int.cast_injective hPS_dim
    omega
  have hker_dim : Module.finrank ℂ (LinearMap.ker PS.toLin') =
      (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat := by
    have hrk := LinearMap.finrank_range_add_finrank_ker PS.toLin'
    rw [Module.finrank_fin_fun] at hrk
    have h1 : ((inp.sReps.length : ℤ) - orthDS inp.m₀ inp.q inp.ε) =
        orthD0 inp.m₀ inp.q inp.ε + orthDS inp.m₀ inp.q inp.ε := by
      rw [hS_eq]; exact hsum_z
    have hd0_nn : 0 ≤ orthD0 inp.m₀ inp.q inp.ε := by
      have hm2 : 2 ≤ inp.m₀ := by omega
      have h1' := orthD0_ge_tr inp.m₀ inp.q inp.ε hε hm2 hq
      have h2' : 0 ≤ ((inp.q : ℤ) ^ (2 * inp.m₀ - 2) - 1) / ((inp.q : ℤ) + 1) :=
        Int.ediv_nonneg (by
          have : (1 : ℤ) ≤ (inp.q : ℤ) ^ (2 * inp.m₀ - 2) := one_le_pow₀ (by omega)
          omega) (by omega)
      linarith
    have hds_nn : 0 ≤ orthDS inp.m₀ inp.q inp.ε := by
      have : (Module.finrank ℂ (LinearMap.range PS.toLin') : ℤ) = orthDS inp.m₀ inp.q inp.ε :=
        Int.cast_injective hPS_dim
      omega
    omega
  have hB1_mat : (A - rS • 1)ᵀ = A - rS • 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hSymm]
  have hB1_entries : ∀ i j : Fin inp.sReps.length,
      (A - rS • 1) i j = (((buildB1RawMat inp).getD i.1 []).getD j.1 0 : ℂ) := fun i j => by
    have hi : i.1 < (buildB1RawMat inp).length := by simp [buildB1RawMat, i.2]
    rw [List.getD_eq_getElem _ _ hi]
    simp only [buildB1RawMat, List.getElem_map, List.getElem_range]
    have hj : j.1 < ((List.range inp.sReps.length).map fun j =>
        ((buildAdjSInt inp).getD i.1 []).getD j 0 -
          if i.1 = j then inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 1) - 1 else 0).length := by
      simp [j.2]
    rw [List.getD_eq_getElem _ _ hj, List.getElem_map, List.getElem_range]
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, hA_eq i j]
    push_cast
    by_cases hij : i.1 = j.1
    · simp only [Fin.ext_iff, hij, ite_true, rS]; push_cast; ring
    · simp only [Fin.ext_iff, hij, ite_false]; ring
  obtain ⟨hB1_len, hB1_lin, hB1_span⟩ := selectIndepRowDataInt_symm_spec inp.sReps.length
    (buildB1RawMat inp) (buildB1RawMat_dims inp).1 (buildB1RawMat_dims inp).2
    (A - rS • 1) hB1_mat hB1_entries
  rw [hrange_Ar] at hB1_len hB1_span
  rw [hker_dim] at hB1_len
  let MVS := (A - s2 • 1) * ((inp.sReps.length : ℂ) • 1 - J)
  have hVS_mat : MVSᵀ = MVS := by
    have hPS_eq : PS = (((rS - s2) * (inp.sReps.length : ℂ))⁻¹) • MVS := rfl
    have hscale : (rS - s2) * (inp.sReps.length : ℂ) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.2 hrsC) (Nat.cast_ne_zero.2 hS_pos.ne')
    have h1 := congrArg (fun M : Matrix (Fin inp.sReps.length) (Fin inp.sReps.length) ℂ =>
      ((rS - s2) * (inp.sReps.length : ℂ)) • M) hPS_t
    change (((rS - s2) * (inp.sReps.length : ℂ)) • (PSᵀ)) =
      ((rS - s2) * (inp.sReps.length : ℂ)) • PS at h1
    rw [hPS_eq, Matrix.transpose_smul, smul_smul, smul_smul, mul_inv_cancel₀ hscale,
      one_smul, one_smul] at h1
    exact h1
  have hVS_entries : ∀ i j : Fin inp.sReps.length,
      MVS i j = (((buildVSRawMat inp).getD i.1 []).getD j.1 0 : ℂ) := fun i j => by
    have hi : i.1 < (buildVSRawMat inp).length := by simp [buildVSRawMat, i.2]
    rw [List.getD_eq_getElem _ _ hi]
    simp only [buildVSRawMat, List.getElem_map, List.getElem_range]
    have hj : j.1 < ((List.range inp.sReps.length).map fun j =>
        (inp.sReps.length : ℤ) * (((buildAdjSInt inp).getD i.1 []).getD j 0 -
          if i.1 = j then -inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1 else 0) -
        ((List.range inp.sReps.length).foldl
          (fun acc k => acc + ((buildAdjSInt inp).getD i.1 []).getD k 0) 0 -
          (-inp.ε * (inp.q : ℤ) ^ (inp.m₀ - 2) - 1))).length := by
      simp [j.2]
    rw [List.getD_eq_getElem _ _ hj, List.getElem_map, List.getElem_range, list_foldl_range_sum]
    simp only [MVS, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, J, allOnesMat, Matrix.of_apply]
    have hsplit : (∑ x : Fin inp.sReps.length,
        (A i x - s2 * if i = x then 1 else 0) * ((↑inp.sReps.length * if x = j then 1 else 0) - 1)) =
        (inp.sReps.length : ℂ) * (A i j - if i = j then s2 else 0) -
          (∑ x : Fin inp.sReps.length, A i x - s2) := by
      have hterm1 : (∑ x : Fin inp.sReps.length,
          (A i x - s2 * if i = x then 1 else 0) * (↑inp.sReps.length * if x = j then 1 else 0)) =
          (inp.sReps.length : ℂ) * (A i j - if i = j then s2 else 0) := by
        rw [Finset.sum_eq_single j]
        · simp; ring
        · intro x _ hxj; simp [hxj]
        · intro hj'; exact absurd (Finset.mem_univ j) hj'
      have hterm2 : (∑ x : Fin inp.sReps.length, (A i x - s2 * if i = x then 1 else 0)) =
          (∑ x : Fin inp.sReps.length, A i x) - s2 := by
        rw [Finset.sum_sub_distrib]
        congr 1
        simp [Finset.sum_ite_eq]
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, hterm1, hterm2]
      ring
    rw [hsplit]
    push_cast
    simp_rw [hA_eq]
    by_cases hij : i.1 = j.1
    · simp only [Fin.ext_iff, hij, ite_true, s2]
      push_cast; ring
    · simp only [Fin.ext_iff, hij, ite_false, s2]
      push_cast; ring
  obtain ⟨hVS_len, hVS_lin, hVS_span⟩ := selectIndepRowDataInt_symm_spec inp.sReps.length
    (buildVSRawMat inp) (buildVSRawMat_dims inp).1 (buildVSRawMat_dims inp).2
    MVS hVS_mat hVS_entries
  rw [hrange_PS] at hVS_len hVS_span
  rw [hPS_dim_nat] at hVS_len
  exact ⟨hB1_len, hVS_len, hB1_lin, hB1_span, hVS_lin, hVS_span⟩

end B1AndVSBuilders

/-! ## 3. `E_θ^int` and `W_θ` Builders -/

section EThetaAndWThetaBuilders

/-- Zero vector of length `r` in `ℤ^r`. -/
def cycZero (r : ℕ) : List ℤ := List.replicate r 0

/-- Unit vector `[1, 0, ..., 0]` of length `r` in `ℤ^r`. -/
def cycOne (r : ℕ) : List ℤ := if r = 0 then [] else 1 :: List.replicate (r - 1) 0

/-- Scalar multiple in `ℤ^r`. -/
def cycScale (c : ℤ) (v : List ℤ) : List ℤ := v.map (c * ·)

/-- Vector sum in `ℤ^r`. -/
def cycAdd (u v : List ℤ) : List ℤ := List.zipWith (· + ·) u v

/-- Pad or truncate an integer polynomial coefficient list to exact length `r`. -/
def padPoly (r : ℕ) (p : List ℤ) : List ℤ := (List.range r).map fun k => p.getD k 0

/-- Find an index `m` (`1 ≤ m < tbl.length`) whose `μ_{q+1}` element has second coordinate `k`,
corresponding to `k = ζ_m + ζ_m⁻¹`. -/
def findThetaIdx? {q : ℕ} (ops : F2qOps q) (tbl : List (Fin q × Fin q)) (k : Fin q) : Option ℕ :=
  (List.range (tbl.length - 1)).findSome? fun idx =>
    let m := idx + 1
    if (tbl.getD m (ops.zero, ops.zero)).2 == k then some m else none

/-- Entry `(u, v)` of the integer cyclotomic projector `E_θ^int`. -/
def buildEThetaEntry {n q : ℕ} (ops : F2qOps q) (p₀ : ℕ) (tbl : List (Fin q × Fin q))
    (dθ ε : ℤ) (qMat : Fin n → Fin n → Fin q) (u v : Fin n → Fin q) (eqIdx : Bool) : List ℤ :=
  let r := p₀ - 1
  if eqIdx then cycScale dθ (cycOne r)
  else
    let k := evalPolarF2q ops qMat u v
    if k == ops.zero then cycScale (-ε) (cycOne r)
    else match findThetaIdx? ops tbl k with
      | some m => cycScale (-ε) (cycAdd (cycPowVec p₀ m) (cycPowVec p₀ (q + 1 - m)))
      | none => cycZero r

/-- Build the `N₁ × N₁` integer cyclotomic matrix `E_θ^int` over `ℤ[T]/(Φ_{p₀})`. -/
def buildEThetaInt (inp : Orth2fGeomInput) : Option (List (List (List ℤ))) :=
  let p₀ := smallestOddPrimeDiv (inp.q + 1)
  match findIrredC0 inp.ops with
  | none => none
  | some c₀ =>
    match findMuGenerator inp.ops c₀ with
    | none => none
    | some g =>
      let n1Vecs := enumN1Vecs inp.ops inp.qMat
      let tbl := buildThetaTable inp.ops c₀ g (inp.q + 1)
      let dθ : ℤ := (inp.q : ℤ) ^ (inp.m₀ - 1) - inp.ε
      let idxs := List.finRange n1Vecs.length
      some <| idxs.map fun i => idxs.map fun j =>
        buildEThetaEntry inp.ops p₀ tbl dθ inp.ε inp.qMat
          (n1Vecs.getD i.1 (fun _ => inp.ops.zero))
          (n1Vecs.getD j.1 (fun _ => inp.ops.zero))
          (i == j)

/-- Computable cyclotomic basis block `W_θ` selected from `E_θ^int` via `selectIndepRowDataCyc`. -/
def buildWThetaBlock (inp : Orth2fGeomInput) : Option (List (List (List ℤ))) :=
  let p₀ := smallestOddPrimeDiv (inp.q + 1)
  match buildEThetaInt inp with
  | none => none
  | some E =>
    let sel := selectIndepRowDataCyc (cycPsi p₀ ++ [1]) E.length E
    some <| sel.map (List.map (padPoly (p₀ - 1)))

theorem cycZero_length (r : ℕ) : (cycZero r).length = r := by simp [cycZero]
theorem cycOne_length (r : ℕ) : (cycOne r).length = r := by
  unfold cycOne; split_ifs with h <;> simp [h]; omega
theorem padPoly_length (r : ℕ) (p : List ℤ) : (padPoly r p).length = r := by simp [padPoly]

end EThetaAndWThetaBuilders

/-! ## 4. Ring-Entry Evaluator, Hyperbolic Decomposition, and Witness Search `z₀` -/

section WitnessSearch

/-- Evaluate one `mProjKSNRingEntries` polynomial entry (`List (ℤ × List (ℤ × Fin S))`) at `z : List ℤ`. -/
def evalRingEntryAtZ {S : ℕ} (e : List (ℤ × List (ℤ × Fin S))) (z : List ℤ) : List ℤ :=
  e.map fun (c, terms) => c + (terms.map fun (a, s) => a * z.getD s.1 0).sum

/-- Evaluate the entire `D × D` ring-entry matrix at `z : List ℤ`. -/
def evalRingEntriesAtZ {S : ℕ} (entries : List (List (List (ℤ × List (ℤ × Fin S)))))
    (z : List ℤ) : List (List (List ℤ)) :=
  entries.map (List.map fun e => evalRingEntryAtZ e z)

theorem evalRingEntriesAtZ_dims {S : ℕ} (entries : List (List (List (ℤ × List (ℤ × Fin S)))))
    (z : List ℤ) :
    (evalRingEntriesAtZ entries z).length = entries.length ∧
      ∀ i, ((evalRingEntriesAtZ entries z).getD i []).length = (entries.getD i []).length := by
  refine ⟨by simp [evalRingEntriesAtZ], fun i => ?_⟩
  by_cases hi : i < entries.length
  · have hi' : i < (evalRingEntriesAtZ entries z).length := by simpa [evalRingEntriesAtZ] using hi
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
    simp [evalRingEntriesAtZ]
  · rw [evalRingEntriesAtZ, List.getD, List.getD, List.getElem?_map,
      List.getElem?_eq_none (not_lt.1 hi)]
    simp

private theorem polyEvalC_eq_sum_fin (p : List ℚ) (α : ℂ) :
    polyEvalC p α = ∑ m : Fin p.length, (p[m] : ℂ) * α ^ m.1 := by
  induction p with
  | nil => simp [polyEvalC]
  | cons a t ih =>
    simp only [polyEvalC_cons, List.length_cons, Fin.sum_univ_succ, Fin.getElem_fin,
      Fin.val_zero, pow_zero, mul_one, Fin.val_succ, ih, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [List.getElem_cons_succ, pow_succ]
    ring

private theorem evalRingEntryAtZ_polyEvalC {r S : ℕ} (e : List (ℤ × List (ℤ × Fin S)))
    (hlen : e.length = r) (z : List ℤ) (α : ℂ) :
    polyEvalC ((evalRingEntryAtZ e z).map fun k : ℤ => (k : ℚ)) α =
      ∑ m : Fin r,
        evalLinearForm (e.getD m.1 (0, [])) (fun s : Fin S => (z.getD s.1 0 : ℂ)) * α ^ m.1 := by
  rw [polyEvalC_eq_sum_fin]
  have hlen' : ((evalRingEntryAtZ e z).map fun k : ℤ => (k : ℚ)).length = r := by
    simpa [evalRingEntryAtZ] using hlen
  refine Finset.sum_bij (s := Finset.univ) (t := Finset.univ)
    (fun m _ => ⟨m.1, hlen' ▸ m.2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun m _ => ⟨⟨m.1, hlen'.symm ▸ m.2⟩, Finset.mem_univ _, rfl⟩)
    fun m _ => ?_
  have hm : m.1 < e.length := hlen ▸ hlen' ▸ m.2
  simp only [Fin.getElem_fin, List.getElem_map, List.getD_eq_getElem _ _ hm]
  have hsum : ∀ (ts : List (ℤ × Fin S)),
      ((ts.map fun p => p.1 * z.getD p.2.1 0).sum : ℂ) =
      (ts.map fun p => (p.1 : ℂ) * (z.getD p.2.1 0 : ℂ)).sum := fun ts => by
    induction ts with
    | nil => simp
    | cons hd tl ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]; rw [ih]
  cases hpair : e[m.1] with
  | mk c terms =>
    have hev : (evalRingEntryAtZ e z)[m.1]'(by simp [evalRingEntryAtZ]; exact hm) =
        c + (terms.map fun p => p.1 * z.getD p.2.1 0).sum := by
      simp [evalRingEntryAtZ, hpair]
    rw [hev, Int.cast_add, Rat.cast_add, Rat.cast_intCast, Rat.cast_intCast, hsum terms]
    simp [evalLinearForm]

/-- A `D × D` matrix over `ℤ[T]/(ψ)` evaluated at `ζ` has non-zero determinant whenever
`matRankCyc (ψ ++ [1]) D rows = D`. -/
theorem det_ne_zero_of_matRankCyc_eq {ψ : List ℤ}
    (hirr : Irreducible (toPolyQ ((ψ ++ [1]).map fun z : ℤ => (z : ℚ))))
    {ζ : ℂ} (hroot : polyEvalC ((ψ ++ [1]).map fun z : ℤ => (z : ℚ)) ζ = 0)
    (D : ℕ) (rows : List (List (List ℤ))) (hlen : rows.length = D)
    (hrank : matRankCyc (ψ ++ [1]) D rows = D) :
    (Matrix.of fun i j : Fin D =>
      polyEvalC (((rows.getD i.1 []).getD j.1 []).map fun z : ℤ => (z : ℚ)) ζ).det ≠ 0 := by
  let ψq := (ψ ++ [1]).map fun z : ℤ => (z : ℚ)
  let cRows := rows.map (List.map (List.map fun z : ℤ => (z : ℚ)))
  obtain ⟨hnodup, hlt, _, hlin, _⟩ :=
    rrefSelect_sound (cycEffOps ψq) (fun p => polyEvalC p ζ) (cycEffSound hirr hroot) D cRows
  let sel := rrefSelect (cycEffOps ψq) D cRows
  have hsel_len : sel.length = D := hrank
  have hlt_D : ∀ i ∈ sel, i < D := fun i hi => by
    have := hlt i hi
    simpa [cRows, hlen] using this
  have hmem_all : ∀ i : Fin D, ∃ k : Fin sel.length, sel[k] = i.1 := by
    have hcard : sel.toFinset.card = D := by rw [List.toFinset_card_of_nodup hnodup, hsel_len]
    have hsub : sel.toFinset ⊆ Finset.range D := fun x hx =>
      Finset.mem_range.2 (hlt_D x (List.mem_toFinset.1 hx))
    have heq : sel.toFinset = Finset.range D :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_range])
    intro i
    have hi : i.1 ∈ sel := List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 i.2)
    obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hi
    exact ⟨⟨k, hk⟩, hkeq⟩
  let M : Matrix (Fin D) (Fin D) ℂ := Matrix.of fun i j =>
    polyEvalC (((rows.getD i.1 []).getD j.1 []).map fun z : ℤ => (z : ℚ)) ζ
  have hM_row : ∀ i : Fin D, M i = rowVec (cycEffOps ψq) (fun p => polyEvalC p ζ) D (cRows.getD i.1 []) := fun i => by
    ext j
    simp only [M, Matrix.of_apply, rowVec, cycEffOps]
    have hi_c : i.1 < cRows.length := by simp [cRows, hlen]
    rw [List.getD_eq_getElem _ _ hi_c, List.getD_eq_getElem rows [] (hlen ▸ i.2)]
    simp only [cRows, List.getElem_map]
    by_cases hj' : j.1 < rows[i.1].length
    · have hj_c : j.1 < (List.map (List.map fun z : ℤ => (z : ℚ)) rows[i.1]).length := by simpa using hj'
      rw [List.getD_eq_getElem _ _ hj_c, List.getD_eq_getElem _ _ hj', List.getElem_map]
    · have hj_c : ¬ j.1 < (List.map (List.map fun z : ℤ => (z : ℚ)) rows[i.1]).length := by simpa using hj'
      rw [List.getD, List.getD, List.getElem?_eq_none (not_lt.1 hj_c),
        List.getElem?_eq_none (not_lt.1 hj')]
      simp [polyEvalC_nil]
  have hlinM : LinearIndependent ℂ (fun i : Fin D => M i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    obtain ⟨k, hk⟩ := hmem_all i
    have hg' : ∑ m : Fin sel.length, g ⟨sel[m], hlt_D _ (List.getElem_mem _)⟩ •
        rowVec (cycEffOps ψq) (fun p => polyEvalC p ζ) D (cRows.getD sel[m] []) = 0 := by
      rw [← hg]
      refine Finset.sum_bij (s := (Finset.univ : Finset (Fin sel.length)))
        (t := (Finset.univ : Finset (Fin D)))
        (fun m _ => ⟨sel[m], hlt_D _ (List.getElem_mem _)⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun m₁ _ m₂ _ h => by
          have heq := Fin.mk.inj h
          exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 heq))
        (fun j _ => by obtain ⟨m, hm⟩ := hmem_all j; exact ⟨m, Finset.mem_univ _, Fin.ext hm⟩)
        (fun m _ => by rw [hM_row ⟨sel[m], hlt_D _ (List.getElem_mem _)⟩])
    have h0 := Fintype.linearIndependent_iff.1 hlin _ hg' k
    simpa [hk] using h0
  intro hdet
  have hdetT : Mᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  apply hv_ne
  ext i
  have hlin_comb : ∑ j : Fin D, v j • M j = 0 := by
    ext col
    have hcol := congrFun hv0 col
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, mul_comm] using hcol
  exact Fintype.linearIndependent_iff.1 hlinM v hlin_comb i

/-- Combine `evalRingEntriesAtZ` and `ringLinearMatrix_mProjKSNRingEntries` to prove that a
rank-`D` certificate over `ℤ[T]/(Φ_{p₀})` implies `det M_proj(z₀) ≠ 0` at every root `α`. -/
theorem mProjKSNMatrix_det_ne_zero_of_matRankCyc_eq {ψ : List ℤ}
    (hirr : Irreducible (toPolyQ ((ψ ++ [1]).map fun z : ℤ => (z : ℚ))))
    {d₀ dS S N₁ : ℕ} (hψ : 1 ≤ ψ.length) (transvAct : Fin N₁ → Fin S → Fin S)
    (hinv : ∀ w s, transvAct w (transvAct w s) = s)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ))
    (hB₁ : B₁.length = d₀ + dS) (hWθ : Wθ.length = d₀) (hVS : VS.length = dS)
    (z₀ : List ℤ)
    (hrank : matRankCyc (ψ ++ [1]) (d₀ + dS)
      (evalRingEntriesAtZ (mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS) z₀) = d₀ + dS)
    {α : ℂ} (_hα : Polynomial.aeval α (monicPolyOfList ψ) = 0)
    (hroot : polyEvalC ((ψ ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0) :
    (mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) S B₁)
      (mProjKSNWθMat ψ.length d₀ N₁ Wθ α) (mProjVSMat dS S VS)
      (fun s => (z₀.getD s.1 0 : ℂ))).det ≠ 0 := by
  let entries := mProjKSNRingEntries ψ.length S N₁ transvAct B₁ Wθ VS
  obtain ⟨hrows_d, hcols_d, hel_d, _⟩ := mProjKSNRingEntries_dims ψ.length S N₁ transvAct B₁ Wθ VS
  let rows := evalRingEntriesAtZ entries z₀
  have hlen : rows.length = d₀ + dS := by
    rw [(evalRingEntriesAtZ_dims entries z₀).1, hrows_d, hB₁]
  have hdet := det_ne_zero_of_matRankCyc_eq hirr hroot (d₀ + dS) rows hlen hrank
  have hmat_eq : (Matrix.of fun i j : Fin (d₀ + dS) =>
      polyEvalC (((rows.getD i.1 []).getD j.1 []).map fun z : ℤ => (z : ℚ)) α) =
      mProjKSNMatrix transvAct (mProjB1Mat (d₀ + dS) S B₁)
        (mProjKSNWθMat ψ.length d₀ N₁ Wθ α) (mProjVSMat dS S VS)
        (fun s => (z₀.getD s.1 0 : ℂ)) := by
    rw [← ringLinearMatrix_mProjKSNRingEntries hψ transvAct hinv B₁ Wθ VS hB₁ hWθ hVS _ α]
    ext i j
    simp only [Matrix.of_apply, ringLinearMatrix]
    have hi : i.1 < entries.length := by rw [hrows_d, hB₁]; exact i.2
    have hrow_mem : entries.getD i.1 [] ∈ entries := by
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
    have hj : j.1 < (entries.getD i.1 []).length := by
      rw [hcols_d _ hrow_mem, hWθ, hVS]; exact j.2
    have he_mem : (entries.getD i.1 []).getD j.1 [] ∈ entries.getD i.1 [] := by
      rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
    have he_len : ((entries.getD i.1 []).getD j.1 []).length = ψ.length := hel_d _ hrow_mem _ he_mem
    have hcell : ((rows.getD i.1 []).getD j.1 []) =
        evalRingEntryAtZ ((entries.getD i.1 []).getD j.1 []) z₀ := by
      have hi_r : i.1 < rows.length := by simpa [rows, evalRingEntriesAtZ] using hi
      have hj' : j.1 < entries[i.1].length := by rwa [List.getD_eq_getElem _ _ hi] at hj
      have hj_r : j.1 < (entries[i.1].map fun e => evalRingEntryAtZ e z₀).length := by simpa using hj'
      rw [List.getD_eq_getElem rows [] hi_r, List.getD_eq_getElem entries [] hi]
      simp only [rows, evalRingEntriesAtZ, List.getElem_map]
      rw [List.getD_eq_getElem _ _ hj_r, List.getD_eq_getElem _ _ hj', List.getElem_map]
    rw [hcell, evalRingEntryAtZ_polyEvalC _ he_len z₀ α]
  rwa [← hmat_eq]

/-- Precomputed `N₁ × S` transversal action lookup table. -/
def buildTransvTable {q N₁ S n : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (n1Vecs : List (Fin n → Fin q)) (sReps : Fin S → Fin n → Fin q) : Array (Array ℕ) :=
  (Array.ofFn fun w : Fin N₁ =>
    Array.ofFn fun s : Fin S =>
      (buildTransvAct ops qMat n1Vecs sReps w s).1)

/-- Look up `(w, s)` inside a precomputed `buildTransvTable` array. -/
def buildTransvActFromTable {N₁ : ℕ} (S : ℕ) (tbl : Array (Array ℕ)) (w : Fin N₁) (s : Fin S) :
    Fin S :=
  let idx := (tbl.getD w.1 #[]).getD s.1 s.1
  if h : idx < S then ⟨idx, h⟩ else s

/-- Fast `O(1)` lookup version of `buildTransvAct`, backed by a precomputed `N₁ × S` table. -/
def buildTransvActFast {q N₁ S n : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (n1Vecs : List (Fin n → Fin q)) (sReps : Fin S → Fin n → Fin q) : Fin N₁ → Fin S → Fin S :=
  buildTransvActFromTable S (buildTransvTable (N₁ := N₁) ops qMat n1Vecs sReps)

private theorem array_getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (d : α) (i : Fin n) :
    (Array.ofFn f).getD i.1 d = f i := by
  simp [Array.getD, i.2]

theorem buildTransvActFromTable_eq {q N₁ S n : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (n1Vecs : List (Fin n → Fin q)) (sReps : Fin S → Fin n → Fin q) (w : Fin N₁) (s : Fin S) :
    buildTransvActFromTable S (buildTransvTable (N₁ := N₁) ops qMat n1Vecs sReps) w s =
      buildTransvAct ops qMat n1Vecs sReps w s := by
  unfold buildTransvActFromTable buildTransvTable
  dsimp only
  rw [array_getD_ofFn, array_getD_ofFn]
  simp [(buildTransvAct ops qMat n1Vecs sReps w s).2]

theorem buildTransvActFast_eq {q N₁ S n : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (n1Vecs : List (Fin n → Fin q)) (sReps : Fin S → Fin n → Fin q) (w : Fin N₁) (s : Fin S) :
    buildTransvActFast ops qMat n1Vecs sReps w s = buildTransvAct ops qMat n1Vecs sReps w s :=
  buildTransvActFromTable_eq ops qMat n1Vecs sReps w s

private theorem array_getD_toArray {α : Type*} (l : List α) (i : ℕ) (d : α) :
    l.toArray.getD i d = l.getD i d := by
  by_cases hi : i < l.length
  · simp [Array.getD, List.getD, hi]
  · simp [Array.getD, List.getD, hi, List.getElem?_eq_none (not_lt.1 hi)]

private theorem array_map_toArray_getD {α : Type*} (l : List (List α)) (i j : ℕ) (d : α) :
    ((l.map List.toArray).toArray.getD i #[]).getD j d = (l.getD i []).getD j d := by
  rw [array_getD_toArray]
  by_cases hi : i < l.length
  · simp [List.getD, hi, array_getD_toArray]
  · simp [List.getD, hi, List.getElem?_eq_none (not_lt.1 hi), Array.getD]

/-- Fast `Array`-indexed builder for `mProjKSNRingEntries` avoiding linear `List.getD` scans. -/
def buildKSNRingEntriesFast (r S N₁ : ℕ) (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) :
    List (List (List (ℤ × List (ℤ × Fin S)))) :=
  let tbl : Array (Array (Fin S)) := Array.ofFn fun w => Array.ofFn fun s => transvAct w s
  let wArrs := Wθ.map fun rowW => (rowW.map List.toArray).toArray
  let vsArrs := VS.map List.toArray
  B₁.map fun rowB =>
    let bArr := rowB.toArray
    (wArrs.map fun rowW =>
      (List.range r).map fun m =>
        (0, (List.finRange S).map fun s' =>
          let acc := (List.finRange N₁).foldl (fun acc w =>
            let s0 := (tbl.getD w.1 #[]).getD s'.1 s'
            acc + bArr.getD s0.1 0 * (rowW.getD w.1 #[]).getD m 0) 0
          (acc, s'))) ++
    (vsArrs.map fun rowVS =>
      (List.range r).map fun m =>
        (0, (List.finRange S).map fun s =>
          (bArr.getD s.1 0 * (if m == 0 then rowVS.getD s.1 0 else 0), s)))

private theorem list_foldl_eq_of {α β : Type*} (l : List α) (f g : β → α → β) (init : β)
    (h : ∀ b a, f b a = g b a) : l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, h, ih]

theorem buildKSNRingEntriesFast_eq (r S N₁ : ℕ) (transvAct : Fin N₁ → Fin S → Fin S)
    (B₁ : List (List ℤ)) (Wθ : List (List (List ℤ))) (VS : List (List ℤ)) :
    buildKSNRingEntriesFast r S N₁ transvAct B₁ Wθ VS =
      mProjKSNRingEntries r S N₁ transvAct B₁ Wθ VS := by
  unfold buildKSNRingEntriesFast mProjKSNRingEntries ksnCoeff
  dsimp only
  refine List.map_congr_left fun rowB _ => ?_
  congr 1
  · simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun rowW _ => ?_
    refine List.map_congr_left fun m _ => ?_
    congr 1
    refine List.map_congr_left fun s' _ => ?_
    congr 1
    refine list_foldl_eq_of _ _ _ 0 fun acc w => ?_
    rw [array_getD_ofFn, array_getD_ofFn, array_getD_toArray, array_map_toArray_getD]
  · simp only [List.map_map, Function.comp_def]
    refine List.map_congr_left fun rowVS _ => ?_
    refine List.map_congr_left fun m _ => ?_
    congr 1
    refine List.map_congr_left fun s _ => ?_
    rw [array_getD_toArray, array_getD_toArray]

/-- Greedily extract maximal mutually orthogonal hyperbolic pairs `(i_e, i_f)` from `sReps`. -/
def findHyperbolicPairsAux {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (sReps : List (Fin n → Fin q)) : ℕ → List ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | fuel + 1, used =>
    let orthToUsed := (List.range sReps.length).filter fun i =>
      used.all fun u =>
        decide (evalPolarF2q ops qMat (sReps.getD i (fun _ => ops.zero))
          (sReps.getD u (fun _ => ops.zero)) = ops.zero)
    match orthToUsed.findSome? fun i =>
      let e := sReps.getD i (fun _ => ops.zero)
      match orthToUsed.find? fun j =>
        decide (i ≠ j) &&
          decide (evalPolarF2q ops qMat e (sReps.getD j (fun _ => ops.zero)) ≠ ops.zero) with
      | some j => some (i, j)
      | none => none with
    | none => []
    | some (i, j) => (i, j) :: findHyperbolicPairsAux ops qMat sReps fuel (i :: j :: used)

/-- Hyperbolic pairs `(i_e, i_f)` of indices in `sReps`. -/
def findHyperbolicPairs {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (sReps : List (Fin n → Fin q)) (maxPairs : ℕ) : List (ℕ × ℕ) :=
  findHyperbolicPairsAux ops qMat sReps maxPairs []

/-- Build the `1_{S_out}` indicator vector relative to a hyperbolic pair `(i_e, i_f)` in `sReps`:
`1` at `s` iff `B(e, s) ≠ 0`. -/
def buildSOutVec {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (sReps : List (Fin n → Fin q)) (i_e : ℕ) : List ℤ :=
  let e := sReps.getD i_e (fun _ => ops.zero)
  sReps.map fun s => if evalPolarF2q ops qMat e s = ops.zero then 0 else 1

/-- Add `c * u` to `v` coordinatewise. -/
def addScaleZ (c : ℤ) (u v : List ℤ) : List ℤ :=
  (List.range (max u.length v.length)).map fun k => c * u.getD k 0 + v.getD k 0

/-- Bounded scan over `t ∈ {1, ..., tBound}` adding `t * sOut` to `base` until `testZ` succeeds. -/
def buildZ0ScanT (testZ : List ℤ → Bool) (tBound : ℕ) (base sOut : List ℤ) : ℕ → Option (List ℤ)
  | 0 => none
  | k + 1 =>
    let t : ℤ := (tBound - k : ℕ)
    let cand := addScaleZ t sOut base
    if testZ cand then some cand else buildZ0ScanT testZ tBound base sOut k

/-- Vector addition over `F2qOps`. -/
def f2qVecAdd {n q : ℕ} (ops : F2qOps q) (u v : Fin n → Fin q) : Fin n → Fin q :=
  fun i => ops.add (u i) (v i)

/-- Vector scalar multiplication over `F2qOps`. -/
def f2qVecScale {n q : ℕ} (ops : F2qOps q) (c : Fin q) (v : Fin n → Fin q) : Fin n → Fin q :=
  fun i => ops.mul c (v i)

/-- Orthogonal projection of `x` onto `⟨e, f⟩^⊥` in characteristic 2 (`c = B(e, f) ≠ 0`). -/
def f2qProjPerp {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (e f : Fin n → Fin q) (c : Fin q) (x : Fin n → Fin q) : Fin n → Fin q :=
  let ci := ops.inv c
  let af := ops.mul ci (evalPolarF2q ops qMat f x)
  let ae := ops.mul ci (evalPolarF2q ops qMat e x)
  f2qVecAdd ops x (f2qVecAdd ops (f2qVecScale ops af e) (f2qVecScale ops ae f))

/-- Eliminate existing RREF pivot columns from a candidate vector `w`. -/
def f2qElimCandidate {n q : ℕ} (ops : F2qOps q) (pivots : List (Fin n))
    (basis : List (Fin n → Fin q)) (w : Fin n → Fin q) : Fin n → Fin q :=
  (List.zip pivots basis).foldl (fun cur pb => f2qVecAdd ops cur (f2qVecScale ops (cur pb.1) pb.2)) w

/-- Insert `w` into the RREF basis of `⟨e, f⟩^⊥` if linearly independent. -/
def f2qRrefInsert {n q : ℕ} (ops : F2qOps q) (state : List (Fin n) × List (Fin n → Fin q))
    (w : Fin n → Fin q) : List (Fin n) × List (Fin n → Fin q) :=
  let w' := f2qElimCandidate ops state.1 state.2 w
  match (List.finRange n).find? fun p => decide (w' p ≠ ops.zero) with
  | none => state
  | some p =>
    let u := f2qVecScale ops (ops.inv (w' p)) w'
    let basis' := state.2.map fun b => f2qVecAdd ops b (f2qVecScale ops (b p) u)
    (state.1 ++ [p], basis' ++ [u])

/-- Compute a reduced row-echelon basis `(pivots, basis)` of `⟨e, f⟩^⊥`. -/
def f2qVPerpBasis {n q : ℕ} (ops : F2qOps q) (qMat : Fin n → Fin n → Fin q)
    (e f : Fin n → Fin q) : List (Fin n) × List (Fin n → Fin q) :=
  let c := evalPolarF2q ops qMat e f
  (List.finRange n).foldl (fun st i =>
    f2qRrefInsert ops st (f2qProjPerp ops qMat e f c fun j => if j == i then ops.one else ops.zero))
    ([], [])

/-- Induced `Orth2fGeomInput` on `V' = ⟨e, f⟩^⊥` (`m₀ - 1`) in RREF basis coordinates. -/
def inducedHyperbolicSubInput (inp : Orth2fGeomInput) (ie jf : ℕ) : Orth2fGeomInput :=
  let e := inp.sReps.getD ie (fun _ => inp.ops.zero)
  let f := inp.sReps.getD jf (fun _ => inp.ops.zero)
  let pb := f2qVPerpBasis inp.ops inp.qMat e f
  let pivs := pb.1
  let basis := pb.2
  let n' := 2 * (inp.m₀ - 1)
  let bFn : Fin n' → Fin (2 * inp.m₀) → Fin inp.q :=
    fun i => basis.getD i.1 (fun _ => inp.ops.zero)
  let qMat' : Fin n' → Fin n' → Fin inp.q := fun i j =>
    if i.1 < j.1 then evalPolarF2q inp.ops inp.qMat (bFn i) (bFn j)
    else if i.1 = j.1 then evalQuadF2q inp.ops inp.qMat (bFn i)
    else inp.ops.zero
  let sReps' := (inp.sReps.filter fun s =>
      evalPolarF2q inp.ops inp.qMat e s == inp.ops.zero &&
      evalPolarF2q inp.ops inp.qMat f s == inp.ops.zero).map fun s k =>
    s (pivs.getD k.1 ⟨0, by have hk := k.2; omega⟩)
  { m₀ := inp.m₀ - 1
    q := inp.q
    ε := inp.ε
    ops := inp.ops
    qMat := qMat'
    sReps := sReps' }

/-- Indices of `sReps` lying in `S' = {s ∈ S | B(e, s) = 0 ∧ B(f, s) = 0}`. -/
def sPrimeIndices (inp : Orth2fGeomInput) (ie jf : ℕ) : List ℕ :=
  let e := inp.sReps.getD ie (fun _ => inp.ops.zero)
  let f := inp.sReps.getD jf (fun _ => inp.ops.zero)
  (List.range inp.sReps.length).filter fun i =>
    let s := inp.sReps.getD i (fun _ => inp.ops.zero)
    evalPolarF2q inp.ops inp.qMat e s == inp.ops.zero &&
    evalPolarF2q inp.ops inp.qMat f s == inp.ops.zero

/-- Lift a vector `z'` indexed by `S'` back into `ℤ^S`, zero outside `S'`. -/
def embedSPrime (sPrime : List ℕ) (S : ℕ) (z' : List ℤ) : List ℤ :=
  (List.range S).map fun i =>
    match sPrime.findIdx? (· == i) with
    | some idx => z'.getD idx 0
    | none => 0

/-- Deterministic `O⁻_6(q)` Theorem 1.4 witness search: scans `w_* ∈ N₁'`, `(p₀, p₁, p₂) ∈ S'^3`,
`u, v ∈ {1, ..., min (q² + 1) S}` (testing `(u, v) = (2, 3)` first), and `t ∈ {1, ..., D + 1}`. -/
def buildZ0O6Minus (inp : Orth2fGeomInput) (testZ : List ℤ → Bool) (tBound : ℕ) : Option (List ℤ) :=
  let S := inp.sReps.length
  let unitVec : ℕ → List ℤ := fun idx => (List.range S).map fun k => if k == idx then 1 else 0
  match findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
  | [] => none
  | (ie, jf) :: _ =>
    let e := inp.sReps.getD ie (fun _ => inp.ops.zero)
    let f := inp.sReps.getD jf (fun _ => inp.ops.zero)
    let sOut := buildSOutVec inp.ops inp.qMat inp.sReps ie
    let sPrime := sPrimeIndices inp ie jf
    let n1Prime := (enumN1Vecs inp.ops inp.qMat).filter fun w =>
      evalPolarF2q inp.ops inp.qMat e w == inp.ops.zero &&
      evalPolarF2q inp.ops inp.qMat f w == inp.ops.zero
    let bef := evalPolarF2q inp.ops inp.qMat e f
    let fNorm : Fin (2 * inp.m₀) → Fin inp.q := fun i => inp.ops.mul (inp.ops.inv bef) (f i)
    let p0 := sPrime.getD 0 0
    let p1 := sPrime.getD 1 0
    let p2 := sPrime.getD 2 0
    let mkCand : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → ℤ → ℤ → ℤ → List ℤ := fun q0 q1 q2 v1 v2 s1 s2 u v =>
      addScaleZ 1 (unitVec q0) (addScaleZ u (unitVec q1) (addScaleZ v (unitVec q2)
        (addScaleZ s1 (unitVec v1) (addScaleZ s2 (unitVec v2) (List.replicate S 0)))))
    let v2Of : (Fin (2 * inp.m₀) → Fin inp.q) → ℕ := fun wStar =>
      let v2Vec : Fin (2 * inp.m₀) → Fin inp.q := fun i =>
        inp.ops.add (fNorm i) (inp.ops.add (e i) (wStar i))
      ((List.range S).find? fun i =>
        projEqB inp.ops (inp.sReps.getD i (fun _ => inp.ops.zero)) v2Vec).getD 0
    let t2Cands := ((List.range (2 * inp.q ^ 2 + 1)).map (· + 1)).filter (fun k => k * k ≤ 4 * S)
    let sPairs : List (ℤ × ℤ) := [(1, 1), (1, 0), (0, 1), (0, 0)]
    match n1Prime.findSome? fun wStar =>
        buildZ0ScanT testZ (min 1 tBound) (mkCand p0 p1 p2 jf (v2Of wStar) 1 1 2 3) sOut
          (min 1 tBound) with
    | some z => some z
    | none =>
      match n1Prime.findSome? fun wStar =>
          buildZ0ScanT testZ tBound (mkCand p0 p1 p2 jf (v2Of wStar) 1 1 2 3) sOut tBound with
      | some z => some z
      | none =>
        (List.range S).findSome? fun v1 =>
          (List.range S).findSome? fun v2 =>
            sPrime.findSome? fun q0 =>
              sPrime.findSome? fun q1 =>
                sPrime.findSome? fun q2 =>
                  sPairs.findSome? fun sp =>
                    t2Cands.findSome? fun t2 =>
                      buildZ0ScanT testZ tBound
                        (mkCand q0 q1 q2 v1 v2 sp.1 sp.2 (Int.ofNat t2) (Int.ofNat (t2 * t2)))
                        sOut tBound

/-- Recursive Theorem 3.2 witness tower: evaluates `m₀ = 2, ε = 1` and `m₀ = 3, ε = -1` bases
directly, and at every inductive level `m₀` restricts to `V' = ⟨e₁, f₁⟩^⊥`, finds a witness `z'`
passing full cyclotomic rank on `M_{m₀-1}`, lifts `z'` to `S'`, and scans `t ∈ {1, ..., D + 1}`. -/
def buildZ0WitnessRec : ℕ → ∀ {S : ℕ}, (inp : Orth2fGeomInput) → List ℤ →
    List (List (List (ℤ × List (ℤ × Fin S)))) → ℕ → Option (List ℤ)
  | 0, _, _, _, _, _ => none
  | fuel + 1, _, inp, ψ, entries, D =>
    let nS := inp.sReps.length
    let ψFull := ψ ++ [1]
    let testZ : List ℤ → Bool := fun z =>
      decide (matRankCyc ψFull D (evalRingEntriesAtZ entries z) == D)
    let unitVec : ℕ → List ℤ := fun idx => (List.range nS).map fun k => if k == idx then 1 else 0
    let tLim := min (D + 1) (2 * nS + 1)
    if inp.m₀ == 2 && inp.ε == 1 then
      match findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
      | [] => none
      | (ie1, jf1) :: _ =>
        let sPrime := sPrimeIndices inp ie1 jf1
        let ie2 := sPrime.getD 0 0
        let sOut1 := buildSOutVec inp.ops inp.qMat inp.sReps ie1
        buildZ0ScanT testZ tLim (unitVec ie2) sOut1 tLim
    else if inp.m₀ == 3 && inp.ε == -1 then
      buildZ0O6Minus inp testZ tLim
    else
      match findHyperbolicPairs inp.ops inp.qMat inp.sReps inp.m₀ with
      | [] => none
      | (ie1, jf1) :: _ =>
        let inp' := inducedHyperbolicSubInput inp ie1 jf1
        let S' := inp'.sReps.length
        let d₀' := (orthD0 inp'.m₀ inp'.q inp'.ε).toNat
        let dS' := (orthDS inp'.m₀ inp'.q inp'.ε).toNat
        let D' := d₀' + dS'
        let n1Vecs' := enumN1Vecs inp'.ops inp'.qMat
        let sRepsFn' : Fin S' → Fin (2 * inp'.m₀) → Fin inp'.q :=
          fun s => inp'.sReps.getD s.1 (fun _ => inp'.ops.zero)
        let transvTbl' := buildTransvTable (N₁ := n1Vecs'.length) inp'.ops inp'.qMat n1Vecs' sRepsFn'
        let transvAct' := buildTransvActFromTable S' transvTbl'
        let B₁' := buildB1Block inp'
        let VS' := buildVSBlock inp'
        match buildWThetaBlock inp' with
        | none => none
        | some Wθ' =>
          let entries' := buildKSNRingEntriesFast ψ.length S' n1Vecs'.length transvAct' B₁' Wθ' VS'
          match buildZ0WitnessRec fuel inp' ψ entries' D' with
          | none => none
          | some z' =>
            let sPrime := sPrimeIndices inp ie1 jf1
            let base := embedSPrime sPrime nS z'
            let sOut1 := buildSOutVec inp.ops inp.qMat inp.sReps ie1
            buildZ0ScanT testZ tLim base sOut1 tLim

/-- Deterministic candidate witness search over the inductive Theorem 3.2 hyperbolic tower and
`O⁻_6` Theorem 1.4 base. Returns the first `z₀` whose `evalRingEntriesAtZ` matrix attains full
cyclotomic rank `D`. -/
def buildZ0Witness {S : ℕ} (inp : Orth2fGeomInput) (ψ : List ℤ)
    (entries : List (List (List (ℤ × List (ℤ × Fin S))))) (D : ℕ) : Option (List ℤ) :=
  buildZ0WitnessRec inp.m₀ inp ψ entries D

end WitnessSearch

/-! ## 5. Full Computable Geometric Constructor `orth2fKSNGeomBuildP` -/

section GeomBuild

/-- Check that `transvAct w` is an involution on `Fin S` for every `w : Fin N₁`. -/
def checkTransvInv {N₁ S : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) : Bool :=
  (List.finRange N₁).all fun w =>
    (List.finRange S).all fun s => decide (transvAct w (transvAct w s) = s)

theorem checkTransvInv_iff {N₁ S : ℕ} (transvAct : Fin N₁ → Fin S → Fin S) :
    checkTransvInv transvAct = true ↔ ∀ w s, transvAct w (transvAct w s) = s := by
  simp only [checkTransvInv, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]

/-- Pure computable geometric constructor producing `Option Orth2fKSNData` from `Orth2fGeomInput`. -/
def orth2fKSNGeomBuildPure (inp : Orth2fGeomInput) : Option Orth2fKSNData :=
  let S := inp.sReps.length
  let d₀ := (orthD0 inp.m₀ inp.q inp.ε).toNat
  let dS := (orthDS inp.m₀ inp.q inp.ε).toNat
  let n1Vecs := enumN1Vecs inp.ops inp.qMat
  let sRepsFn : Fin S → Fin (2 * inp.m₀) → Fin inp.q :=
    fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)
  let transvTbl := buildTransvTable (N₁ := n1Vecs.length) inp.ops inp.qMat n1Vecs sRepsFn
  let transvAct := buildTransvActFromTable S transvTbl
  let ψ := buildPsi inp.q
  let B₁ := buildB1Block inp
  let VS := buildVSBlock inp
  if !(decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
      (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
      checkF2qOps inp.ops && ((S : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
      decide (1 ≤ ψ.length)) then
    none
  else
    match buildWThetaBlock inp with
    | none => none
    | some Wθ =>
      if !(B₁.length == d₀ + dS && Wθ.length == d₀ && VS.length == dS &&
          checkTransvInv transvAct) then
        none
      else
        let entries := buildKSNRingEntriesFast ψ.length S n1Vecs.length transvAct B₁ Wθ VS
        match buildZ0Witness inp ψ entries (d₀ + dS) with
        | none => none
        | some z₀ =>
          if matRankCyc (ψ ++ [1]) (d₀ + dS) (evalRingEntriesAtZ entries z₀) == d₀ + dS then
            some {
              m₀ := inp.m₀
              q := inp.q
              ε := inp.ε
              d₀ := d₀
              dS := dS
              S := S
              N₁ := n1Vecs.length
              n1Vecs := n1Vecs
              transvAct := transvAct
              ψ := ψ
              B₁ := B₁
              Wθ := Wθ
              VS := VS
              z₀ := z₀
            }
          else
            none

/-- Computable polynomial-time builder constructing `Orth2fKSNData` (`ψ, n1Vecs, transvAct, B₁,
W_θ, V_S, z₀`) from `(q, m₀, ε, ops, qMat, sReps)` without caller-supplied linear-algebraic blocks. -/
def orth2fKSNGeomBuildP (inp : Orth2fGeomInput) : GProg (Option Orth2fKSNData) := do
  let S := inp.sReps.length
  let n1Vecs := enumN1Vecs inp.ops inp.qMat
  stepsP (n1Vecs.length * (S + 1) + S ^ 3 + n1Vecs.length ^ 3 + 1)
  pure (orth2fKSNGeomBuildPure inp)

/-- **Soundness of `orth2fKSNGeomBuildP`**: every returned `data` satisfies exact Bose–Mesner
dimensions, valid cyclotomic modulus `Φ_{p₀}`, involutory transvection action, and
`det M_proj(z₀) ≠ 0` at every complex root `α` of `Φ_{p₀}`. -/
theorem orth2fKSNGeomBuildP_sound {O : GOracle} {inp : Orth2fGeomInput} {data : Orth2fKSNData}
    (hrun : (orth2fKSNGeomBuildP inp).run O = some data) :
    data.m₀ = inp.m₀ ∧ data.q = inp.q ∧ data.ε = inp.ε ∧
      data.d₀ = (orthD0 inp.m₀ inp.q inp.ε).toNat ∧
      data.dS = (orthDS inp.m₀ inp.q inp.ε).toNat ∧
      data.S = inp.sReps.length ∧
      2 ≤ data.q ∧ 2 ∣ data.q ∧ (data.ε = 1 ∨ data.ε = -1) ∧
      (3 ≤ data.m₀ ∨ (data.m₀ = 2 ∧ data.ε = 1)) ∧
      1 ≤ data.ψ.length ∧ data.ψ = buildPsi inp.q ∧
      data.B₁.length = data.d₀ + data.dS ∧
      data.Wθ.length = data.d₀ ∧
      data.VS.length = data.dS ∧
      (∀ w s, data.transvAct w (data.transvAct w s) = s) ∧
      (∀ α : ℂ, Polynomial.aeval α (monicPolyOfList data.ψ) = 0 →
        (mProjKSNMatrix data.transvAct (mProjB1Mat (data.d₀ + data.dS) data.S data.B₁)
          (mProjKSNWθMat data.ψ.length data.d₀ data.N₁ data.Wθ α)
          (mProjVSMat data.dS data.S data.VS) (fun s => (data.z₀.getD s.1 0 : ℂ))).det ≠ 0) := by
  have hpure : orth2fKSNGeomBuildPure inp = some data := by
    unfold orth2fKSNGeomBuildP at hrun
    rw [Prog.run_bind, Prog.run_pure'] at hrun
    exact hrun
  unfold orth2fKSNGeomBuildPure at hpure
  dsimp only at hpure
  let S := inp.sReps.length
  let n1Vecs := enumN1Vecs inp.ops inp.qMat
  let sRepsFn : Fin S → Fin (2 * inp.m₀) → Fin inp.q :=
    fun s => inp.sReps.getD s.1 (fun _ => inp.ops.zero)
  let transvTbl := buildTransvTable (N₁ := n1Vecs.length) inp.ops inp.qMat n1Vecs sRepsFn
  let transvAct : Fin n1Vecs.length → Fin S → Fin S :=
    buildTransvActFromTable S transvTbl
  by_cases hpre : (decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
      (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
      checkF2qOps inp.ops && ((S : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
      decide (1 ≤ (buildPsi inp.q).length)) = true
  · rw [show (decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
        (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
        checkF2qOps inp.ops && ((inp.sReps.length : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
        decide (1 ≤ (buildPsi inp.q).length)) = true from hpre] at hpure
    simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hpure
    cases hW : buildWThetaBlock inp with
    | none => rw [hW] at hpure; simp at hpure
    | some Wθ =>
      rw [hW] at hpure
      dsimp only at hpure
      by_cases hdims : ((buildB1Block inp).length == (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat &&
          Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat &&
          (buildVSBlock inp).length == (orthDS inp.m₀ inp.q inp.ε).toNat &&
          checkTransvInv transvAct) = true
      · rw [show ((buildB1Block inp).length == (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat &&
            Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat &&
            (buildVSBlock inp).length == (orthDS inp.m₀ inp.q inp.ε).toNat &&
            checkTransvInv (buildTransvActFromTable inp.sReps.length
              (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
                (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))))) = true from hdims] at hpure
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at hpure
        cases hZ : buildZ0Witness inp (buildPsi inp.q)
          (buildKSNRingEntriesFast (buildPsi inp.q).length S n1Vecs.length transvAct
            (buildB1Block inp) Wθ (buildVSBlock inp))
          ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) with
        | none => rw [hZ] at hpure; simp at hpure
        | some z₀ =>
          rw [hZ] at hpure
          dsimp only at hpure
          by_cases hrank : (matRankCyc (buildPsi inp.q ++ [1])
              ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
              (evalRingEntriesAtZ (buildKSNRingEntriesFast (buildPsi inp.q).length S n1Vecs.length transvAct
                (buildB1Block inp) Wθ (buildVSBlock inp)) z₀) ==
              (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) = true
          · rw [show (matRankCyc (buildPsi inp.q ++ [1])
                ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
                (evalRingEntriesAtZ (buildKSNRingEntriesFast (buildPsi inp.q).length inp.sReps.length
                  (enumN1Vecs inp.ops inp.qMat).length
                  (buildTransvActFromTable inp.sReps.length
                    (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
                      (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))))
                  (buildB1Block inp) Wθ (buildVSBlock inp)) z₀) ==
                (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) = true from hrank] at hpure
            simp only [ite_true, Option.some.injEq] at hpure
            subst hpure
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hpre hdims
            rcases hpre with ⟨⟨⟨⟨⟨⟨hq2, hqmod⟩, hε⟩, hm⟩, _⟩, _⟩, hψ⟩
            rcases hdims with ⟨⟨⟨hB1, hWθ_len⟩, hVS_len⟩, hinv_b⟩
            have hqeven : 2 ∣ inp.q := Nat.dvd_of_mod_eq_zero hqmod
            have hinv : ∀ w s, transvAct w (transvAct w s) = s :=
              (checkTransvInv_iff transvAct).1 hinv_b
            have hrank_eq : matRankCyc (buildPsi inp.q ++ [1])
                ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
                (evalRingEntriesAtZ (mProjKSNRingEntries (buildPsi inp.q).length S n1Vecs.length transvAct
                  (buildB1Block inp) Wθ (buildVSBlock inp)) z₀) =
                (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat := by
              rw [← buildKSNRingEntriesFast_eq]
              simpa [beq_iff_eq] using hrank
            have hp0_ge3 := three_le_smallestOddPrimeDiv_add_one hq2 hqeven
            have hp0_prime := smallestOddPrimeDiv_prime (by omega : 2 < smallestOddPrimeDiv (inp.q + 1))
            have hirr : Irreducible (toPolyQ ((buildPsi inp.q ++ [1]).map fun z : ℤ => (z : ℚ))) :=
              irreducible_toPolyQ_cycPsi hp0_prime
            refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, hq2, hqeven, hε, hm, hψ, rfl,
              hB1, hWθ_len, hVS_len, hinv, fun α hα => ?_⟩
            have hroot : polyEvalC ((buildPsi inp.q ++ [1]).map fun z : ℤ => (z : ℚ)) α = 0 :=
              (polyEvalC_cycPsi_eq_zero_iff hp0_prime.one_le α).2 hα
            exact mProjKSNMatrix_det_ne_zero_of_matRankCyc_eq hirr hψ transvAct hinv _ _ _
              hB1 hWθ_len hVS_len z₀ hrank_eq hα hroot
          · have hfl : (matRankCyc (buildPsi inp.q ++ [1])
                ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
                (evalRingEntriesAtZ (buildKSNRingEntriesFast (buildPsi inp.q).length S n1Vecs.length transvAct
                  (buildB1Block inp) Wθ (buildVSBlock inp)) z₀) ==
                (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) = false :=
              Bool.eq_false_iff.2 hrank
            rw [show (matRankCyc (buildPsi inp.q ++ [1])
                ((orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat)
                (evalRingEntriesAtZ (buildKSNRingEntriesFast (buildPsi inp.q).length inp.sReps.length
                  (enumN1Vecs inp.ops inp.qMat).length
                  (buildTransvActFromTable inp.sReps.length
                    (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
                      (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))))
                  (buildB1Block inp) Wθ (buildVSBlock inp)) z₀) ==
                (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat) = false from hfl] at hpure
            simp at hpure
      · have hfl : ((buildB1Block inp).length == (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat &&
            Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat &&
            (buildVSBlock inp).length == (orthDS inp.m₀ inp.q inp.ε).toNat &&
            checkTransvInv transvAct) = false := Bool.eq_false_iff.2 hdims
        rw [show ((buildB1Block inp).length == (orthD0 inp.m₀ inp.q inp.ε).toNat + (orthDS inp.m₀ inp.q inp.ε).toNat &&
            Wθ.length == (orthD0 inp.m₀ inp.q inp.ε).toNat &&
            (buildVSBlock inp).length == (orthDS inp.m₀ inp.q inp.ε).toNat &&
            checkTransvInv (buildTransvActFromTable inp.sReps.length
              (buildTransvTable (N₁ := (enumN1Vecs inp.ops inp.qMat).length) inp.ops inp.qMat (enumN1Vecs inp.ops inp.qMat)
                (fun s : Fin inp.sReps.length => inp.sReps.getD s.1 (fun _ => inp.ops.zero))))) = false from hfl] at hpure
        simp at hpure
  · have hfl : (decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
        (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
        checkF2qOps inp.ops && ((S : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
        decide (1 ≤ (buildPsi inp.q).length)) = false := Bool.eq_false_iff.2 hpre
    rw [show (decide (2 ≤ inp.q) && (inp.q % 2 == 0) && (inp.ε == 1 || inp.ε == -1) &&
        (decide (3 ≤ inp.m₀) || (decide (inp.m₀ = 2) && (inp.ε == 1))) &&
        checkF2qOps inp.ops && ((inp.sReps.length : ℤ) == orthSCard inp.m₀ inp.q inp.ε) &&
        decide (1 ≤ (buildPsi inp.q).length)) = false from hfl] at hpure
    simp at hpure

/-- **Uniform `PolyB` cost of `orth2fKSNGeomBuildP`**: polynomial in `(S, N₁)`. -/
theorem orth2fKSNGeomBuildP_cost {O : GOracle} (hO : Level0Spec O)
    {B_S B_N1 : ℕ → ℕ} (hS : PolyB B_S) (hN1 : PolyB B_N1) :
    ∃ K : ℕ, ∀ (X : ℕ) (inp : Orth2fGeomInput),
      inp.sReps.length ≤ B_S X →
      (enumN1Vecs inp.ops inp.qMat).length ≤ B_N1 X →
      (orth2fKSNGeomBuildP inp).cost O ≤ K * (X + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep : O.cost (.prim .step) ≤ K₀ * 3 ^ K₀ := by
    have := hK₀ (.prim .step); simpa [Query.size, PrimOp.size] using this
  let G : ℕ → ℕ := fun X => (B_N1 X * (B_S X + 1) + B_S X ^ 3 + B_N1 X ^ 3 + 1) * (K₀ * 3 ^ K₀)
  have hG : PolyB G := by
    dsimp only [G]
    exact polyB_mul (polyB_add (polyB_add (polyB_add (polyB_mul hN1 (polyB_add hS (polyB_const 1)))
      (polyB_pow hS 3)) (polyB_pow hN1 3)) (polyB_const 1)) (polyB_const _)
  obtain ⟨K, hK⟩ := hG
  refine ⟨K, fun X inp hSX hN1X => ?_⟩
  unfold orth2fKSNGeomBuildP
  rw [Prog.cost_bind]
  have hc : (stepsP ((enumN1Vecs inp.ops inp.qMat).length * (inp.sReps.length + 1) +
      inp.sReps.length ^ 3 + (enumN1Vecs inp.ops inp.qMat).length ^ 3 + 1)).cost O ≤
      (B_N1 X * (B_S X + 1) + B_S X ^ 3 + B_N1 X ^ 3 + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have h1 := Nat.mul_le_mul hN1X (Nat.add_le_add_right hSX 1)
    have h2 := Nat.pow_le_pow_left hSX 3
    have h3 := Nat.pow_le_pow_left hN1X 3
    omega
  simp only [Prog.cost_pure', add_zero]
  exact hc.trans (hK X)

end GeomBuild

/-! ## 6. Computability Audit and Smoke Tests -/

section ComputabilityAudit

#assert_computable buildPsi buildAdjSInt buildB1RawMat buildVSRawMat buildB1Block buildVSBlock
  cycZero cycOne cycScale cycAdd padPoly findThetaIdx? buildEThetaEntry buildEThetaInt
  buildWThetaBlock buildTransvTable buildTransvActFromTable buildTransvActFast buildKSNRingEntriesFast
  evalRingEntryAtZ evalRingEntriesAtZ findHyperbolicPairsAux findHyperbolicPairs
  buildSOutVec addScaleZ buildZ0ScanT f2qVecAdd f2qVecScale f2qProjPerp f2qElimCandidate
  f2qRrefInsert f2qVPerpBasis inducedHyperbolicSubInput sPrimeIndices embedSPrime
  buildZ0O6Minus buildZ0WitnessRec buildZ0Witness checkTransvInv
  orth2fKSNGeomBuildPure orth2fKSNGeomBuildP

/-- Geometric smoke-test input for `O^+(4, 2)`. -/
def testGeomPlus42 : Orth2fGeomInput where
  m₀ := 2
  q := 2
  ε := 1
  ops := f2qOps2
  qMat := quadPlus42
  sReps := enumSVecs f2qOps2 quadPlus42

/-- Geometric smoke-test input for `O^-(6, 2)`. -/
def testGeomMinus62 : Orth2fGeomInput where
  m₀ := 3
  q := 2
  ε := -1
  ops := f2qOps2
  qMat := quadMinus62
  sReps := enumSVecs f2qOps2 quadMinus62

end ComputabilityAudit

end GaloisGroups.E2E.Primitive.OuterShared.Orth2fKSN

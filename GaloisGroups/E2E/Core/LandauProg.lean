import Mathlib
import GaloisGroups.E2E.Core.Horner
import GaloisGroups.E2E.Core.MatchLabel
import GaloisGroups.E2E.Core.PolyProd
import GaloisGroups.E2E.Interface.Contracts2

/-!
# Landau's algorithm on labelled roots: the program (Theorem 2.1 with B.12)

`landauLabP g a b` asks the Landau oracle for `g` over `ℚ` (presentation `ratNF`) with bound `b`.
From an answer it approximates one root `ρ'` of the defining polynomial `μM` of the splitting field,
evaluates the listed roots of `g` (polynomials in the generator of `M`) at the approximation by
rounded Horner evaluation (`hornerR`), matches the values with the labels of `a` (`matchLabelP`),
and conjugates the listed permutations into permutations of the labels.
-/

namespace GaloisGroups.E2E.Core

open Polynomial GaloisGroups GaloisGroups.E2E

/-- `ℚ` as a number field, with a computable defining polynomial `X`. -/
def ratNF : NFData := ⟨intPoly [0, 1], (0, 0), 0⟩

/-- `g ∈ ℤ[X]` as a polynomial over the number field `ℚ`. -/
def fNF (g : ℤ[X]) : NFPoly := (List.range (g.natDegree + 1)).map fun k => [((g.coeff k : ℤ) : ℚ)]

/-- The permutation of `Fin n` given by a bijective map. -/
def bijEquiv {n : ℕ} (σ : Fin n → Fin n) (h : Function.Bijective σ) : Equiv.Perm (Fin n) :=
  ⟨σ, Fintype.bijInv h, Fintype.leftInverse_bijInv h, Fintype.rightInverse_bijInv h⟩

/-- The Landau query.

Uncharged local steps: none (one query). -/
def landauQ (K : NFData) (g : NFPoly) (b : ℕ) : GProg (Option LandauOut) := ask (.landau K g b)

/-- The precision of the root approximation and of the Horner evaluation. -/
def lanPrec (g : ℤ[X]) (out : LandauOut) : ℕ :=
  landauOutSize out * landauOutSize out + 3 * landauOutSize out + 1 +
    (polySize g + 1) * g.natDegree ^ 2 + 3

/-- Permutations of the labels from the matched labels `labs` of the listed roots: if there are
`n` roots and the matching is a bijection `λ`, the listed permutations `π` become `λ π λ⁻¹`. -/
def assemble (n : ℕ) (out : LandauOut) (perms : List (Equiv.Perm (Fin out.roots.length)))
    (labs : List (Option (Fin n))) : Option (List (Equiv.Perm (Fin n))) :=
  if h : out.roots.length = n then
    if hb : Function.Bijective fun i : Fin n => (labs.getD i none).getD i then
      some (perms.map fun π =>
        (bijEquiv _ hb).permCongr ((finCongr h).permCongr π))
    else none
  else none

/-- **Landau's algorithm on labelled roots.**

Uncharged local steps:
* `hornerR (lanPrec g out) c z` for each listed root `c` (before its `matchLabelP` call): `len c`
  steps of complex arithmetic on rationals rounded to the grid `2^{-P}`, `P = lanPrec g out`;
* `out.perms.take b`: the first `b` listed permutations (a valid answer lists `|G| ≤ b` of them);
* `assemble`: the test `out.roots.length = n`, the bijectivity test of the matched labels
  (`O(n²)` comparisons of labels), and the conjugation of the at most `b` kept permutations
  (`O(n)` table entries each); its iterations are charged by `stepsP (min(|perms|, b) · n + n²)`. -/
def landauLabP (g : ℤ[X]) (a : List (ℚ × ℚ)) (b : ℕ) :
    GProg (Option (List (Equiv.Perm (Fin g.natDegree)))) := do
  let r ← landauQ ratNF (fNF g) b
  match r with
  | none => pure none
  | some out => do
    let rs ← approxP out.μM (lanPrec g out)
    let z := rs.headD (0, 0)
    let labs ← out.roots.mapM fun c => matchLabelP g a (hornerR (lanPrec g out) c z)
    stepsP ((out.perms.take b).length * g.natDegree + g.natDegree ^ 2)
    pure (assemble g.natDegree out (out.perms.take b) labs)

/-! ### `ℚ` as a number field -/

section Facts

theorem intPoly_X : intPoly [0, 1] = X := by
  ext k
  rw [coeff_intPoly]
  rcases k with _ | _ | k <;> simp [coeff_X]

theorem ratNF_eq : ratNF = NFData.rat := by
  simp only [ratNF, NFData.rat, intPoly_X]

theorem ratNF_valid : ratNF.Valid := ratNF_eq ▸ NFData.rat_valid

theorem ratNF_field : ratNF.field = ⊥ := ratNF_eq ▸ NFData.rat_field

theorem ratNF_gen : ratNF.gen = 0 := ratNF_eq ▸ NFData.rat_gen

theorem eltVal_nil (K : NFData) : eltVal K [] = 0 := by simp [eltVal, listToPoly]

theorem eltVal_single (K : NFData) (q : ℚ) : eltVal K [q] = q := by
  simp [eltVal, listToPoly]

theorem coeff_NFPoly_toC (K : NFData) (l : NFPoly) (k : ℕ) :
    (l.toC K).coeff k = eltVal K (l.getD k []) := by
  induction l generalizing k with
  | nil => simp [NFPoly.toC, eltVal_nil]
  | cons c l ih =>
    cases k with
    | zero => simp [NFPoly.toC]
    | succ k => simp [NFPoly.toC, ih]

theorem toC_fNF (K : NFData) (g : ℤ[X]) : (fNF g).toC K = (fQ g).map (algebraMap ℚ ℂ) := by
  ext k
  rw [coeff_NFPoly_toC, coeff_map]
  by_cases hk : k < g.natDegree + 1
  · rw [fNF, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range,
      eltVal_single]
    simp [fQ]
  · rw [List.getD_eq_default _ _ (by simp [fNF]; omega), eltVal_nil]
    have : g.coeff k = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [fQ, this]

theorem map_toK_fNF (g : ℤ[X]) :
    ((fNF g).toK ratNF).map (algebraMap ratNF.field ℂ) = (fQ g).map (algebraMap ℚ ℂ) := by
  rw [NFPoly.map_toK, toC_fNF]

theorem rootSet_toK_fNF (g : ℤ[X]) :
    ((fNF g).toK ratNF).rootSet ℂ = (fQ g).rootSet ℂ := by
  ext z
  simp only [rootSet, aroots, map_toK_fNF]

end Facts

/-! ### The labelling from a valid answer -/

section Labels

open IntermediateField

theorem adjoin_insert_zero (S : Set ℂ) : adjoin ℚ (insert (0 : ℂ) S) = adjoin ℚ S :=
  le_antisymm (adjoin_le_iff.2 (Set.insert_subset (zero_mem _) (subset_adjoin _ _)))
    (adjoin.mono _ _ _ (Set.subset_insert _ _))

/-- **The labels of the listed roots.** For a valid Landau answer for `g` over `ℚ` and any root
`ρ'` of `μM`, the values `ρ'`-evaluations of the listed roots are the roots of `g`, labelled through
a bijection `λ`, and the listed permutations, conjugated by `λ`, are the elements of `G`. -/
theorem landau_labels {g : ℤ[X]} (hsep : (fQ g).Separable) (ℓ : Labelling g)
    {out : LandauOut} (hspec : out.Spec ratNF (fNF g)) (ρ' : ℂ) (hρ' : aeval ρ' (fQ out.μM) = 0) :
    ∃ lam : Fin out.roots.length ≃ Fin g.natDegree,
      (∀ r, (ℓ (lam r) : ℂ) = aeval ρ' (listToPoly (out.roots.get r))) ∧
      ∀ π, π ∈ out.perms ↔ lam.permCongr π ∈ GalLab g ℓ := by
  obtain ⟨hμm, hμi, φ, -, hφrange, e, he, -, hperm⟩ := hspec
  haveI : Fact (Irreducible (fQ out.μM)) := ⟨irreducible_map_rat hμm.isPrimitive hμi⟩
  have hS := rootSet_toK_fNF g
  have hφL : φ.fieldRange = rootField (fQ g) ℂ := by
    apply IntermediateField.toSubalgebra_injective
    rw [AlgHom.fieldRange_toSubalgebra, hφrange, ratNF_gen, hS, adjoin_insert_zero]
  have hρ2 : (fQ out.μM).eval₂ (Algebra.ofId ℚ ℂ : ℚ →ₐ[ℚ] ℂ) ρ' = 0 := by
    rw [← hρ', aeval_def]; rfl
  let φ' : AdjoinRoot (fQ out.μM) →ₐ[ℚ] ℂ :=
    AdjoinRoot.liftAlgHom (fQ out.μM) (Algebra.ofId ℚ ℂ) ρ' hρ2
  obtain ⟨ψ, hψ⟩ := exists_aut_of_embeddings φ φ' hφL
  have heL : ∀ r, φ (mElt out.μM (out.roots.get r)) ∈ rootField (fQ g) ℂ := fun r => by
    have h1 : (e r : ℂ) ∈ (fQ g).rootSet ℂ := by rw [← hS]; exact (e r).2
    rw [← he r]; exact mem_rootField (fQ g) ℂ h1
  set v : Fin out.roots.length → ℂ := fun r => aeval ρ' (listToPoly (out.roots.get r))
  have hv : ∀ r, (ψ ⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ : ℂ) = v r := fun r => by
    rw [hψ]
    simp only [φ', mElt, AdjoinRoot.liftAlgHom_mk, v, aeval_def]
    rfl
  have hvroot : ∀ r, v r ∈ (fQ g).rootSet ℂ := fun r => by
    have hy : aeval ((⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ : rootField (fQ g) ℂ) : ℂ)
        (fQ g) = 0 := by
      have h1 : (e r : ℂ) ∈ (fQ g).rootSet ℂ := by rw [← hS]; exact (e r).2
      rw [mem_rootSet] at h1
      show aeval (φ (mElt out.μM (out.roots.get r))) (fQ g) = 0
      rw [← he r]; exact h1.2
    have := algEquiv_root ψ _ hy
    rw [hv] at this
    exact (mem_rootSet).2 ⟨hsep.ne_zero, this⟩
  -- the labels of the listed roots
  let f₁ : Fin out.roots.length → Fin g.natDegree := fun r => ℓ.symm ⟨v r, hvroot r⟩
  have hf₁ : ∀ r, (ℓ (f₁ r) : ℂ) = v r := fun r => by simp [f₁]
  have hinj : Function.Injective f₁ := by
    intro r s hrs
    have h1 : v r = v s := by rw [← hf₁, ← hf₁, hrs]
    rw [← hv r, ← hv s] at h1
    have h2 := congrArg Subtype.val (ψ.injective (Subtype.ext h1))
    have h3 : (e r : ℂ) = e s := by rw [he, he]; exact h2
    exact e.injective (Subtype.ext h3)
  have hcard : Fintype.card (Fin out.roots.length) = Fintype.card (Fin g.natDegree) :=
    (Fintype.card_congr e).trans ((Fintype.card_congr (Set.equivOfEq hS)).trans
      (Fintype.card_congr ℓ).symm)
  let lam : Fin out.roots.length ≃ Fin g.natDegree :=
    Equiv.ofBijective f₁ ((Fintype.bijective_iff_injective_and_card f₁).2 ⟨hinj, hcard⟩)
  have hlam : ∀ r, lam r = f₁ r := fun r => rfl
  refine ⟨lam, fun r => by rw [hlam]; exact hf₁ r, fun π => ?_⟩
  rw [hperm π]
  let e₀ : Fin out.roots.length ≃ (fQ g).rootSet ℂ :=
    e.trans (Equiv.subtypeEquivRight fun x => by rw [hS])
  have he₀ : ∀ i, (e i : ℂ) = e₀ i := fun i => by simp [e₀]
  have hb := galPermGroup_eq_of_bot (F := ratNF.field) (g := (fNF g).toK ratNF) (p := fQ g)
    ratNF_field (map_toK_fNF g) e e₀ he₀
  rw [hb]
  have hval : ∀ r, ψ ⟨e₀ r, mem_rootField (fQ g) ℂ (e₀ r).2⟩ =
      ⟨(lam.trans ℓ) r, mem_rootField (fQ g) ℂ ((lam.trans ℓ) r).2⟩ := by
    intro r
    apply Subtype.ext
    have h1 : (⟨(e₀ r : ℂ), mem_rootField (fQ g) ℂ (e₀ r).2⟩ : rootField (fQ g) ℂ) =
        ⟨φ (mElt out.μM (out.roots.get r)), heL r⟩ := Subtype.ext ((he₀ r).symm.trans (he r))
    rw [h1, hv, Equiv.trans_apply, hlam, hf₁]
  rw [galPermGroup_eq_of_aut e₀ (lam.trans ℓ) ψ hval, mem_galPermGroup_trans]
  rfl

end Labels

/-! ### Numerical part -/

section Numerics

theorem abs_rat_le_two_pow_ratSize (q : ℚ) : |(q : ℝ)| ≤ 2 ^ ratSize q := by
  have h1 : |(q : ℝ)| ≤ |(q.num : ℝ)| := by
    have hq : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.den_pos
    rw [hq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.den)]
    exact div_le_self (abs_nonneg _) hden
  refine h1.trans ((abs_int_le_two_pow_bitLen q.num).trans ?_)
  exact pow_le_pow_right₀ (by norm_num) (by unfold ratSize; omega)

theorem one_le_ratSize (q : ℚ) : 1 ≤ ratSize q := by unfold ratSize bitLen; omega

theorem absSum_le_two_pow (c : List ℚ) : absSum c ≤ 2 ^ listSize c := by
  induction c with
  | nil => simp [absSum, listSize]
  | cons q c ih =>
    rw [absSum_cons]
    have h1 := abs_rat_le_two_pow_ratSize q
    have hl : listSize (q :: c) = ratSize q + listSize c := by
      simp [listSize]; omega
    have hr := one_le_ratSize q
    have hc : 1 ≤ listSize c := by unfold listSize; omega
    rw [hl, pow_add]
    have e1 : (2 : ℝ) ≤ 2 ^ ratSize q := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hr
    have e2 : (2 : ℝ) ≤ 2 ^ listSize c := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) hc
    nlinarith

theorem length_le_listSize (c : List ℚ) : c.length ≤ listSize c := by
  induction c with
  | nil => simp [listSize]
  | cons q c ih =>
    have := one_le_ratSize q
    simp only [listSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem polySize_μM_le (out : LandauOut) : polySize out.μM ≤ landauOutSize out := by
  unfold landauOutSize; omega

theorem listSize_root_le (out : LandauOut) (r : Fin out.roots.length) :
    listSize (out.roots.get r) ≤ landauOutSize out := by
  have : listSize (out.roots.get r) ≤ (out.roots.map listSize).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨_, List.get_mem _ _, rfl⟩)
  unfold landauOutSize; omega

/-- **Accuracy of the evaluated roots.** -/
theorem landau_approx (g : ℤ[X]) (out : LandauOut) (hμm : out.μM.Monic) (c : List ℚ)
    (hc : listSize c ≤ landauOutSize out) (z : ℚ × ℚ) {ρ' : ℂ}
    (hρ : ρ' ∈ (fQ out.μM).rootSet ℂ)
    (hz : ‖toC z - ρ'‖ < (2 : ℝ) ^ (-(lanPrec g out : ℤ))) :
    ‖toC (hornerR (lanPrec g out) c z) - aeval ρ' (listToPoly c)‖ ≤
      ((2 : ℝ) ^ ((polySize g + 1) * g.natDegree ^ 2))⁻¹ / 8 := by
  set L₀ := landauOutSize out
  set P := lanPrec g out
  set s' := polySize out.μM
  set R : ℝ := 2 ^ (s' + 1)
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hρR : ‖ρ'‖ ≤ 2 ^ s' := norm_root_le hμm hρ
  have hεP : (2 : ℝ) ^ (-(P : ℤ)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hzR : ‖toC z‖ ≤ R := by
    have := norm_le_norm_add_norm_sub' (toC z) ρ'
    have h2 : (2 : ℝ) ^ s' + 1 ≤ R := by
      have : (1 : ℝ) ≤ 2 ^ s' := one_le_pow₀ (by norm_num)
      simp only [R, pow_succ]; linarith
    linarith
  have herr := hornerR_err P c z ρ' hR (hρR.trans (pow_le_pow_right₀ (by norm_num) (by omega)))
    hzR hz.le (by positivity)
  refine herr.trans ?_
  have hA := absSum_le_two_pow c
  have hlen := length_le_listSize c
  have hs' : s' ≤ L₀ := polySize_μM_le out
  set ε : ℝ := (2 : ℝ) ^ (-(P : ℤ))
  have hε0 : 0 ≤ ε := by positivity
  have h1 : (c.length : ℝ) ≤ 2 ^ L₀ := by
    have : (c.length : ℝ) ≤ 2 ^ c.length := by exact_mod_cast Nat.lt_two_pow_self.le
    exact this.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have h2 : R ^ c.length ≤ 2 ^ ((L₀ + 1) * L₀) := by
    simp only [R]
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul (by omega) (by omega))
  have h3 : ε + ε * absSum c ≤ ε * 2 ^ (L₀ + 1) := by
    have : absSum c ≤ 2 ^ L₀ := hA.trans (pow_le_pow_right₀ (by norm_num) hc)
    have h1' : (1 : ℝ) ≤ 2 ^ L₀ := one_le_pow₀ (by norm_num)
    rw [pow_succ]; nlinarith
  have hprod : (c.length : ℝ) * R ^ c.length * (ε + ε * absSum c) ≤
      2 ^ L₀ * 2 ^ ((L₀ + 1) * L₀) * (ε * 2 ^ (L₀ + 1)) := by
    have := absSum_nonneg c
    have : 0 ≤ ε + ε * absSum c := by positivity
    gcongr
  refine hprod.trans (le_of_eq ?_)
  have hP : P = (L₀ * L₀ + 3 * L₀ + 1) + ((polySize g + 1) * g.natDegree ^ 2 + 3) := by
    simp only [P, lanPrec, L₀]; ring
  simp only [ε]
  rw [hP, zpow_neg, zpow_natCast]
  have hexp : L₀ * L₀ + 3 * L₀ + 1 = L₀ + (L₀ + 1) * L₀ + (L₀ + 1) := by ring
  rw [pow_add, hexp, pow_add, pow_add, pow_add (2 : ℝ) ((polySize g + 1) * g.natDegree ^ 2) 3]
  field_simp
  norm_num

end Numerics

/-! ### Correctness -/

section Correct

variable {O : GOracle}

theorem assemble_eq {n : ℕ} (out : LandauOut) (perms : List (Equiv.Perm (Fin out.roots.length)))
    (labs : List (Option (Fin n))) (lam : Fin out.roots.length ≃ Fin n)
    (hlabs : ∀ r : Fin out.roots.length, labs.getD r none = some (lam r)) :
    assemble n out perms labs = some (perms.map fun π => lam.permCongr π) := by
  have h : out.roots.length = n := by simpa using Fintype.card_congr lam
  have hfun : (fun i : Fin n => (labs.getD i none).getD i) = fun i => lam (Fin.cast h.symm i) := by
    funext i
    have := hlabs (Fin.cast h.symm i)
    simp only [Fin.coe_cast] at this
    rw [this]
    rfl
  have hb : Function.Bijective fun i : Fin n => (labs.getD i none).getD i := by
    rw [hfun]
    exact lam.bijective.comp (finCongr h.symm).bijective
  unfold assemble
  rw [dif_pos h, dif_pos hb]
  congr 1
  refine List.map_congr_left fun π _ => ?_
  ext x
  set σ := fun i : Fin n => (labs.getD i none).getD i
  set y := Fintype.bijInv hb x
  have hy : σ y = x := Fintype.rightInverse_bijInv hb x
  have hy' : Fin.cast h.symm y = lam.symm x := by
    rw [← hy]; simp [σ, hfun]
  change (σ ((finCongr h).permCongr π y) : ℕ) = (lam (π (lam.symm x)) : ℕ)
  rw [hfun]
  simp only [Equiv.permCongr_apply, finCongr_apply, finCongr_symm, Fin.cast_cast, hy']
  rfl

theorem run_landauLabP_none {g : ℤ[X]} {a : List (ℚ × ℚ)} {b : ℕ}
    (h : ansLandau O ratNF (fNF g) b = none) : (landauLabP g a b).run O = none := by
  unfold landauLabP
  rw [Prog.run_bind]
  change (match ansLandau O ratNF (fNF g) b with
    | none => pure none
    | some out => _ : GProg (Option (List (Equiv.Perm (Fin g.natDegree))))).run O = none
  rw [h]
  rfl

theorem run_landauLabP_some {g : ℤ[X]} {a : List (ℚ × ℚ)} {b : ℕ} {out : LandauOut}
    (h : ansLandau O ratNF (fNF g) b = some out) :
    (landauLabP g a b).run O = assemble g.natDegree out (out.perms.take b) (out.roots.map fun c =>
      (matchLabelP g a (hornerR (lanPrec g out) c
        ((ansRoots O out.μM (lanPrec g out)).headD (0, 0)))).run O) := by
  unfold landauLabP
  rw [Prog.run_bind]
  change (match ansLandau O ratNF (fNF g) b with
    | none => pure none
    | some out => _ : GProg (Option (List (Equiv.Perm (Fin g.natDegree))))).run O = _
  rw [h]
  simp only [Prog.run_bind, Prog.run_mapM, Prog.run_pure']
  rfl

theorem headD_eq_get {α : Type*} (l : List α) (h : 0 < l.length) (d : α) :
    l.headD d = l.get ⟨0, h⟩ := by
  cases l with
  | nil => simp at h
  | cons w ws => rfl

theorem card_gal_toK_fNF {g : ℤ[X]} (ℓ : Labelling g) :
    Nat.card ((fNF g).toK ratNF).Gal = Nat.card (GalLab g ℓ) := by
  have hS := rootSet_toK_fNF g
  let e₀ : Fin g.natDegree ≃ ((fNF g).toK ratNF).rootSet ℂ :=
    ℓ.trans (Equiv.subtypeEquivRight fun x => by rw [hS])
  have he₀ : ∀ i, (e₀ i : ℂ) = ℓ i := fun i => by simp [e₀]
  have hb := galPermGroup_eq_of_bot (F := ratNF.field) (g := (fNF g).toK ratNF) (p := fQ g)
    ratNF_field (map_toK_fNF g) e₀ ℓ he₀
  rw [Nat.card_congr (galPermGroupEquiv _ ℂ e₀).toEquiv, hb]
  rfl

theorem separable_toK_fNF {g : ℤ[X]} (hsep : (fQ g).Separable) :
    ((fNF g).toK ratNF).Separable := by
  rw [← Polynomial.separable_map (algebraMap ratNF.field ℂ), map_toK_fNF,
    Polynomial.separable_map]
  exact hsep

/-- **Correctness of Landau's algorithm on labelled roots** (for monic `g` separable over `ℚ`). -/
theorem landauLab_spec (hO : Level0Spec O) {g : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling g}
    {b : ℕ} (hs : SepInput g a ℓ) (hb : 1 ≤ b) :
    (Nat.card (GalLab g ℓ) ≤ b → ∃ els, (landauLabP g a b).run O = some els ∧ els.Nodup ∧
        ∀ π, π ∈ els ↔ π ∈ GalLab g ℓ) ∧
      (b < Nat.card (GalLab g ℓ) → (landauLabP g a b).run O = none) := by
  obtain ⟨hm, hsep, hl⟩ := hs
  have hcard := card_gal_toK_fNF ℓ
  obtain ⟨hL1, hL2⟩ := hO.landau ratNF (fNF g) b ratNF_valid (separable_toK_fNF hsep) hb
  refine ⟨fun hle => ?_, fun hlt => run_landauLabP_none (hL2 (by rw [hcard]; exact hlt))⟩
  obtain ⟨out, hout, hspec⟩ := hL1 (by rw [hcard]; exact hle)
  have hspec' := hspec
  obtain ⟨hμm, hμi, -, -, -, -, -, hnd, -⟩ := hspec'
  set P := lanPrec g out
  have hsepμ : (fQ out.μM).Separable := (irreducible_map_rat hμm.isPrimitive hμi).separable
  set rs := ansRoots O out.μM P
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : Fin rs.length ≃ (fQ out.μM).rootSet ℂ,
      ∀ i, ‖toC (rs.get i) - e₂ i‖ < (2 : ℝ) ^ (-(P : ℤ)) := hO.pan out.μM P hμm hsepμ
  have hdeg : 0 < (fQ out.μM).natDegree := (irreducible_map_rat hμm.isPrimitive hμi).natDegree_pos
  have hpos : 0 < rs.length := by
    have h1 : Fintype.card (Fin rs.length) = Fintype.card ((fQ out.μM).rootSet ℂ) :=
      Fintype.card_congr e₂
    rw [card_rootSet_eq_natDegree hsepμ (IsAlgClosed.splits _), Fintype.card_fin] at h1
    omega
  set i₀ : Fin rs.length := ⟨0, hpos⟩
  have hz : rs.headD (0, 0) = rs.get i₀ := headD_eq_get rs hpos _
  set ρ' : ℂ := (e₂ i₀ : ℂ)
  have hρ : ρ' ∈ (fQ out.μM).rootSet ℂ := (e₂ i₀).2
  have hρ' : aeval ρ' (fQ out.μM) = 0 := ((mem_rootSet).1 hρ).2
  obtain ⟨lam, hlam, hmem⟩ := landau_labels hsep ℓ hspec ρ' hρ'
  have hlabs : ∀ r : Fin out.roots.length,
      (out.roots.map fun c => (matchLabelP g a (hornerR P c (rs.headD (0, 0)))).run O).getD r none =
        some (lam r) := by
    intro r
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map]
    have happrox := landau_approx g out hμm (out.roots.get r) (listSize_root_le out r)
      (rs.headD (0, 0)) hρ (by rw [hz]; exact he₂ i₀)
    refine matchLabel_spec' hO ⟨hm, hsep, hl⟩ _ (lam r) fun j hj => ?_
    have hsepij := rootSep hm hsep (ℓ (lam r)).2 (ℓ j).2
      (fun h => hj (ℓ.injective (Subtype.ext h)).symm)
    have hpos' : (0 : ℝ) < ((2 : ℝ) ^ ((polySize g + 1) * g.natDegree ^ 2))⁻¹ := by positivity
    have key : ‖toC (hornerR P (out.roots.get r) (rs.headD (0, 0))) - ℓ (lam r)‖ ≤
        ((2 : ℝ) ^ ((polySize g + 1) * g.natDegree ^ 2))⁻¹ / 8 := by
      rw [hlam r]; exact happrox
    have this : out.roots[(r : ℕ)] = out.roots.get r := rfl
    rw [this]
    linarith
  have hlen : out.perms.length ≤ b := by
    have h := (genGroup_eq_and_card_of_elements (hnd.map lam.permCongr.injective)
      (G := GalLab g ℓ) fun π => by
        constructor
        · rintro hπ
          obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hπ
          exact (hmem σ).1 hσ
        · intro hπ
          refine List.mem_map.2 ⟨lam.permCongr.symm π, (hmem _).2 ?_, Equiv.apply_symm_apply _ _⟩
          rw [Equiv.apply_symm_apply]
          exact hπ).2
    rw [List.length_map] at h
    omega
  rw [run_landauLabP_some hout, List.take_of_length_le hlen, assemble_eq out _ _ lam hlabs]
  refine ⟨_, rfl, hnd.map lam.permCongr.injective, fun π => ?_⟩
  constructor
  · rintro hπ
    obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 hπ
    exact (hmem σ).1 hσ
  · intro hπ
    refine List.mem_map.2 ⟨lam.permCongr.symm π, (hmem _).2 ?_, Equiv.apply_symm_apply _ _⟩
    rw [Equiv.apply_symm_apply]
    exact hπ

end Correct

end GaloisGroups.E2E.Core
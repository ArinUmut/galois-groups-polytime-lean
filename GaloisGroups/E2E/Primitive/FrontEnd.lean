import Mathlib
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Core.ContractsWP1
import GaloisGroups.E2E.Three.Spec2

/-!
# Front-end primitive Galois group branch (`GaloisGroups.E2E.Primitive.FrontEnd`)

Computable front-end branch `frontEndP` for primitive Galois groups, handling:
* small degrees `n ≤ 24` via `Core.landauLabP` with bound `n!`;
* giants `A_n` and `S_n` (`n > 24`) via `Core.giantP` and `giantGens`;
* small-order groups (`|G| ≤ n^8`) via `Core.landauLabP` with bound `n^8`, covering `HS`
  (via `KohlOutBound`, `|G| < n^3 ≤ n^8`), non-standard almost simple groups (via
  `BurnessLiebeckShalev2009`, `b(G) ≤ 7` and `|G| ≤ n^7 ≤ n^8`), and polynomial-order affine
  and almost simple groups;
* `3`-transitive groups (`n > 24`) via `algA3`.

All branches are QRH-free and proved at polynomial oracle cost `K * (inSize f a + 2) ^ K`
under `Level0Spec O` and `AnsSizeBound O`.
-/

namespace GaloisGroups.E2E.Primitive

open Polynomial Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ### Computable front-end program -/

/-- **Front-end primitive Galois group branch**: handles `n ≤ 24` via `Core.landauLabP` with
bound `n!`, giants `A_n` / `S_n` via `Core.giantP` and `giantGens`, groups of order at most
`n^8` via `Core.landauLabP`, and `3`-transitive groups via `algA3`.

Uncharged local steps:
* degree comparison `f.natDegree ≤ 24` and `f.natDegree.factorial` (`n ≤ 24`, at most `24`
  multiplications);
* `f.natDegree ^ 8` (`3` squarings);
* `giantGens f.natDegree gt.2` when `gt.1 = true` (`O(n^2)` or `O(n^4)` permutation tables);
* matching on the `Option` answers and those listed in `Core.landauLabP`, `Core.giantP`, and
  `algA3`. -/
def frontEndP : BranchProg := fun f a => do
  if f.natDegree ≤ 24 then
    Core.landauLabP f a f.natDegree.factorial
  else do
    let gt ← Core.giantP f a
    if gt.1 then
      pure (some (giantGens f.natDegree gt.2))
    else do
      let o8 ← Core.landauLabP f a (f.natDegree ^ 8)
      match o8 with
      | some gens => pure (some gens)
      | none => algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a

/-- `PrimProg` wrapper returning the computed generators (or `[]` on `none`).

Uncharged local steps: `Option.getD` on the result of `frontEndP` (constant) and those of
`frontEndP`. -/
def frontEndPrimP : PrimProg := fun f a => do
  let r ← frontEndP f a
  pure (r.getD [])

noncomputable section

/-! ### Group-theoretic order bounds (`HasBaseSizeLE`, non-standard `AS`, `HS`) -/

section GroupBounds

/-- A base of size `b` bounds the group order by `|Ω|^b`. -/
theorem card_le_pow_of_hasBaseSizeLE {Ω : Type*} [Fintype Ω]
    {G : Subgroup (Perm Ω)} {b : ℕ} (hb : HasBaseSizeLE G b) :
    Nat.card G ≤ Fintype.card Ω ^ b := by
  obtain ⟨B, hB⟩ := hb
  let evalB : G → (Fin b → Ω) := fun g i => (g : Perm Ω) (B i)
  have hinj : Function.Injective evalB := by
    intro g₁ g₂ h
    have hfix : ∀ i : Fin b, ((g₂⁻¹ * g₁ : G) : Perm Ω) (B i) = B i := fun i => by
      have hi := congrFun h i
      dsimp only [evalB] at hi
      rw [Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply, hi, perm_inv_apply_self]
    have h1 : ((g₂⁻¹ * g₁ : G) : Perm Ω) = 1 := hB _ (g₂⁻¹ * g₁).2 hfix
    exact (inv_mul_eq_one.1 (Subtype.ext h1)).symm
  have hle := Nat.card_le_card_of_injective evalB hinj
  simpa [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] using hle

/-- Non-standard almost simple primitive groups have order at most `|Ω|^7`
(Burness–Liebeck–Shalev 2009). -/
theorem card_le_pow_seven_of_nonstandardAS (hPrimLit : PrimitiveLiterature)
    {Ω : Type} [Fintype Ω] [DecidableEq Ω] {G : Subgroup (Perm Ω)}
    (hprim : IsPreprimitive G Ω) (hAS : IsAlmostSimple G) (hnotStd : ¬ IsStandardAS G) :
    Nat.card G ≤ Fintype.card Ω ^ 7 :=
  card_le_pow_of_hasBaseSizeLE (hPrimLit.burnessBase Ω G hprim hAS hnotStd)

private theorem two_mul_lt_two_pow {k : ℕ} (hk : 3 ≤ k) : 2 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h8 : 8 ≤ 2 ^ k := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    rw [pow_succ]
    omega

/-- The holomorph `T ⋊ Aut(T)` has order at most `|T| * |Aut(T)|`. -/
theorem card_holomorphPerm_le (T : Type) [Group T] [Finite T] :
    Nat.card (holomorphPerm T) ≤ Nat.card T * Nat.card (MulAut T) := by
  let f : T × MulAut T → holomorphPerm T := fun p =>
    ⟨{ toFun := fun x => p.1 * p.2 x
       invFun := fun x => p.2.symm (p.1⁻¹ * x)
       left_inv := fun x => by simp
       right_inv := fun x => by simp },
     ⟨p.1, p.2, fun _ => rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨π, t, α, hπ⟩
    refine ⟨(t, α), Subtype.ext (Equiv.ext fun x => ?_)⟩
    exact (hπ x).symm
  have : Finite (MulAut T) :=
    Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  have hle := Nat.card_le_card_of_surjective f hsurj
  rwa [Nat.card_prod] at hle

/-- Groups of O'Nan–Scott type `HS` have order strictly less than `|Ω|^3` (Kohl 2003). -/
theorem card_lt_pow_three_of_isHSType (hPrimLit : PrimitiveLiterature)
    {Ω : Type*} [Fintype Ω] {G : Subgroup (Perm Ω)} (hHS : IsHSType G) :
    Nat.card G < Fintype.card Ω ^ 3 := by
  obtain ⟨T, hGrp, hFin, hDec, hSimple, ⟨x, y, hxy⟩, ι, -, -, hHol⟩ := hHS
  let _ : Group T := hGrp
  let _ : Fintype T := hFin
  let _ : DecidableEq T := hDec
  have : Finite (MulAut T) :=
    Finite.of_injective (fun α : MulAut T => (α : T → T)) DFunLike.coe_injective
  obtain ⟨h60, -, hOut⟩ := hPrimLit.kohl T hSimple ⟨x, y, hxy⟩
  have hT_eq : Nat.card T = Fintype.card Ω :=
    (Nat.card_congr ι.symm).trans Nat.card_eq_fintype_card
  set n := Nat.card T
  have hlog5 : 5 ≤ Nat.log 2 n := by
    rw [Nat.le_log_iff_pow_le (by norm_num) (by omega)]
    omega
  have hOut_real : (Nat.card (MulAut T ⧸ innAut T) : ℝ) < 2 * ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt_pow : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
    have hlog_lt : Real.logb 2 (n : ℝ) < ((Nat.log 2 n + 1 : ℕ) : ℝ) := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hn_pos, Real.rpow_natCast]
      exact hlt_pow
    exact hOut.trans (by linarith)
  have hOut_nat : Nat.card (MulAut T ⧸ innAut T) < 2 * (Nat.log 2 n + 1) := by
    exact_mod_cast hOut_real
  have h2log : 2 * (Nat.log 2 n + 1) < n := by
    have hpow : 2 * (Nat.log 2 n - 1) < 2 ^ (Nat.log 2 n - 1) :=
      two_mul_lt_two_pow (by omega)
    have hk : 2 * (Nat.log 2 n + 1) < 2 ^ Nat.log 2 n := by
      rw [show Nat.log 2 n = (Nat.log 2 n - 1) + 1 by omega, pow_succ']
      omega
    exact hk.trans_le (Nat.pow_log_le_self 2 (by omega))
  have hOut_lt : Nat.card (MulAut T ⧸ innAut T) < n := hOut_nat.trans h2log
  have hinn_le : Nat.card (innAut T) ≤ n :=
    Nat.card_le_card_of_surjective (innAutHom T).rangeRestrict
      (innAutHom T).rangeRestrict_surjective
  have hAut_eq : Nat.card (MulAut T) = Nat.card (MulAut T ⧸ innAut T) * Nat.card (innAut T) := by
    rw [← Subgroup.index_eq_card, Subgroup.index_mul_card]
  have hAut_lt : Nat.card (MulAut T) < n * n := by
    rw [hAut_eq]
    have hq_le : Nat.card (MulAut T ⧸ innAut T) ≤ n - 1 := by omega
    calc Nat.card (MulAut T ⧸ innAut T) * Nat.card (innAut T)
        ≤ (n - 1) * n := Nat.mul_le_mul hq_le hinn_le
      _ < n * n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hG_eq : Nat.card G = Nat.card (G.map (permCongrHom ι).toMonoidHom) :=
    (Subgroup.card_map_of_injective (permCongrHom ι).injective).symm
  have hG_le : Nat.card G ≤ Nat.card (holomorphPerm T) := by
    rw [hG_eq]
    exact Subgroup.card_le_of_le hHol
  have hHolo_lt : Nat.card (holomorphPerm T) < n ^ 3 := by
    calc Nat.card (holomorphPerm T)
        ≤ n * Nat.card (MulAut T) := card_holomorphPerm_le T
      _ < n * (n * n) := Nat.mul_lt_mul_of_pos_left hAut_lt (by omega)
      _ = n ^ 3 := by ring
  rw [← hT_eq]
  exact hG_le.trans_lt hHolo_lt

end GroupBounds

/-! ### Soundness and completeness of `frontEndP` -/

section Correct

variable {O : GOracle}

private theorem natDegree_pos_of_goodInput {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) : 1 ≤ f.natDegree := by
  have hirr := irreducible_map_rat hg.1.isPrimitive hg.2.1
  have hpos := hirr.natDegree_pos
  have hdeg : (fQ f).natDegree = f.natDegree := hg.1.natDegree_map (Int.castRingHom ℚ)
  rw [hdeg] at hpos
  omega

private theorem card_galLab_le_factorial {f : ℤ[X]} (ℓ : Labelling f) :
    Nat.card (GalLab f ℓ) ≤ f.natDegree.factorial := by
  calc Nat.card (GalLab f ℓ) ≤ Nat.card (Perm (Fin f.natDegree)) := Subgroup.card_le_card_group _
    _ = f.natDegree.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Soundness of `frontEndP`**: any `some gens` output on `GoodInput` generates `GalLab f ℓ`. -/
theorem frontEndP_sound (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {gens : List (Perm (Fin f.natDegree))} (hrun : (frontEndP f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have hL := (Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ
  by_cases h24 : f.natDegree ≤ 24
  · unfold frontEndP at hrun
    simp only [h24, ↓reduceIte] at hrun
    obtain ⟨els, hels, hgen⟩ := (hL f.natDegree.factorial hg (Nat.factorial_pos _)).1
      (card_galLab_le_factorial ℓ)
    rw [hels, Option.some.injEq] at hrun
    exact hrun ▸ hgen
  · unfold frontEndP at hrun
    simp only [h24, ↓reduceIte, Prog.run_bind] at hrun
    have hgt := (Core.giantP_isGiantTestAlg O hO).1 hLit.sixTransitive f a ℓ hg (by omega)
    by_cases hg1 : ((Core.giantP f a).run O).1 = true
    · simp only [hg1, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hrun
      subst hrun
      exact genGroup_giantGens (by omega) (GalLab f ℓ) (hgt.1.1 hg1) _ hgt.2
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
      have hb8 : 1 ≤ f.natDegree ^ 8 := Nat.one_le_pow _ _ (by omega)
      cases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
      | some els =>
        rw [ho8] at hrun
        simp only [Prog.run_pure', Option.some.injEq] at hrun
        subst hrun
        have hle : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 := by
          by_contra hlt
          have hnone := (hL (f.natDegree ^ 8) hg hb8).2 (Nat.lt_of_not_ge hlt)
          rw [ho8] at hnone
          exact absurd hnone (by simp)
        obtain ⟨els', hels', hgen⟩ := (hL (f.natDegree ^ 8) hg hb8).1 hle
        rw [hels', Option.some.injEq] at ho8
        exact ho8 ▸ hgen
      | none =>
        rw [ho8] at hrun
        have hA3 := algA3_isA3BranchAlg Core.stabOrbP_isStabOrbitsAlg
          Core.tupleOrbP_isResolventTupleOrbitsAlg Core.giantP_isGiantTestAlg
          Core.landauLabP_isLandauLabAlg hLit.heringEven
        obtain ⟨hyes, hno⟩ := (hA3 O hO).1 hLit f a ℓ hg
        by_cases h3 : IsKTransitiveGal f 3
        · obtain ⟨gens', hrun', hgen'⟩ := hyes h3
          change (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).run O =
            some gens at hrun
          rw [hrun', Option.some.injEq] at hrun
          exact hrun ▸ hgen'
        · exfalso
          change (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).run O =
            some gens at hrun
          rw [hno h3] at hrun
          exact absurd hrun (by simp)

/-- Completeness for degree `n ≤ 24`. -/
theorem frontEndP_complete_of_deg_le (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ) (h24 : f.natDegree ≤ 24) :
    ∃ gens, (frontEndP f a).run O = some gens := by
  unfold frontEndP
  simp only [h24, ↓reduceIte]
  obtain ⟨els, hels, -⟩ :=
    ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ f.natDegree.factorial hg
      (Nat.factorial_pos _)).1 (card_galLab_le_factorial ℓ)
  exact ⟨els, hels⟩

/-- Completeness for giants `A_n` / `S_n`. -/
theorem frontEndP_complete_of_isGiant (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hgiant : IsGiant (GalLab f ℓ)) :
    ∃ gens, (frontEndP f a).run O = some gens := by
  by_cases h24 : f.natDegree ≤ 24
  · exact frontEndP_complete_of_deg_le hO hg h24
  · unfold frontEndP
    have hgt := (Core.giantP_isGiantTestAlg O hO).1 hLit.sixTransitive f a ℓ hg (by omega)
    simp only [h24, ↓reduceIte, Prog.run_bind, hgt.1.2 hgiant, Prog.run_pure']
    exact ⟨_, rfl⟩

/-- Completeness for `|G| ≤ n^8`. -/
theorem frontEndP_complete_of_card_le (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hord : Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8) :
    ∃ gens, (frontEndP f a).run O = some gens := by
  by_cases h24 : f.natDegree ≤ 24
  · exact frontEndP_complete_of_deg_le hO hg h24
  · unfold frontEndP
    simp only [h24, ↓reduceIte, Prog.run_bind]
    by_cases hg1 : ((Core.giantP f a).run O).1 = true
    · simp only [hg1, ↓reduceIte, Prog.run_pure']
      exact ⟨_, rfl⟩
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
      have hb8 : 1 ≤ f.natDegree ^ 8 := Nat.one_le_pow _ _ (by omega)
      obtain ⟨els, hels, -⟩ :=
        ((Core.landauLabP_isLandauLabAlg O hO).1 f a ℓ (f.natDegree ^ 8) hg hb8).1 hord
      rw [hels]
      exact ⟨els, rfl⟩

/-- Completeness for `3`-transitive groups. -/
theorem frontEndP_complete_of_threeTrans (hO : Level0Spec O) (hLit : Literature) {f : ℤ[X]}
    {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (h3 : IsKTransitiveGal f 3) :
    ∃ gens, (frontEndP f a).run O = some gens := by
  by_cases h24 : f.natDegree ≤ 24
  · exact frontEndP_complete_of_deg_le hO hg h24
  · unfold frontEndP
    simp only [h24, ↓reduceIte, Prog.run_bind]
    by_cases hg1 : ((Core.giantP f a).run O).1 = true
    · simp only [hg1, ↓reduceIte, Prog.run_pure']
      exact ⟨_, rfl⟩
    · simp only [hg1, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
      cases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
      | some els =>
        exact ⟨els, rfl⟩
      | none =>
        have hA3 := algA3_isA3BranchAlg Core.stabOrbP_isStabOrbitsAlg
          Core.tupleOrbP_isResolventTupleOrbitsAlg Core.giantP_isGiantTestAlg
          Core.landauLabP_isLandauLabAlg hLit.heringEven
        obtain ⟨gens, hrun, -⟩ := ((hA3 O hO).1 hLit f a ℓ hg).1 h3
        exact ⟨gens, hrun⟩

end Correct

/-! ### Polynomial oracle cost bound -/

section Cost

variable {O : GOracle}

theorem frontEndP_cost_le (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (frontEndP f a).cost O ≤
      (if f.natDegree ≤ 24 then (Core.landauLabP f a f.natDegree.factorial).cost O else 0) +
      (Core.giantP f a).cost O +
      (Core.landauLabP f a (f.natDegree ^ 8)).cost O +
      (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).cost O := by
  unfold frontEndP
  by_cases h24 : f.natDegree ≤ 24
  · simp only [h24, ↓reduceIte]
    omega
  · simp only [h24, ↓reduceIte, Prog.cost_bind]
    split_ifs
    · simp only [Prog.cost_pure', add_zero]
      omega
    · simp only [Prog.cost_bind]
      cases (Core.landauLabP f a (f.natDegree ^ 8)).run O with
      | some _ => simp only [Prog.cost_pure', add_zero]; omega
      | none => dsimp only; omega

/-- **Polynomial oracle cost of `frontEndP`**: at most `K * (inSize f a + 2) ^ K` under
`Level0Spec O` and `AnsSizeBound O`. -/
theorem frontEndP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (frontEndP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨KL, hKL⟩ := (Core.landauLabP_isLandauLabAlg O hO).2 hA
  obtain ⟨KG, hKG⟩ := (Core.giantP_isGiantTestAlg O hO).2 hA
  obtain ⟨KA, hKA⟩ := algA3_cost O ((Core.stabOrbP_isStabOrbitsAlg O hO).2 hA)
    ((Core.tupleOrbP_isResolventTupleOrbitsAlg O hO).2 hA)
    ((Core.giantP_isGiantTestAlg O hO).2 hA)
    ((Core.landauLabP_isLandauLabAlg O hO).2 hA)
  set c24 := Nat.factorial 24 + 1
  set E := max KL (max KG (max (8 * KL) KA))
  set C := KL * c24 ^ KL + KG * 2 ^ KG + KL * 2 ^ KL + KA + E
  refine ⟨C, fun f a => ?_⟩
  set X := inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  have hnX : f.natDegree ≤ X := (Core.natDegree_le_polySize f).trans (by unfold X inSize; omega)
  have ht24 : (if f.natDegree ≤ 24 then (Core.landauLabP f a f.natDegree.factorial).cost O else 0) ≤
      KL * c24 ^ KL * X ^ E := by
    split_ifs with h24
    · have hfac : f.natDegree.factorial ≤ Nat.factorial 24 := Nat.factorial_le h24
      have harg : f.natDegree.factorial + inSize f a + 2 ≤ c24 * X := by
        unfold c24 X
        nlinarith
      calc (Core.landauLabP f a f.natDegree.factorial).cost O
          ≤ KL * (f.natDegree.factorial + inSize f a + 2) ^ KL := hKL f a _
        _ ≤ KL * (c24 * X) ^ KL := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
        _ = KL * c24 ^ KL * X ^ KL := by rw [mul_pow, mul_assoc]
        _ ≤ KL * c24 ^ KL * X ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
    · exact Nat.zero_le _
  have htg : (Core.giantP f a).cost O ≤ KG * 2 ^ KG * X ^ E := by
    have harg : f.natDegree + inSize f a + 2 ≤ 2 * X := by unfold X; omega
    calc (Core.giantP f a).cost O
        ≤ KG * (f.natDegree + inSize f a + 2) ^ KG := hKG f a
      _ ≤ KG * (2 * X) ^ KG := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = KG * 2 ^ KG * X ^ KG := by rw [mul_pow, mul_assoc]
      _ ≤ KG * 2 ^ KG * X ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
  have ht8 : (Core.landauLabP f a (f.natDegree ^ 8)).cost O ≤ KL * 2 ^ KL * X ^ E := by
    have hn8 : f.natDegree ^ 8 ≤ X ^ 8 := Nat.pow_le_pow_left hnX 8
    have hX8 : X ≤ X ^ 8 := Nat.le_self_pow (by omega) _
    have harg : f.natDegree ^ 8 + inSize f a + 2 ≤ 2 * X ^ 8 := by
      change f.natDegree ^ 8 + X ≤ 2 * X ^ 8
      omega
    calc (Core.landauLabP f a (f.natDegree ^ 8)).cost O
        ≤ KL * (f.natDegree ^ 8 + inSize f a + 2) ^ KL := hKL f a _
      _ ≤ KL * (2 * X ^ 8) ^ KL := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = KL * 2 ^ KL * X ^ (8 * KL) := by rw [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ KL * 2 ^ KL * X ^ E := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
  have hta3 : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP f a).cost O ≤
      KA * X ^ E :=
    (hKA f a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega)))
  have hsum := frontEndP_cost_le (O := O) f a
  have hC : C * X ^ E = KL * c24 ^ KL * X ^ E + KG * 2 ^ KG * X ^ E +
      KL * 2 ^ KL * X ^ E + KA * X ^ E + E * X ^ E := by
    simp only [C]; ring
  have hCE : C * X ^ E ≤ C * X ^ C :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
  omega

theorem frontEndPrimP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (frontEndPrimP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K, hK⟩ := frontEndP_cost hO hA
  refine ⟨K, fun f a => ?_⟩
  simpa [frontEndPrimP] using hK f a

end Cost

/-! ### Discharged `Spec.lean` contracts -/

section Contracts

/-- Front-end covered primitive subfamily (QRH-free): `HS`, giants, `3`-transitive, degree
`≤ 24`, order `≤ n^8`, and non-standard almost simple groups. -/
def FrontEndCovered (f : ℤ[X]) (ℓ : Labelling f) : Prop :=
  IsHSType (GalLab f ℓ) ∨
  IsGiant (GalLab f ℓ) ∨
  IsKTransitiveGal f 3 ∨
  f.natDegree ≤ 24 ∨
  Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 ∨
  (IsAlmostSimple (GalLab f ℓ) ∧ ¬ IsStandardAS (GalLab f ℓ))

/-- Completeness of `frontEndP` on any primitive input in `FrontEndCovered`. -/
theorem frontEndP_complete_of_covered {O : GOracle} (hO : Level0Spec O) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) (hcov : FrontEndCovered f ℓ) :
    ∃ gens, (frontEndP f a).run O = some gens := by
  have hn1 : 1 ≤ f.natDegree := natDegree_pos_of_goodInput hg
  rcases hcov with hHS | hGiant | h3 | h24 | hOrd | ⟨hAS, hnotStd⟩
  · have h3lt := card_lt_pow_three_of_isHSType hPrimLit hHS
    have hpow : Fintype.card (Fin f.natDegree) ^ 3 ≤ f.natDegree ^ 8 := by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right hn1 (by omega)
    exact frontEndP_complete_of_card_le hO hg (h3lt.le.trans hpow)
  · exact frontEndP_complete_of_isGiant hO hLit hg hGiant
  · exact frontEndP_complete_of_threeTrans hO hLit hg h3
  · exact frontEndP_complete_of_deg_le hO hg h24
  · exact frontEndP_complete_of_card_le hO hg hOrd
  · have hpp : IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) := (isPrimitiveGal_iff ℓ).1 hprim
    have h7 := card_le_pow_seven_of_nonstandardAS hPrimLit hpp hAS hnotStd
    have hpow : Fintype.card (Fin f.natDegree) ^ 7 ≤ f.natDegree ^ 8 := by
      rw [Fintype.card_fin]
      exact Nat.pow_le_pow_right hn1 (by omega)
    exact frontEndP_complete_of_card_le hO hg (h7.trans hpow)

/-- **Contract `IsHSBranchAlg` (`Spec.lean`)** for `frontEndP` (QRH-free, via Kohl 2003). -/
theorem frontEndP_isHSBranchAlg : IsHSBranchAlg frontEndP := fun _ hO =>
  ⟨fun hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun hHS => frontEndP_complete_of_covered hO hLit hPrimLit hg hprim (Or.inl hHS)⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsASBranchQRHFreeAlg` (`Spec.lean`)** for `frontEndP` on giants, `3`-transitive
groups, degree `≤ 24`, polynomial order `|G| ≤ n^8`, and non-standard `AS` (`b(G) ≤ 7`). -/
theorem frontEndP_isASBranchQRHFreeAlg :
    IsASBranchQRHFreeAlg
      (fun f ℓ => IsGiant (GalLab f ℓ) ∨ IsKTransitiveGal f 3 ∨ f.natDegree ≤ 24 ∨
        Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8 ∨ ¬ IsStandardAS (GalLab f ℓ))
      frontEndP := fun _ hO =>
  ⟨fun _ hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun hAS hsub => by
      refine frontEndP_complete_of_covered hO hLit hPrimLit hg hprim ?_
      rcases hsub with hG | h3 | h24 | hOrd | hnotStd
      · exact Or.inr (Or.inl hG)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h24)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOrd))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hAS, hnotStd⟩))))⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsASBranchQRHFreeAlg` (`Spec.lean`)** for giants. -/
theorem frontEndP_isASBranchQRHFreeAlg_giant :
    IsASBranchQRHFreeAlg (fun _ ℓ => IsGiant (GalLab _ ℓ)) frontEndP := fun _ hO =>
  ⟨fun _ hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun _ hG => frontEndP_complete_of_covered hO hLit hPrimLit hg hprim (Or.inr (Or.inl hG))⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsASBranchQRHFreeAlg` (`Spec.lean`)** for `3`-transitive groups. -/
theorem frontEndP_isASBranchQRHFreeAlg_threeTrans :
    IsASBranchQRHFreeAlg (fun f _ => IsKTransitiveGal f 3) frontEndP := fun _ hO =>
  ⟨fun _ hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun _ h3 => frontEndP_complete_of_covered hO hLit hPrimLit hg hprim
       (Or.inr (Or.inr (Or.inl h3)))⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsASBranchQRHFreeAlg` (`Spec.lean`)** for small degree `n ≤ 24`. -/
theorem frontEndP_isASBranchQRHFreeAlg_smallDeg :
    IsASBranchQRHFreeAlg (fun f _ => f.natDegree ≤ 24) frontEndP := fun _ hO =>
  ⟨fun _ hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun _ h24 => frontEndP_complete_of_covered hO hLit hPrimLit hg hprim
       (Or.inr (Or.inr (Or.inr (Or.inl h24))))⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsASBranchQRHFreeAlg` (`Spec.lean`)** for non-standard `AS` (`b(G) ≤ 7`). -/
theorem frontEndP_isASBranchQRHFreeAlg_nonStandard :
    IsASBranchQRHFreeAlg (fun _ ℓ => ¬ IsStandardAS (GalLab _ ℓ)) frontEndP := fun _ hO =>
  ⟨fun _ hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun hAS hnotStd => frontEndP_complete_of_covered hO hLit hPrimLit hg hprim
       (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hAS, hnotStd⟩)))))⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsHABranchQRHFreeAlg` (`Spec.lean`)** for polynomial-order affine groups
(`|G| ≤ n^8`). -/
theorem frontEndP_isHABranchQRHFreeAlg_polyOrder :
    IsHABranchQRHFreeAlg (fun f ℓ => Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8) frontEndP :=
  fun _ hO =>
  ⟨fun hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun _ hOrd => frontEndP_complete_of_covered hO hLit hPrimLit hg hprim
       (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOrd)))))⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsHABranchQRHFreeAlg` (`Spec.lean`)** for affine groups covered by `frontEndP`
(giants, `3`-transitive, degree `≤ 24`, or polynomial order `|G| ≤ n^8`). -/
theorem frontEndP_isHABranchQRHFreeAlg :
    IsHABranchQRHFreeAlg
      (fun f ℓ => IsGiant (GalLab f ℓ) ∨ IsKTransitiveGal f 3 ∨ f.natDegree ≤ 24 ∨
        Nat.card (GalLab f ℓ) ≤ f.natDegree ^ 8)
      frontEndP := fun _ hO =>
  ⟨fun hLit hPrimLit _ _ _ hg hprim =>
    ⟨fun _ hrun => frontEndP_sound hO hLit hg hrun,
     fun _ hsub => by
      refine frontEndP_complete_of_covered hO hLit hPrimLit hg hprim ?_
      rcases hsub with hG | h3 | h24 | hOrd
      · exact Or.inr (Or.inl hG)
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h24)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hOrd))))⟩,
   fun hA => frontEndP_cost hO hA⟩

/-- **Contract `IsPrimitivePolyQRHFreeOn` (`Spec.lean`)** for `frontEndPrimP` on
`FrontEndCovered`. -/
theorem frontEndPrimP_isPrimitivePolyQRHFreeOn :
    IsPrimitivePolyQRHFreeOn FrontEndCovered frontEndPrimP := by
  intro _ _ hLit hPrimLit O hO
  refine ⟨fun f a ℓ hg hprim hcov => ?_, fun hA => frontEndPrimP_cost hO hA⟩
  obtain ⟨gens, hrun⟩ := frontEndP_complete_of_covered hO hLit hPrimLit hg hprim hcov
  have hgen := frontEndP_sound hO hLit hg hrun
  simpa [frontEndPrimP, hrun] using hgen

end Contracts

end

end GaloisGroups.E2E.Primitive

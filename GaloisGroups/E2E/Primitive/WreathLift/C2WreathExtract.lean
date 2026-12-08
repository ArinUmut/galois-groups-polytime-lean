import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.RelNF
import GaloisGroups.E2E.Primitive.SymPolyNF
import GaloisGroups.E2E.CameronGalois.ProgUtil
import GaloisGroups.E2E.CameronGalois.ThreeCycles
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.HomMuP

/-!
# Direct `C₂ ≀ H` Wreath Extraction (`C2WreathExtract`)

Implements `WreathCandidate`, `wrToFinPerm`, `altBaseGens`, `liftC2CharacterGens`,
and `c2WreathExtractP` along with `c2WreathExtractP_spec` and `cost_c2WreathExtractP`
(`Extraction_and_V.md` §1.3, Prop 1.2).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Polynomial IntermediateField Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

section C2Extraction

/-- Candidate subgroup of `S_m ≀ H ≤ Perm (Fin (m * r))` produced by `c2WreathExtractP`. -/
structure WreathCandidate (m r : ℕ) : Type where
  topChar : List ℕ
  gens : List (Perm (Fin (m * r)))
  deriving DecidableEq

/-- Coordinate-first block action `Wr m r →* Perm (Fin r × Fin m)`. -/
def wrBlockHom (m r : ℕ) : Wr m r →* Perm (Fin r × Fin m) where
  toFun w :=
    { toFun := Wr.blockAct w
      invFun := Wr.blockAct w⁻¹
      left_inv := fun p => by rw [← Wr.blockAct_mul, inv_mul_cancel, Wr.blockAct_one]
      right_inv := fun p => by rw [← Wr.blockAct_mul, mul_inv_cancel, Wr.blockAct_one] }
  map_one' := by ext p <;> rfl
  map_mul' a b := by
    ext p <;> simp [Perm.mul_apply, Wr.blockAct_mul]

/-- Canonical point-first block embedding `S_m ≀ S_r →* Perm (Fin (m * r))` via `finProdFinEquiv`. -/
def wrToFinPerm {m r : ℕ} (w : Wr m r) : Perm (Fin (m * r)) :=
  ((Equiv.prodComm (Fin r) (Fin m)).trans (finProdFinEquiv (m := m) (n := r))).permCongr
    (wrBlockHom m r w)

/-- Generators of `A_m^r ≤ Perm (Fin (m * r))` obtained by embedding `threeCyclesL m` into
each of the `r` blocks of size `m`. -/
def altBaseGens (m r : ℕ) : List (Perm (Fin (m * r))) :=
  (List.finRange r).flatMap fun blk =>
    (threeCyclesL m).map fun τ =>
      wrToFinPerm ⟨fun j => if j = blk then τ else 1, 1⟩

/-- Lift a sign-character tuple `χ : List ℕ` (length `reds.length`) and top generators
`reds : List (Perm (Fin r))` into `Perm (Fin (m * r))`, then adjoin `altBaseGens m r`. -/
def liftC2CharacterGens (m r : ℕ) (reds : List (Perm (Fin r))) (χ : List ℕ) :
    List (Perm (Fin (m * r))) :=
  let topLifts : List (Perm (Fin (m * r))) :=
    (reds.zip χ).map fun pr =>
      let ε : ℤˣ := if pr.2 % 2 = 1 then -1 else 1
      wrToFinPerm ⟨fun _ => signPerm m ε, pr.1⟩
  topLifts ++ altBaseGens m r

/-- Direct `C₂ ≀ H` wreath extraction (`Extraction_and_V.md` §1.3, Prop 1.2):
1. Interpolates the discriminant/quadratic resolvent `resPoly ∈ K[X]` via `SymPolyNF.symPolyNFP`.
2. Enumerates characters `χ ∈ Hom(H, ZMod 2)` via `homMuPP r 2 H_gens` (`≤ 2^{r-1} + 1`).
3. Tests quadratic character splitting via `nfSquareTestP` on `resPoly.headD [1]` over `K`, and
   constructs explicit generator lists in `Perm (Fin (m * r))` via `liftC2CharacterGens`. -/
def c2WreathExtractP (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData)
    (m r : ℕ) (H_gens : List (Perm (Fin r)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) :
    GProg (List (WreathCandidate m r)) := do
  let resPoly ← symPolyNFP f a K conjPairs
  let homs ← homMuPP r 2 H_gens
  let leadCoeff : List ℚ := resPoly.headD [1]
  let isSq ← nfSquareTestP K leadCoeff
  stepsLinP ((homs.homVecs.length + 1) * (homs.reds.length + 1) * (m ^ 3 * r + m * r + 1) + 1)
  let cands := homs.homVecs.filterMap fun χ =>
    if !isSq && χ.all (fun b => b % 2 = 0) then none
    else some ⟨χ, liftC2CharacterGens m r homs.reds χ⟩
  pure cands

end C2Extraction

section ComputabilityChecks

#assert_computable GaloisGroups.E2E.Primitive.wrBlockHom
#assert_computable GaloisGroups.E2E.Primitive.wrToFinPerm
#assert_computable GaloisGroups.E2E.Primitive.c2WreathExtractP

end ComputabilityChecks

section SpecsAndCosts

theorem wrToFinPerm_one (m r : ℕ) : wrToFinPerm (1 : Wr m r) = 1 := by
  unfold wrToFinPerm
  rw [map_one (wrBlockHom m r)]
  ext i
  simp [Nat.mod_add_div]

theorem wrToFinPerm_mul {m r : ℕ} (w₁ w₂ : Wr m r) :
    wrToFinPerm (w₁ * w₂) = wrToFinPerm w₁ * wrToFinPerm w₂ := by
  simp [wrToFinPerm, map_mul]

theorem altBaseGens_subset_altBase (m r : ℕ) :
    ∀ τ ∈ altBaseGens m r, ∃ w ∈ Wr.altBase m r, wrToFinPerm w = τ := by
  intro τ hτ
  simp only [altBaseGens, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map] at hτ
  obtain ⟨blk, σ, hσ, rfl⟩ := hτ
  refine ⟨⟨fun j => if j = blk then σ else 1, 1⟩, ?_, rfl⟩
  rw [Wr.mem_altBase]
  refine ⟨rfl, fun j => ?_⟩
  dsimp only
  split_ifs
  · have h3 : σ.IsThreeCycle := mem_threeCyclesL.1 hσ
    exact Equiv.Perm.mem_alternatingGroup.2 h3.sign
  · exact Subgroup.one_mem _

theorem c2WreathExtractP_spec (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData)
    (m r : ℕ) (H_gens : List (Perm (Fin r)))
    (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))) :
    let cands := (c2WreathExtractP f a K m r H_gens conjPairs).run O
    cands.length ≤ 2 ^ (r - 1) + 1 ∧
    ∀ cand ∈ cands,
      (∀ τ ∈ altBaseGens m r, τ ∈ cand.gens) ∧
      cand.topChar ∈ ((homMuPP r 2 H_gens).run O).homVecs := by
  intro cands
  simp only [cands, c2WreathExtractP, Prog.run_bind, Prog.run_pure']
  set homs := (homMuPP r 2 H_gens).run O
  have hhom_len := (homMuPP_spec O r 2 H_gens).2.2.2.2.2.2.1
  refine ⟨?_, fun cand hcand => ?_⟩
  · exact (List.length_filterMap_le _ _).trans hhom_len
  · rw [List.mem_filterMap] at hcand
    obtain ⟨χ, hχ, hif⟩ := hcand
    split_ifs at hif
    cases hif
    exact ⟨fun τ hτ => List.mem_append_right _ hτ, hχ⟩

private lemma c2_nfSquareTestP_cost_le (O : GOracle) {K₀ C N : ℕ}
    (hK₀ : ∀ q : Query, O.cost q ≤ K₀ * (q.size + 2) ^ K₀)
    (hK₀C : K₀ ≤ C) (hC2 : 2 ≤ C) (hN1 : 1 ≤ N) (hN2 : 2 ≤ N)
    (K : NFData) (leadCoeff : List ℚ)
    (hK : K.size ≤ N) (hl : listSize leadCoeff ≤ C * N ^ C + 4) :
    (nfSquareTestP K leadCoeff).cost O ≤ C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by
  unfold nfSquareTestP TowersField.squareTestNF
  refine (cost_le_of_allQ_size O hK₀ _ (S := 3 * C * N ^ C + 20) ?_).trans ?_
  · simp only [allQ_bind, allQ_ask, allQ_pure, and_true, Query.size]
    have hsq_sz : (TowersField.sqPoly leadCoeff).size ≤ 2 * listSize leadCoeff + 12 := by
      have hneg_sz : listSize (TowersField.negList leadCoeff) = listSize leadCoeff := by
        simp only [TowersField.negList, listSize, List.map_map]
        refine congrArg (fun l : List ℕ => l.sum + 1) (List.map_congr_left fun q _ => ?_)
        simp [ratSize, Rat.neg_num, Rat.neg_den, bitLen, Int.natAbs_neg]
      simp only [TowersField.sqPoly, NFPoly.size, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hneg_sz]
      have hls0 : listSize ([] : List ℚ) = 1 := rfl
      have hls1 : listSize ([1] : List ℚ) = 5 := by simp [listSize, ratSize, bitLen]
      omega
    have hN_C : N ≤ N ^ C := Nat.le_self_pow (by omega) N
    have h1_NC : 1 ≤ N ^ C := Nat.one_le_pow _ _ hN1
    have hNC_C : N ^ C ≤ C * N ^ C := Nat.le_mul_of_pos_left _ (by omega)
    have hK_NC : K.size ≤ C * N ^ C := hK.trans (hN_C.trans hNC_C)
    calc K.size + (TowersField.sqPoly leadCoeff).size
        ≤ C * N ^ C + (2 * (C * N ^ C + 4) + 12) := by omega
      _ = 3 * C * N ^ C + 20 := by ring
  · have hqp : ∀ (b : Bool), (pure b : GProg Bool).queries O = 0 := fun _ => rfl
    rw [Prog.queries_bind, Prog.queries_ask, hqp, add_zero, one_mul]
    have h1_NC : 1 ≤ N ^ C := Nat.one_le_pow _ _ hN1
    have h4N : 4 ≤ N ^ C := (by decide : 4 ≤ 2 ^ 2).trans
      ((Nat.pow_le_pow_left hN2 2).trans (Nat.pow_le_pow_right hN1 hC2))
    have hS2 : 3 * C * N ^ C + 20 + 2 ≤ 4 * (C + 2) * N ^ C := by
      have h22 : 22 ≤ 8 * N ^ C := by omega
      calc 3 * C * N ^ C + 20 + 2 ≤ 3 * C * N ^ C + 8 * N ^ C := by omega
        _ ≤ 4 * C * N ^ C + 8 * N ^ C := Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
        _ = 4 * (C + 2) * N ^ C := by ring
    calc K₀ * (3 * C * N ^ C + 20 + 2) ^ K₀
        ≤ C * (4 * (C + 2) * N ^ C) ^ C :=
          Nat.mul_le_mul hK₀C ((Nat.pow_le_pow_left hS2 K₀).trans
            (Nat.pow_le_pow_right (by positivity) hK₀C))
      _ = C * ((4 * (C + 2)) ^ C * (N ^ C) ^ C) := by rw [mul_pow]
      _ = C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) := by rw [← pow_mul, ← sq C, Nat.mul_assoc]

private lemma c2_steps_cost_le (O : GOracle) {C N m r homLen redLen : ℕ}
    (hsc : O.cost (.prim .step) ≤ C) (hN1 : 1 ≤ N)
    (hmN : m + 1 ≤ N) (hrN : r + 1 ≤ N)
    (hhl : homLen ≤ 2 ^ (r - 1) + 1) (hrl : redLen ≤ r * r) :
    (stepsLinP ((homLen + 1) * (redLen + 1) * (m ^ 3 * r + m * r + 1) + 1)).cost O ≤
      4 * C * 2 ^ r * N ^ 6 := by
  refine (cost_stepsLinP_le O _).trans ?_
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have h1 : homLen + 1 ≤ 3 * 2 ^ r := by
    have hpow : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le r 1)
    omega
  have h2 : redLen + 1 ≤ N ^ 2 := by
    have hrr : r * r + 1 ≤ (r + 1) * (r + 1) := by
      calc r * r + 1 ≤ r * r + 2 * r + 1 := by omega
        _ = (r + 1) * (r + 1) := by ring
    have hpow2 : (r + 1) * (r + 1) ≤ N ^ 2 := (Nat.mul_le_mul hrN hrN).trans_eq (sq N).symm
    omega
  have h3 : m ^ 3 * r + m * r + 1 ≤ N ^ 4 := by
    have hpow4 : (m + 1) ^ 3 * (r + 1) ≤ N ^ 3 * N :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hmN 3) hrN
    have hm3 : m ^ 3 + m ≤ (m + 1) ^ 3 := by
      calc m ^ 3 + m ≤ m ^ 3 + 3 * m ^ 2 + 3 * m + 1 := by omega
        _ = (m + 1) ^ 3 := by ring
    have hexp : m ^ 3 * r + m * r + 1 ≤ (m + 1) ^ 3 * (r + 1) := by
      calc m ^ 3 * r + m * r + 1 = (m ^ 3 + m) * r + 1 := by ring
        _ ≤ (m + 1) ^ 3 * r + (m + 1) ^ 3 := by
          have hpos : 1 ≤ (m + 1) ^ 3 := Nat.one_le_pow 3 (m + 1) (by omega)
          exact Nat.add_le_add (Nat.mul_le_mul_right r hm3) hpos
        _ = (m + 1) ^ 3 * (r + 1) := by ring
    calc m ^ 3 * r + m * r + 1 ≤ (m + 1) ^ 3 * (r + 1) := hexp
      _ ≤ N ^ 3 * N := hpow4
      _ = N ^ 4 := by ring
  have hN6 : 1 ≤ 2 ^ r * N ^ 6 := Nat.mul_pos h2r (pow_pos hN1 6)
  have hprod12 : (homLen + 1) * (redLen + 1) ≤ (3 * 2 ^ r) * N ^ 2 := Nat.mul_le_mul h1 h2
  have hprod123 : (homLen + 1) * (redLen + 1) * (m ^ 3 * r + m * r + 1) ≤
      3 * (2 ^ r * N ^ 6) := by
    calc (homLen + 1) * (redLen + 1) * (m ^ 3 * r + m * r + 1)
        ≤ (3 * 2 ^ r * N ^ 2) * N ^ 4 := Nat.mul_le_mul hprod12 h3
      _ = 3 * (2 ^ r * N ^ 6) := by ring
  have hmul : (homLen + 1) * (redLen + 1) * (m ^ 3 * r + m * r + 1) + 1 ≤ 4 * 2 ^ r * N ^ 6 := by
    have hsucc : 3 * (2 ^ r * N ^ 6) + 1 ≤ 4 * (2 ^ r * N ^ 6) := by omega
    calc (homLen + 1) * (redLen + 1) * (m ^ 3 * r + m * r + 1) + 1
        ≤ 3 * (2 ^ r * N ^ 6) + 1 := Nat.add_le_add_right hprod123 1
      _ ≤ 4 * (2 ^ r * N ^ 6) := hsucc
      _ = 4 * 2 ^ r * N ^ 6 := (Nat.mul_assoc 4 (2 ^ r) (N ^ 6)).symm
  exact (Nat.mul_le_mul hmul hsc).trans_eq (by ring)

theorem cost_c2WreathExtractP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K_c : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (K : NFData)
      (m r : ℕ) (H_gens : List (Perm (Fin r)))
      (conjPairs : List (SLP f.natDegree × List (SLP f.natDegree))),
      (c2WreathExtractP f a K m r H_gens conjPairs).cost O ≤
        K_c * 2 ^ r * (f.natDegree + inSize f a + K.size + conjMeasure conjPairs +
          m + r + H_gens.length + 2) ^ K_c := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  simp only [Query.size, PrimOp.size] at hstep
  obtain ⟨Ks, hKs⟩ := symPolyNF_cost hO hA
  obtain ⟨Kh, hKh⟩ := cost_homMuPP hO
  obtain ⟨C, hKsC, hKhC, hK₀C, hsc, hC2⟩ :
      ∃ C : ℕ, Ks ≤ C ∧ Kh ≤ C ∧ K₀ ≤ C ∧ O.cost (.prim .step) ≤ C ∧ 2 ≤ C := by
    refine ⟨max (max Ks Kh) (max K₀ (K₀ * 3 ^ K₀)) + 2, ?_, ?_, ?_, ?_, by omega⟩
    · exact (le_max_left _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact (le_max_right _ _).trans ((le_max_left _ _).trans (Nat.le_add_right _ _))
    · exact (le_max_left _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _))
    · exact hstep.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (Nat.le_add_right _ _)))
  refine ⟨8 * C * (4 * (C + 2)) ^ C + C ^ 2 + 16 * C + 16, fun f a K m r H_gens conjPairs => ?_⟩
  set N := f.natDegree + inSize f a + K.size + conjMeasure conjPairs + m + r + H_gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  simp only [c2WreathExtractP, Prog.cost_bind, Prog.cost_pure', add_zero]
  set resPoly := (symPolyNFP f a K conjPairs).run O
  have hsym := hKs f a K conjPairs
  have hres_sz : resPoly.size ≤ C * N ^ C :=
    hsym.1.trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left (by omega) Ks).trans
      (Nat.pow_le_pow_right hN1 hKsC)))
  have hc1 : (symPolyNFP f a K conjPairs).cost O ≤ C * N ^ C :=
    hsym.2.trans (Nat.mul_le_mul hKsC ((Nat.pow_le_pow_left (by omega) Ks).trans
      (Nat.pow_le_pow_right hN1 hKsC)))
  have hc2 : (homMuPP r 2 H_gens).cost O ≤ C * 2 ^ C * 2 ^ r * N ^ C := by
    have h2 : Nat.size 2 = 2 := by decide
    have hlen : r + H_gens.length + Nat.size 2 + 2 ≤ 2 * N := by rw [h2]; omega
    have hpow := (Nat.pow_le_pow_left hlen Kh).trans (Nat.pow_le_pow_right (by omega) hKhC)
    rw [mul_pow] at hpow
    calc (homMuPP r 2 H_gens).cost O
        ≤ Kh * 2 ^ r * (r + H_gens.length + Nat.size 2 + 2) ^ Kh := hKh r 2 H_gens
      _ ≤ C * 2 ^ r * (2 ^ C * N ^ C) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ hKhC) hpow
      _ = C * 2 ^ C * 2 ^ r * N ^ C := by ring
  set homs := (homMuPP r 2 H_gens).run O
  have hh_spec := homMuPP_spec O r 2 H_gens
  have hh_len : homs.homVecs.length ≤ 2 ^ (r - 1) + 1 := hh_spec.2.2.2.2.2.2.1
  have hr_len : homs.reds.length ≤ r * r := hh_spec.2.1
  set leadCoeff : List ℚ := resPoly.headD [1]
  have hlead_sz : listSize leadCoeff ≤ resPoly.size + 4 := by
    cases hrp : resPoly with
    | nil =>
      have hls : listSize ([1] : List ℚ) = 5 := by simp [listSize, ratSize, bitLen]
      have hsz : (NFPoly.size ([] : NFPoly)) = 1 := by simp [NFPoly.size]
      simp [leadCoeff, hrp, hls, hsz]
    | cons x xs =>
      simp only [leadCoeff, hrp, List.headD_cons, NFPoly.size, List.map_cons, List.sum_cons]
      omega
  have hc3 : (nfSquareTestP K leadCoeff).cost O ≤ C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) :=
    c2_nfSquareTestP_cost_le O hK₀ hK₀C hC2 hN1 hN2 K leadCoeff (by omega) (by omega)
  have hc4 : (stepsLinP ((homs.homVecs.length + 1) * (homs.reds.length + 1) *
      (m ^ 3 * r + m * r + 1) + 1)).cost O ≤ 4 * C * 2 ^ r * N ^ 6 :=
    c2_steps_cost_le O hsc hN1 (by omega) (by omega) hh_len hr_len
  set Kc := 8 * C * (4 * (C + 2)) ^ C + C ^ 2 + 16 * C + 16
  have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have h2C_le : 2 ^ C ≤ (4 * (C + 2)) ^ C := Nat.pow_le_pow_left (by omega) C
  have h1_4C : 1 ≤ (4 * (C + 2)) ^ C := Nat.one_le_pow _ _ (by omega)
  have he_C : C ≤ Kc := by
    have : 1 ≤ C * (4 * (C + 2)) ^ C := Nat.mul_pos (by omega) h1_4C
    dsimp [Kc]; omega
  have he_C2 : C ^ 2 ≤ Kc := by dsimp [Kc]; omega
  have he_6 : 6 ≤ Kc := by dsimp [Kc]; omega
  have hpC : N ^ C ≤ N ^ Kc := Nat.pow_le_pow_right hN1 he_C
  have hpC2 : N ^ (C ^ 2) ≤ N ^ Kc := Nat.pow_le_pow_right hN1 he_C2
  have hp6 : N ^ 6 ≤ N ^ Kc := Nat.pow_le_pow_right hN1 he_6
  have ht1 : C * N ^ C ≤ C * 2 ^ r * N ^ Kc := by
    calc C * N ^ C ≤ C * N ^ Kc := Nat.mul_le_mul_left _ hpC
      _ ≤ 2 ^ r * (C * N ^ Kc) := Nat.le_mul_of_pos_left _ h2r
      _ = C * 2 ^ r * N ^ Kc := by rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ r) C]
  have ht2 : C * 2 ^ C * 2 ^ r * N ^ C ≤ C * (4 * (C + 2)) ^ C * 2 ^ r * N ^ Kc :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C h2C_le)) hpC
  have ht3 : C * (4 * (C + 2)) ^ C * N ^ (C ^ 2) ≤ C * (4 * (C + 2)) ^ C * 2 ^ r * N ^ Kc := by
    calc C * (4 * (C + 2)) ^ C * N ^ (C ^ 2)
        ≤ C * (4 * (C + 2)) ^ C * N ^ Kc := Nat.mul_le_mul_left _ hpC2
      _ ≤ 2 ^ r * (C * (4 * (C + 2)) ^ C * N ^ Kc) := Nat.le_mul_of_pos_left _ h2r
      _ = C * (4 * (C + 2)) ^ C * 2 ^ r * N ^ Kc := by
          generalize (4 * (C + 2)) ^ C = P4; generalize (2 ^ r) = R; generalize (N ^ Kc) = NK
          ring
  have ht4 : 4 * C * 2 ^ r * N ^ 6 ≤ 4 * C * 2 ^ r * N ^ Kc := Nat.mul_le_mul_left _ hp6
  have hcoef : 5 * C + 2 * C * (4 * (C + 2)) ^ C ≤ Kc := by
    have : 2 * C * (4 * (C + 2)) ^ C ≤ 8 * C * (4 * (C + 2)) ^ C :=
      Nat.mul_le_mul_right _ (by omega)
    dsimp [Kc]; omega
  calc (symPolyNFP f a K conjPairs).cost O + ((homMuPP r 2 H_gens).cost O +
        ((nfSquareTestP K leadCoeff).cost O +
          (stepsLinP ((homs.homVecs.length + 1) * (homs.reds.length + 1) *
            (m ^ 3 * r + m * r + 1) + 1)).cost O))
      ≤ C * 2 ^ r * N ^ Kc + (C * (4 * (C + 2)) ^ C * 2 ^ r * N ^ Kc +
          (C * (4 * (C + 2)) ^ C * 2 ^ r * N ^ Kc + 4 * C * 2 ^ r * N ^ Kc)) :=
          Nat.add_le_add (hc1.trans ht1) (Nat.add_le_add (hc2.trans ht2)
            (Nat.add_le_add (hc3.trans ht3) (hc4.trans ht4)))
    _ = (5 * C + 2 * C * (4 * (C + 2)) ^ C) * 2 ^ r * N ^ Kc := by
        generalize (4 * (C + 2)) ^ C = P4; generalize (2 ^ r) = R; generalize (N ^ Kc) = NK
        ring
    _ ≤ Kc * 2 ^ r * N ^ Kc := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoef)

end SpecsAndCosts

end GaloisGroups.E2E.Primitive

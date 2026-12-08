import Mathlib
import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Core.Primitivity
import GaloisGroups.E2E.Core.TransTest
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog

/-!
# Polynomial Cost Bounds for `c2CheckC3SubfieldP` and `f3ClBGe2RecogP`

Proves:
1. `c2_lemmaBResolventsP_outSize`: polynomial output size bound (`polySize H + approxListSize b`)
   for `lemmaBResolventsP` from `labResFastP_cost`.
2. `c2CheckC3SubfieldP_cost`: polynomial cost of `c2CheckC3SubfieldP`.
3. `f3ClBGe2RecogP_cost`: polynomial cost `K * (inSize f a + 2) ^ K` of `f3ClBGe2RecogP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Output size bound for `lemmaBResolventsP` and size helpers -/

/-- Output bit-size bound for `lemmaBResolventsP`: if `(lemmaBResolventsP f a t O_orb parts).run O =
some (c₀, c₁, H, b)`, then `polySize H + approxListSize b` is polynomially bounded in
`f.natDegree + inSize f a + O_orb.length + parts.length + (parts.map List.length).sum + t`. -/
lemma c2_lemmaBResolventsP_outSize {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (t : ℕ) :
    ∃ K : ℕ, ∀ f a (O_orb : List (Fin t ↪ Fin f.natDegree))
      (parts : List (List (Fin t ↪ Fin f.natDegree))) c₀ c₁ H b,
      (lemmaBResolventsP f a t O_orb parts).run O = some (c₀, c₁, H, b) →
      polySize H + approxListSize b ≤
        K * (f.natDegree + inSize f a + O_orb.length + parts.length +
          (parts.map List.length).sum + t + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := labResFastP_cost hO hA
  let C₀B : ℕ → ℕ := fun X => X * X * X + 1
  let C₁B : ℕ → ℕ := fun X => X * X * X + 1
  let SB : ℕ → ℕ := fun X => X * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 * X
  let B : ℕ → ℕ := fun X => K₁ * (X + SB X + 2) ^ K₁
  have hC0 : PolyB C₀B := polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 1)
  have hSB : PolyB SB := polyB_add
    (polyB_mul polyB_id (polyB_add (polyB_add (polyB_mul polyB_id
      (polyB_add (polyB_mul polyB_id hC0) (polyB_const 13))) hC0) (polyB_const 16)))
    (polyB_mul (polyB_const 4) polyB_id)
  have hB : PolyB B := polyB_mul (polyB_const K₁)
    (polyB_pow (polyB_add (polyB_add polyB_id hSB) (polyB_const 2)) K₁)
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a O_orb parts c₀ c₁ H b hres =>
    le_trans ?_ (hK (f.natDegree + inSize f a + O_orb.length + parts.length + (parts.map List.length).sum + t))⟩
  set X := f.natDegree + inSize f a + O_orb.length + parts.length + (parts.map List.length).sum + t
  unfold lemmaBResolventsP at hres
  obtain ⟨p, hp_mem, hp_run⟩ := firstSomeM_eq_some hres
  simp only [Prog.run_bind, Prog.run_pure'] at hp_run
  rcases Option.map_eq_some_iff.1 hp_run with ⟨⟨H', b'⟩, hlab, heq⟩
  have hp1 : p.1 = c₀ := congrArg Prod.fst heq
  have hp2 : p.2 = c₁ := congrArg (fun q => q.2.1) heq
  have hH' : H' = H := congrArg (fun q => q.2.2.1) heq
  have hb' : b' = b := congrArg (fun q => q.2.2.2) heq
  rw [← hH', ← hb']
  have hp_parts : p.1 ≤ C₀B X ∧ p.2.natAbs ≤ C₁B X := by
    rcases List.mem_flatMap.1 hp_mem with ⟨c0, hc0, hp2'⟩
    rcases List.mem_map.1 hp2' with ⟨c1, hc1, hpeq⟩
    have hc0_eq : p.1 = c0 := (congrArg Prod.fst hpeq).symm
    have hc1_eq : p.2 = c1 := (congrArg Prod.snd hpeq).symm
    rw [hc0_eq, hc1_eq]
    rcases List.mem_map.1 hc0 with ⟨k0, hk0, rfl⟩
    rcases List.mem_map.1 hc1 with ⟨k1, hk1, rfl⟩
    rw [List.mem_range] at hk0 hk1
    have h1 : O_orb.length ≤ X := by omega
    have h2 : t ≤ X := by omega
    have h3 : parts.length ≤ X := by omega
    have hsq1 : O_orb.length ^ 2 * t ≤ X * X * X := by
      rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
    have hsq2 : parts.length ^ 2 * O_orb.length ≤ X * X * X := by
      rw [sq]; exact Nat.mul_le_mul (Nat.mul_le_mul h3 h3) h1
    rw [Int.natAbs_natCast]
    exact ⟨by simp only [C₀B]; omega, by simp only [C₁B]; omega⟩
  have hsum_slp : (∑ i : Fin parts.length, slpMeasure (blockSymSLP f.natDegree t p.1 p.2 (parts.get i))) ≤ SB X := by
    have hterm : ∀ i : Fin parts.length,
        slpMeasure (blockSymSLP f.natDegree t p.1 p.2 (parts.get i)) ≤
          (parts.get i).length * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 := fun i => by
      refine (slpMeasure_blockSymSLP_le p.1 p.2 (parts.get i)).trans ?_
      have htX : t ≤ X := by omega
      have hp1_le := hp_parts.1; have hp2_le := hp_parts.2
      gcongr
    calc ∑ i : Fin parts.length, slpMeasure (blockSymSLP f.natDegree t p.1 p.2 (parts.get i))
        ≤ ∑ i : Fin parts.length, ((parts.get i).length * (X * (X * C₀B X + 13) + C₁B X + 16) + 4) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin parts.length, (parts.get i).length) * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 * parts.length := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_comm parts.length 4]
      _ = (parts.map List.length).sum * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 * parts.length := by
          congr 2; rw [sum_univ_eq_sum_finRange]
          change ((List.finRange parts.length).map fun i => (parts.get i).length).sum = (parts.map List.length).sum
          congr 1; exact List.ext_getElem (by simp) fun k hk _ => by simp
      _ ≤ X * (X * (X * C₀B X + 13) + C₁B X + 16) + 4 * X := by
          have h1 : (parts.map List.length).sum ≤ X := by omega
          have h2 : parts.length ≤ X := by omega
          gcongr
  refine ((hK₁ f a parts.length (fun i => blockSymSLP f.natDegree t p.1 p.2 (parts.get i))).1 H' b' hlab).trans ?_
  exact Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left (by omega) K₁)

/-- Length bound on `c2TuplesCapped reps cap len`: always at most `cap + 1`. -/
private lemma c2TuplesCapped_length_le {α : Type} (reps : List α) (cap : ℕ) :
    ∀ len : ℕ, (c2TuplesCapped reps cap len).length ≤ cap + 1
  | 0 => by simp [c2TuplesCapped]
  | len + 1 => by
    simp only [c2TuplesCapped]
    exact (List.length_take_le cap _).trans (Nat.le_succ cap)

/-- Unconditional size bounds on the output of `c2BuildProjBlocksAux` (no `GoodInput` required). -/
private lemma c2BuildProjBlocksAux_sizes {n p e dQ a₀ b : ℕ} (F : C2FQFieldData p dQ) (f₀ : ℕ)
    (vecIdx : Fin n → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin n)
    (orb3 : List (List (Fin 3 ↪ Fin n))) (src0 : Fin n) (n0 : List (Fin n))
    (coordsA : Fin n → Fin a₀ → Fin dQ → ZMod p)
    (toTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p)
    (useSmall : Bool) (ptsA : List (List (Fin n)))
    {orb : List (Fin 2 ↪ Fin n)} {parts : List (List (Fin 2 ↪ Fin n))} {fibArr : Array (Option ℕ)}
    (hn0 : n0.length ≤ n)
    (hres : c2BuildProjBlocksAux F f₀ vecIdx idxVec orb3 src0 n0 coordsA toTensor useSmall ptsA =
      some (orb, parts, fibArr)) :
    parts.length ≤ n ∧ (parts.map List.length).sum ≤ n * n ∧ orb.length ≤ n * n := by
  unfold c2BuildProjBlocksAux at hres
  extract_lets fqBasis sameLineA tensorVecA fibers at hres
  by_cases hbad1 : ((fibers.map List.length).sum != n0.length || fibers.any (·.isEmpty)) = true
  · rw [ite_cond_eq_true _ _ (eq_true hbad1)] at hres; cases hres
  · rw [ite_cond_eq_false _ _ (eq_false hbad1)] at hres
    have hbad1' : (fibers.map List.length).sum = n0.length ∧ ¬ fibers.any (·.isEmpty) = true := by
      simpa only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] using hbad1
    have hsum_fib : (fibers.map List.length).sum = n0.length := hbad1'.1
    have hne_fib : ∀ fib ∈ fibers, 1 ≤ fib.length := fun fib hfib => by
      have hnot : fibers.any (·.isEmpty) = false := Bool.eq_false_iff.2 hbad1'.2
      have hni : fib.isEmpty = false := by
        by_contra h; simp only [Bool.not_eq_false] at h
        exact Bool.false_ne_true (hnot.symm.trans (List.any_eq_true.2 ⟨fib, hfib, h⟩))
      cases fib with
      | nil => simp at hni
      | cons _ _ => simp
    have hfib_len : fibers.length ≤ (fibers.map List.length).sum := by
      have haux : ∀ (l : List (List (Fin n))), (∀ x ∈ l, 1 ≤ x.length) → l.length ≤ (l.map List.length).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons x xs ih =>
          intro hx; simp only [List.length_cons, List.map_cons, List.sum_cons]
          have h1 := hx x List.mem_cons_self
          have h2 := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
          omega
      exact haux fibers hne_fib
    split at hres
    · cases hres
    · rcases Prod.mk.inj (Option.some.inj hres) with ⟨horb_eq, hpf⟩
      rcases Prod.mk.inj hpf with ⟨hparts_eq, _⟩
      have hparts_len : parts.length ≤ n := by
        rw [← hparts_eq, List.length_map]
        exact hfib_len.trans (hsum_fib.symm ▸ hn0)
      have hflat_le : ∀ fib : List (Fin n),
          ((List.finRange n).flatMap fun x => fib.filterMap fun d =>
            let y := idxVec (fun k => vecIdx x k + vecIdx d k)
            if hne : x ≠ y then some (⟨![x, y], fun a1 a2 h => by fin_cases a1 <;> fin_cases a2 <;> simp_all [Ne.symm]⟩ : Fin 2 ↪ Fin n) else none).length ≤
            n * fib.length := fun fib => by
        have haux : ∀ (xs : List (Fin n)),
            (xs.flatMap fun x => fib.filterMap fun d =>
              let y := idxVec (fun k => vecIdx x k + vecIdx d k)
              if hne : x ≠ y then some (⟨![x, y], fun a1 a2 h => by fin_cases a1 <;> fin_cases a2 <;> simp_all [Ne.symm]⟩ : Fin 2 ↪ Fin n) else none).length ≤
              xs.length * fib.length := fun xs => by
          induction xs with
          | nil => simp
          | cons x xs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
            rw [Nat.add_comm]
            exact Nat.add_le_add ih (List.length_filterMap_le _ fib)
        simpa [List.length_finRange] using haux (List.finRange n)
      have hparts_sum : (parts.map List.length).sum ≤ n * n := by
        rw [← hparts_eq, List.map_map]
        have haux : ∀ (l : List (List (Fin n))),
            (l.map fun fib => ((List.finRange n).flatMap fun x => fib.filterMap fun d =>
              let y := idxVec (fun k => vecIdx x k + vecIdx d k)
              if hne : x ≠ y then some (⟨![x, y], fun a1 a2 h => by fin_cases a1 <;> fin_cases a2 <;> simp_all [Ne.symm]⟩ : Fin 2 ↪ Fin n) else none).length).sum ≤
            n * (l.map List.length).sum := fun l => by
          induction l with
          | nil => simp
          | cons fib rest ih =>
            simp only [List.map_cons, List.sum_cons, Nat.mul_add]
            exact Nat.add_le_add (hflat_le fib) ih
        exact (haux fibers).trans (Nat.mul_le_mul_left n (hsum_fib.symm ▸ hn0))
      have horb_len : orb.length ≤ n * n := by
        rw [← horb_eq, List.length_flatten, hparts_eq]
        exact hparts_sum
      exact ⟨hparts_len, hparts_sum, horb_len⟩

/-! ### Section 2: Cost of `c2CheckC3SubfieldP` -/

/-- Polynomial cost of `c2CheckC3SubfieldP hA hBig k`. -/
theorem c2CheckC3SubfieldP_cost {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ hA hBig k,
      (c2CheckC3SubfieldP hA hBig k).cost O ≤ K * (polySize hA + polySize hBig + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  let B : ℕ → ℕ := fun X =>
    4 * (K₀ * (X + 2) ^ K₀) + (X ^ 2 + X ^ 2 + 1) * (K₀ * 3 ^ K₀)
  have hB : PolyB B :=
    polyB_add
      (polyB_mul (polyB_const 4) (polyB_mul (polyB_const K₀) (polyB_pow (polyB_add polyB_id (polyB_const 2)) K₀)))
      (polyB_mul (polyB_add (polyB_add (polyB_pow polyB_id 2) (polyB_pow polyB_id 2)) (polyB_const 1))
        (polyB_const (K₀ * 3 ^ K₀)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun hA hBig k => le_trans ?_ (hK (polySize hA + polySize hBig))⟩
  set X := polySize hA + polySize hBig
  unfold c2CheckC3SubfieldP
  simp only [Prog.cost_bind]
  have h1 : (ask (.subfieldChain hA)).cost O ≤ K₀ * (X + 2) ^ K₀ := by
    change O.cost (.subfieldChain hA) ≤ _
    exact (hK₀ _).trans (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (by simp [Query.size, X]) K₀))
  have h2 : (Core.primTest hBig).cost O ≤ K₀ * (X + 2) ^ K₀ := by
    change O.cost (.subfieldChain hBig) + 0 ≤ _; rw [add_zero]
    exact (hK₀ _).trans (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (by simp [Query.size, X]) K₀))
  have h3 : (Core.factorQP hBig).cost O ≤ K₀ * (X + 2) ^ K₀ := by
    change O.cost (.factorQ hBig) ≤ _
    exact (hK₀ _).trans (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (by simp [Query.size, X]) K₀))
  have h4 : (Core.factorQP hA).cost O ≤ K₀ * (X + 2) ^ K₀ := by
    change O.cost (.factorQ hA) ≤ _
    exact (hK₀ _).trans (Nat.mul_le_mul_left K₀ (Nat.pow_le_pow_left (by simp [Query.size, X]) K₀))
  have h5 : (stepsLinP (hA.natDegree ^ 2 + hBig.natDegree ^ 2 + 1)).cost O ≤
      (X ^ 2 + X ^ 2 + 1) * (K₀ * 3 ^ K₀) := by
    refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
    have hda : hA.natDegree ≤ X := (natDegree_le_polySize hA).trans (Nat.le_add_right _ _)
    have hdb : hBig.natDegree ≤ X := (natDegree_le_polySize hBig).trans (Nat.le_add_left _ _)
    have hsqA : hA.natDegree ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hda 2
    have hsqB : hBig.natDegree ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hdb 2
    omega
  have htail : ∀ (c1 c2 c3 : Bool), (if c1 = true then pure false else if k == 1 then pure c2 else pure c3 : GProg Bool).cost O = 0 := by
    intro c1 c2 c3; cases c1 <;> split_ifs <;> rfl
  simp only [htail, add_zero]
  dsimp only [B]
  omega

/-! ### Section 3: Main cost theorem `f3ClBGe2RecogP_cost` -/

/-- Polynomial cost of `f3ClBGe2RecogP` on arbitrary inputs `f, a`. -/
theorem f3ClBGe2RecogP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (f3ClBGe2RecogP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨Klan, hKlan⟩ := Core.landauLab_cost hO hA
  obtain ⟨Ksym, hKsym⟩ := symOrbitalGraphsP_cost hO hA
  obtain ⟨Ks2, hKs2⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨Ks3, hKs3⟩ := tupleOrbFastP_size hO hA 3
  obtain ⟨Ks4, hKs4⟩ := tupleOrbFastP_size hO hA 4
  obtain ⟨Kt2, hKt2⟩ := tupleOrbBoundedP_cost hO hA 2 (by decide)
  obtain ⟨Kt3, hKt3⟩ := tupleOrbBoundedP_cost hO hA 3 (by decide)
  obtain ⟨Kt4, hKt4⟩ := tupleOrbBoundedP_cost hO hA 4 (by decide)
  obtain ⟨Kres, hKres⟩ := lemmaBResolventsP_cost hO hA 2
  obtain ⟨Kout, hKout⟩ := c2_lemmaBResolventsP_outSize hO hA 2
  obtain ⟨Kc3, hKc3⟩ := c2CheckC3SubfieldP_cost hO
  -- Compose polynomial bounds in `X := inSize f a`
  let G_len : ℕ → ℕ := fun X => Ks2 * (X ^ 2 + X + 2) ^ Ks2
  let O2_len : ℕ → ℕ := fun X => Ks2 * (X ^ 2 + X + 2) ^ Ks2
  let O3_len : ℕ → ℕ := fun X => Ks3 * (X ^ 3 + X + 2) ^ Ks3
  let O4_len : ℕ → ℕ := fun X => Ks4 * (X ^ 4 + X + 2) ^ Ks4
  let R_arg : ℕ → ℕ := fun X => X + X + X * X + X + X * X + 2
  let R_out : ℕ → ℕ := fun X => Kout * (R_arg X + 2) ^ Kout
  let Gam_cost : ℕ → ℕ := fun X =>
    Kres * (R_arg X + 2) ^ Kres + Kres * (R_arg X + 2) ^ Kres +
    Klan * ((R_out X) ^ 8 + R_out X + 2) ^ Klan +
    Kc3 * (R_out X + R_out X + 2) ^ Kc3
  let B : ℕ → ℕ := fun X =>
    Klan * (X ^ 8 + X + 2) ^ Klan +
    Ksym * (X ^ 2 + X + 2) ^ Ksym +
    Kt2 * (X ^ 6 + X + 2) ^ Kt2 +
    Kt3 * (X ^ 6 + X + 2) ^ Kt3 +
    Kt4 * (X ^ 6 + X + 2) ^ Kt4 +
    (G_len X * (X * X * X + 1) + X * X * X * X + O2_len X + O3_len X + O4_len X + 1) * (K₀ * 3 ^ K₀) +
    G_len X * (X * ((X + 1) * Gam_cost X))
  have hG_len : PolyB G_len := polyB_mul (polyB_const Ks2)
    (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Ks2)
  have hO3_len : PolyB O3_len := polyB_mul (polyB_const Ks3)
    (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 3) polyB_id) (polyB_const 2)) Ks3)
  have hO4_len : PolyB O4_len := polyB_mul (polyB_const Ks4)
    (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 4) polyB_id) (polyB_const 2)) Ks4)
  have hR_arg : PolyB R_arg :=
    polyB_add (polyB_add (polyB_add (polyB_add (polyB_add polyB_id polyB_id)
      (polyB_mul polyB_id polyB_id)) polyB_id) (polyB_mul polyB_id polyB_id)) (polyB_const 2)
  have hR_out : PolyB R_out := polyB_mul (polyB_const Kout)
    (polyB_pow (polyB_add hR_arg (polyB_const 2)) Kout)
  have hGam_cost : PolyB Gam_cost :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_mul (polyB_const Kres) (polyB_pow (polyB_add hR_arg (polyB_const 2)) Kres))
          (polyB_mul (polyB_const Kres) (polyB_pow (polyB_add hR_arg (polyB_const 2)) Kres)))
        (polyB_mul (polyB_const Klan)
          (polyB_pow (polyB_add (polyB_add (polyB_pow hR_out 8) hR_out) (polyB_const 2)) Klan)))
      (polyB_mul (polyB_const Kc3)
        (polyB_pow (polyB_add (polyB_add hR_out hR_out) (polyB_const 2)) Kc3))
  have hB : PolyB B :=
    polyB_add
      (polyB_add
        (polyB_add
          (polyB_add
            (polyB_add
              (polyB_add
                (polyB_mul (polyB_const Klan) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 8) polyB_id) (polyB_const 2)) Klan))
                (polyB_mul (polyB_const Ksym) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 2) polyB_id) (polyB_const 2)) Ksym)))
              (polyB_mul (polyB_const Kt2) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 6) polyB_id) (polyB_const 2)) Kt2)))
            (polyB_mul (polyB_const Kt3) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 6) polyB_id) (polyB_const 2)) Kt3)))
          (polyB_mul (polyB_const Kt4) (polyB_pow (polyB_add (polyB_add (polyB_pow polyB_id 6) polyB_id) (polyB_const 2)) Kt4)))
        (polyB_mul
          (polyB_add
            (polyB_add
              (polyB_add
                (polyB_add
                  (polyB_add
                    (polyB_mul hG_len (polyB_add (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) (polyB_const 1)))
                    (polyB_mul (polyB_mul (polyB_mul polyB_id polyB_id) polyB_id) polyB_id))
                  hG_len)
                hO3_len)
              hO4_len)
            (polyB_const 1))
          (polyB_const (K₀ * 3 ^ K₀))))
      (polyB_mul hG_len (polyB_mul polyB_id (polyB_mul (polyB_add polyB_id (polyB_const 1)) hGam_cost)))
  obtain ⟨K, hK⟩ := hB
  refine ⟨K, fun f a => le_trans ?_ (hK (inSize f a))⟩
  unfold f3ClBGe2RecogP
  dsimp only
  set n := f.natDegree
  set X := inSize f a
  have hn_le : n ≤ X := (natDegree_le_polySize f).trans (Nat.le_add_right _ _)
  cases hfac : c2FactorPrimePower n with
  | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
  | some pe =>
    obtain ⟨p, e⟩ := pe
    dsimp only
    by_cases hpe : 2 ≤ p ∧ n = p ^ e ∧ 0 < e
    · rw [dite_eq_left_of_eq_true (eq_true hpe)]
      simp only [Prog.cost_bind]
      have hc_lan0 : (Core.landauLabP f a (n ^ 8)).cost O ≤ Klan * (X ^ 8 + X + 2) ^ Klan :=
        (hKlan f a (n ^ 8)).trans (Nat.mul_le_mul_left Klan
          (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 8) X) 2) Klan))
      cases hlBig : (Core.landauLabP f a (n ^ 8)).run O with
      | some _ =>
        simp only [Prog.cost_pure', add_zero]
        exact hc_lan0.trans (by dsimp only [B]; omega)
      | none =>
        simp only [Prog.cost_bind]
        set graphs := (symOrbitalGraphsP f a).run O
        set orb2 := (tupleOrbBoundedP f a 2 (by decide)).run O
        set orb3 := (tupleOrbBoundedP f a 3 (by decide)).run O
        set orb4P : GProg (Option (List (List (Fin 4 ↪ Fin n)))) :=
          if p == 2 then do let o4 ← tupleOrbBoundedP f a 4 (by decide); pure (some o4) else pure none
        have hc_sym : (symOrbitalGraphsP f a).cost O ≤ Ksym * (X ^ 2 + X + 2) ^ Ksym :=
          (hKsym f a).trans (Nat.mul_le_mul_left Ksym
            (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 2) X) 2) Ksym))
        have hgraphs_len : graphs.length ≤ G_len X := by
          have heq : graphs.length = (((tupleOrbFastP f a 2).run O).filterMap List.head?).length := by
            simp [graphs, symOrbitalGraphsP]
          rw [heq]
          exact (length_filterMap_head_le_sum _).trans ((hKs2 f a).trans
            (Nat.mul_le_mul_left Ks2 (Nat.pow_le_pow_left
              (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 2) X) 2) Ks2)))
        have hc_t2 : (tupleOrbBoundedP f a 2 (by decide)).cost O ≤ Kt2 * (X ^ 6 + X + 2) ^ Kt2 :=
          (hKt2 f a).trans (Nat.mul_le_mul_left Kt2
            (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 6) X) 2) Kt2))
        have hc_t3 : (tupleOrbBoundedP f a 3 (by decide)).cost O ≤ Kt3 * (X ^ 6 + X + 2) ^ Kt3 :=
          (hKt3 f a).trans (Nat.mul_le_mul_left Kt3
            (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 6) X) 2) Kt3))
        have hc_t4 : (tupleOrbBoundedP f a 4 (by decide)).cost O ≤ Kt4 * (X ^ 6 + X + 2) ^ Kt4 :=
          (hKt4 f a).trans (Nat.mul_le_mul_left Kt4
            (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 6) X) 2) Kt4))
        have ho2_len : (orb2.map List.length).sum ≤ O2_len X :=
          (hKs2 f a).trans (Nat.mul_le_mul_left Ks2 (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 2) X) 2) Ks2))
        have ho3_len : (orb3.map List.length).sum ≤ O3_len X :=
          (hKs3 f a).trans (Nat.mul_le_mul_left Ks3 (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 3) X) 2) Ks3))
        have ho4_sum : (((tupleOrbBoundedP f a 4 (by decide)).run O).map List.length).sum ≤ O4_len X :=
          (hKs4 f a).trans (Nat.mul_le_mul_left Ks4 (Nat.pow_le_pow_left
            (Nat.add_le_add_right (Nat.add_le_add_right (Nat.pow_le_pow_left hn_le 4) X) 2) Ks4))
        have hstep_gen : ∀ (orb4Len : ℕ), orb4Len ≤ O4_len X →
            (stepsLinP (graphs.length * (n * n * n + 1) + n * n * n * n +
              (orb2.map List.length).sum + (orb3.map List.length).sum + orb4Len + 1)).cost O ≤
              (G_len X * (X * X * X + 1) + X * X * X * X + O2_len X + O3_len X + O4_len X + 1) * (K₀ * 3 ^ K₀) := by
          intro orb4Len ho4_len
          refine (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ ?_)
          have h3 : n * n * n ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hn_le hn_le) hn_le
          have h4 : n * n * n * n ≤ X * X * X * X := Nat.mul_le_mul h3 hn_le
          have hm : graphs.length * (n * n * n + 1) ≤ G_len X * (X * X * X + 1) :=
            Nat.mul_le_mul hgraphs_len (Nat.add_le_add_right h3 1)
          exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm h4) ho2_len) ho3_len) ho4_len) 1
        have hcost_if : ∀ (c : Bool) (m₁ : GProg (List (List (Fin 4 ↪ Fin n))))
            (k : Option (List (List (Fin 4 ↪ Fin n))) → GProg (Option (F3ClBGe2Model n))),
            (if c = true then (m₁ >>= fun o4 => pure (some o4) >>= k) else (pure none >>= k)).cost O =
            (if c = true then m₁.cost O else 0) + (k (if c = true then some (m₁.run O) else none)).cost O := by
          intro c m₁ k; cases c <;> simp [Prog.cost_bind]
        rw [hcost_if]
        simp only [Prog.cost_bind]
        set orb4? : Option (List (List (Fin 4 ↪ Fin n))) :=
          if (p == 2) = true then some ((tupleOrbBoundedP f a 4 (by decide)).run O) else none
        have hc_t4' : (if (p == 2) = true then (tupleOrbBoundedP f a 4 (by decide)).cost O else 0) ≤
            Kt4 * (X ^ 6 + X + 2) ^ Kt4 := by
          split_ifs
          · exact hc_t4
          · exact Nat.zero_le _
        have ho4_len : (match orb4? with | none => 0 | some o4 => (o4.map List.length).sum) ≤ O4_len X := by
          dsimp only [orb4?]; split_ifs
          · exact ho4_sum
          · exact Nat.zero_le _
        have hc_step := hstep_gen _ ho4_len
        -- Bound the `firstSomeM tryGraph graphs` cost via `cost_firstSomeM_le`
        have hsum7 : ∀ a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : ℕ,
            a1 ≤ b1 → a2 ≤ b2 → a3 ≤ b3 → a4 ≤ b4 → a5 ≤ b5 → a6 ≤ b6 → a7 ≤ b7 →
            a1 + (a2 + (a3 + (a4 + (a5 + (a6 + a7))))) ≤ b1 + b2 + b3 + b4 + b5 + b6 + b7 := by
          intros; omega
        dsimp only [B]
        refine hsum7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc_lan0 hc_sym hc_t2 hc_t3 hc_t4'
          (le_trans (le_of_eq (congrArg (fun k => (stepsLinP k).cost O) (by cases orb4? <;> rfl))) hc_step) ?_
        have hite_none : ∀ {P : Prop} [Decidable P] {α : Type} (m : GProg (Option α)) (C : ℕ),
            (¬ P → m.cost O ≤ C) → (if P then pure none else m).cost O ≤ C := by
          intro P _ α m C h; by_cases hp : P
          · rw [ite_eq_left hp]; exact Nat.zero_le _
          · rw [ite_eq_right hp]; exact h hp
        have hdite_none : ∀ {P : Prop} [Decidable P] {α : Type} (m : P → GProg (Option α)) (C : ℕ),
            (∀ h : P, (m h).cost O ≤ C) → (if h : P then m h else pure none).cost O ≤ C := by
          intro P _ α m C h; by_cases hp : P
          · rw [dif_pos hp]; exact h hp
          · rw [dif_neg hp]; exact Nat.zero_le _
        refine (cost_firstSomeM_le O _ graphs (c := X * ((X + 1) * Gam_cost X)) fun Γ _ => ?_).trans
          (Nat.mul_le_mul_right _ hgraphs_len)
        refine hdite_none _ _ fun hΓN => ?_
        have hΓN' : Γ.N = n := hΓN
        set n0G := c2Nbrs Γ (Fin.cast hΓN'.symm ⟨0, by rw [hpe.2.1]; exact Nat.pow_pos (by omega)⟩)
        have hn0_le : (n0G.map (Fin.cast hΓN')).length ≤ n := by
          rw [List.length_map, ← hΓN']
          exact (List.length_filter_le _ _).trans (by simp)
        refine hite_none _ _ fun _ => ?_
        dsimp only
        cases c2LogExact p _ with
        | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
        | some dA =>
          dsimp only
          refine hdite_none _ _ fun hbCond => ?_
          dsimp only [c2StageAfterB]
          cases c2BuildCartesianCoords _ _ _ _ _ _ with
          | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
          | some ccRes =>
            dsimp only
            cases c2BuildBasisFromPerms _ _ _ _ _ _ _ with
            | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
            | some basRes =>
              dsimp only
              refine hite_none _ _ fun _ => ?_
              cases List.head? _ with
              | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
              | some s1 =>
                dsimp only
                cases c2LogExact p _ with
                | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                | some dQ =>
                  dsimp only
                  refine hdite_none _ _ fun hdQCond => ?_
                  refine hdite_none _ _ fun ha0Cond => ?_
                  cases c2RecoverSliceFQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ with
                  | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                  | some fqRes =>
                    dsimp only
                    cases c2AlignFQSpaceA _ _ _ _ _ _ _ _ _ _ _ _ _ _ with
                    | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                    | some alignARes =>
                      dsimp only
                      cases c2AlignSlicesFQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ with
                      | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                      | some alignSRes =>
                        dsimp only
                        have hdQ_le : dQ ≤ X := by
                          have hdQ_dA : dQ ≤ dA :=
                            Nat.le_of_dvd (Nat.pos_of_ne_zero hbCond.1) (Nat.dvd_of_mod_eq_zero hdQCond.2)
                          have hdA_e : dA ≤ e :=
                            Nat.le_of_dvd hpe.2.2 (Nat.dvd_of_mod_eq_zero hbCond.2.1)
                          have he_n : e ≤ n := by
                            rw [hpe.2.1]
                            exact le_trans (Nat.lt_pow_self (by norm_num)).le (Nat.pow_le_pow_left hpe.1 e)
                          omega
                        have hfCands_len : ((c2Divisors dQ).reverse).length ≤ X := by
                          rw [List.length_reverse]; exact (c2Divisors_length_le dQ).trans hdQ_le
                        refine (cost_firstSomeM_le O _ (c2Divisors dQ).reverse
                          (c := (X + 1) * Gam_cost X) fun f₀ _ => ?_).trans
                          (Nat.mul_le_mul_right _ hfCands_len)
                        refine hdite_none _ _ fun hk => ?_
                        refine hite_none _ _ fun _ => ?_
                        have hgams_len : (c2TuplesCapped (c2FQCosetReps p dQ f₀ hpe.1 fqRes.1) n (e / dA - 1)).length ≤ X + 1 :=
                          (c2TuplesCapped_length_le _ n _).trans (Nat.add_le_add_right hn_le 1)
                        refine (cost_firstSomeM_le O _ _ (c := Gam_cost X) fun gam _ => ?_).trans
                          (Nat.mul_le_mul_right _ hgams_len)
                        refine hite_none _ _ fun _ => ?_
                        cases c2ProjClasses _ _ _ _ with
                        | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                        | some clsRes =>
                          dsimp only
                          cases c2RecoverPolarForm _ _ _ _ _ _ _ _ _ with
                          | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                          | some polar =>
                            dsimp only
                            refine hite_none _ _ fun _ => ?_
                            cases hblkQ : c2BuildProjBlocksAux _ _ _ _ _ _ _ _ _ true clsRes.1 with
                            | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                            | some blkQRes =>
                              cases hblkB : c2BuildProjBlocksAux _ _ _ _ _ _ _ _ _ false clsRes.2 with
                              | none => simp only [Prog.cost_pure']; exact Nat.zero_le _
                              | some blkBRes =>
                                dsimp only
                                refine hite_none _ _ fun _ => ?_
                                simp only [Prog.cost_bind]
                                have hszQ := c2BuildProjBlocksAux_sizes _ _ _ _ _ _ _ _ _ true clsRes.1 hn0_le hblkQ
                                have hszB := c2BuildProjBlocksAux_sizes _ _ _ _ _ _ _ _ _ false clsRes.2 hn0_le hblkB
                                have hnn : f.natDegree * f.natDegree ≤ X * X := Nat.mul_le_mul hn_le hn_le
                                have hQ1 : blkQRes.2.1.length ≤ X := hszQ.1.trans hn_le
                                have hQ2 : (blkQRes.2.1.map List.length).sum ≤ X * X := hszQ.2.1.trans hnn
                                have hQ3 : blkQRes.1.length ≤ X * X := hszQ.2.2.trans hnn
                                have hB1 : blkBRes.2.1.length ≤ X := hszB.1.trans hn_le
                                have hB2 : (blkBRes.2.1.map List.length).sum ≤ X * X := hszB.2.1.trans hnn
                                have hB3 : blkBRes.1.length ≤ X * X := hszB.2.2.trans hnn
                                have hargQ : f.natDegree + X + blkQRes.1.length + blkQRes.2.1.length +
                                    (blkQRes.2.1.map List.length).sum + 2 ≤ R_arg X :=
                                  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn_le le_rfl) hQ3) hQ1) hQ2) 2
                                have hargB : f.natDegree + X + blkBRes.1.length + blkBRes.2.1.length +
                                    (blkBRes.2.1.map List.length).sum + 2 ≤ R_arg X :=
                                  Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hn_le le_rfl) hB3) hB1) hB2) 2
                                have hcA : (lemmaBResolventsP f a 2 blkQRes.1 blkQRes.2.1).cost O ≤
                                    Kres * (R_arg X + 2) ^ Kres :=
                                  (hKres f a blkQRes.1 blkQRes.2.1).trans
                                    (Nat.mul_le_mul_left Kres (Nat.pow_le_pow_left (Nat.add_le_add_right hargQ 2) Kres))
                                have hcB : (lemmaBResolventsP f a 2 blkBRes.1 blkBRes.2.1).cost O ≤
                                    Kres * (R_arg X + 2) ^ Kres :=
                                  (hKres f a blkBRes.1 blkBRes.2.1).trans
                                    (Nat.mul_le_mul_left Kres (Nat.pow_le_pow_left (Nat.add_le_add_right hargB 2) Kres))
                                cases hresA : (lemmaBResolventsP f a 2 blkQRes.1 blkQRes.2.1).run O with
                                | none =>
                                  simp only [Prog.cost_pure', add_zero]
                                  exact (Nat.add_le_add hcA hcB).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
                                | some rARes =>
                                  cases hresB : (lemmaBResolventsP f a 2 blkBRes.1 blkBRes.2.1).run O with
                                  | none =>
                                    simp only [Prog.cost_pure', add_zero]
                                    exact (Nat.add_le_add hcA hcB).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
                                  | some rBRes =>
                                    dsimp only
                                    simp only [Prog.cost_bind]
                                    have houtA : polySize rARes.2.2.1 ≤ R_out X := by
                                      have h1 := hKout f a blkQRes.1 blkQRes.2.1 rARes.1 rARes.2.1 rARes.2.2.1 rARes.2.2.2 hresA
                                      exact (Nat.le_add_right _ _).trans (h1.trans
                                        (Nat.mul_le_mul_left Kout (Nat.pow_le_pow_left (Nat.add_le_add_right hargQ 2) Kout)))
                                    have houtB : polySize rBRes.2.2.1 + approxListSize rBRes.2.2.2 ≤ R_out X :=
                                      (hKout f a blkBRes.1 blkBRes.2.1 rBRes.1 rBRes.2.1 rBRes.2.2.1 rBRes.2.2.2 hresB).trans
                                        (Nat.mul_le_mul_left Kout (Nat.pow_le_pow_left (Nat.add_le_add_right hargB 2) Kout))
                                    have hdegB : rBRes.2.2.1.natDegree ≤ R_out X :=
                                      (natDegree_le_polySize _).trans ((Nat.le_add_right _ _).trans houtB)
                                    have hinB : inSize rBRes.2.2.1 rBRes.2.2.2 ≤ R_out X := houtB
                                    have hpsB : polySize rBRes.2.2.1 ≤ R_out X := (Nat.le_add_right _ _).trans houtB
                                    have hcLanB : (Core.landauLabP rBRes.2.2.1 rBRes.2.2.2 (rBRes.2.2.1.natDegree ^ 8)).cost O ≤
                                        Klan * ((R_out X) ^ 8 + R_out X + 2) ^ Klan :=
                                      (hKlan _ _ _).trans (Nat.mul_le_mul_left Klan
                                        (Nat.pow_le_pow_left (Nat.add_le_add_right
                                          (Nat.add_le_add (Nat.pow_le_pow_left hdegB 8) hinB) 2) Klan))
                                    have hcC3 : (c2CheckC3SubfieldP rARes.2.2.1 rBRes.2.2.1 (dQ / f₀)).cost O ≤
                                        Kc3 * (R_out X + R_out X + 2) ^ Kc3 :=
                                      (hKc3 _ _ _).trans (Nat.mul_le_mul_left Kc3
                                        (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add houtA hpsB) 2) Kc3))
                                    have htail0 : ∀ (b0 : Bool) (m : F3ClBGe2Model n),
                                        (if b0 = true then pure (some m) else pure none : GProg (Option (F3ClBGe2Model n))).cost O = 0 := by
                                      intro b0 m; cases b0 <;> rfl
                                    simp only [htail0, add_zero]
                                    exact (Nat.add_le_add hcA (Nat.add_le_add hcB (Nat.add_le_add hcLanB hcC3))).trans_eq
                                      (by dsimp only [Gam_cost]; ac_rfl)
    · rw [dite_eq_right_of_eq_false (eq_false hpe)]
      simp only [Prog.cost_pure']; exact Nat.zero_le _

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

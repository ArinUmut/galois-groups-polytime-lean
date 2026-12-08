import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvRecHelpers

/-!
# Recursive Engine Specification and Cost for `NormalSubgroupInv` (`SubgroupInvRec`)

Proves correctness and single-exponential recursive cost (`2 ^ O(|pts|) * poly(|input|)`) for
`normalSubgroupInvAuxP` and `normalSubgroupInvSLPP` (`Full_B_Algorithm.md` Theorem 3.1).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Arithmetic absorption helpers -/

section RecCostHelpers

private lemma list_length_le_sum_of_ne_nil {α : Type*} :
    ∀ l : List (List α), (∀ o ∈ l, o ≠ []) → l.length ≤ (l.map List.length).sum
  | [], _ => by simp
  | o :: tl, hne => by
    have ho : 1 ≤ o.length := List.length_pos_iff.2 (hne o List.mem_cons_self)
    have htl := list_length_le_sum_of_ne_nil tl fun x hx => hne x (List.mem_cons_of_mem _ hx)
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma rec_add_2Kr_le {a K C_rec q E r X₀ F : ℕ}
    (hq : 1 ≤ q) (h2r : 1 ≤ 2 ^ (E * r)) (hX1 : 1 ≤ X₀)
    (hK : K + 2 * a ≤ C_rec) (hKF : 4 * K ≤ F) (haF : 4 * a ≤ F)
    {c_a c_b : ℕ} (hca : c_a ≤ K * X₀ ^ (4 * K)) (hcb : c_b = 2 * a * X₀ ^ (4 * a)) :
    c_a + c_b ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by
  have h1 : c_a ≤ K * X₀ ^ F :=
    hca.trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right hX1 hKF))
  have h2 : c_b ≤ 2 * a * X₀ ^ F := by
    rw [hcb]; exact Nat.mul_le_mul_left (2 * a) (Nat.pow_le_pow_right hX1 haF)
  calc c_a + c_b ≤ K * X₀ ^ F + 2 * a * X₀ ^ F := Nat.add_le_add h1 h2
    _ = (K + 2 * a) * 1 * 1 * X₀ ^ F := by ring
    _ ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by gcongr

private lemma rec_mb_none_le {Ksub Ko Kmb Kr Kprim C_rec q E r X₀ F c_sub c_o c_mb c_prim : ℕ}
    (hq : 1 ≤ q) (hX1 : 1 ≤ X₀) (h2r : 1 ≤ 2 ^ (E * r))
    (hE : Kprim ≤ E) (hC : Ksub + Ko + Kmb + 2 * Kr + Kprim ≤ C_rec)
    (hFs : 4 * Ksub ≤ F) (hFo : 4 * Ko ≤ F) (hFmb : 4 * Kmb ≤ F)
    (hFr : 4 * Kr ≤ F) (hFp : 4 * Kprim ≤ F)
    (hs : c_sub ≤ Ksub * X₀ ^ (4 * Ksub)) (ho : c_o ≤ Ko * X₀ ^ (4 * Ko))
    (hmb : c_mb ≤ Kmb * X₀ ^ (4 * Kmb))
    (hp : c_prim ≤ Kprim * 2 ^ (Kprim * r) * X₀ ^ (4 * Kprim)) :
    c_sub + (c_o + (c_mb + c_prim)) + 2 * Kr * X₀ ^ (4 * Kr) ≤
      C_rec * q * 2 ^ (E * r) * X₀ ^ F := by
  have h1 : c_sub ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by
    calc c_sub ≤ Ksub * 1 * X₀ ^ (4 * Ksub) := by simpa using hs
      _ ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by gcongr
  have h2 : c_o ≤ Ko * 2 ^ (E * r) * X₀ ^ F := by
    calc c_o ≤ Ko * 1 * X₀ ^ (4 * Ko) := by simpa using ho
      _ ≤ Ko * 2 ^ (E * r) * X₀ ^ F := by gcongr
  have h3 : c_mb ≤ Kmb * 2 ^ (E * r) * X₀ ^ F := by
    calc c_mb ≤ Kmb * 1 * X₀ ^ (4 * Kmb) := by simpa using hmb
      _ ≤ Kmb * 2 ^ (E * r) * X₀ ^ F := by gcongr
  have h4 : c_prim ≤ Kprim * 2 ^ (E * r) * X₀ ^ F := hp.trans (by gcongr)
  have h5 : 2 * Kr * X₀ ^ (4 * Kr) ≤ (2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by
    calc 2 * Kr * X₀ ^ (4 * Kr) = (2 * Kr) * 1 * X₀ ^ (4 * Kr) := by ring
      _ ≤ (2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by gcongr
  calc c_sub + (c_o + (c_mb + c_prim)) + 2 * Kr * X₀ ^ (4 * Kr)
      ≤ Ksub * 2 ^ (E * r) * X₀ ^ F + (Ko * 2 ^ (E * r) * X₀ ^ F +
          (Kmb * 2 ^ (E * r) * X₀ ^ F + Kprim * 2 ^ (E * r) * X₀ ^ F)) +
          (2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by
        exact Nat.add_le_add (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4))) h5
    _ = (Ksub + Ko + Kmb + 2 * Kr + Kprim) * 1 * 2 ^ (E * r) * X₀ ^ F := by ring
    _ ≤ C_rec * q * 2 ^ (E * r) * X₀ ^ F := by gcongr

end RecCostHelpers

/-! ## 2. Step lemma, fueled induction, and top-level `normalSubgroupInvSLPP` specs -/

section MainSpecAndCost

set_option maxHeartbeats 400000 in
private theorem normalSubgroupInvAuxP_step {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980)
    {C_loc E_loc F_loc C_4b E_4b F_4b Kr Ksub Ko Kmb Kprim Kst Ksq Khom Kcomb : ℕ}
    (_hKr : ∀ (m : ℕ) (gs : List (Perm (Fin m))), (simsReduceP gs).cost O ≤ Kr * (m + gs.length + 2) ^ Kr)
    (hKsub : ∀ (m : ℕ) (hGens gGens : List (Perm (Fin m))),
      (isSubgroupGenP m hGens gGens).cost O ≤ Ksub * (m + hGens.length + gGens.length + 2) ^ Ksub)
    (hKo : ∀ (d : ℕ) (gens : List (Perm (Fin d))), (computeOrbitsP d gens).cost O ≤ Ko * (d + gens.length + 2) ^ Ko)
    (hFold : ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
      (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
        List (Fin f.natDegree) → GProg (SLP f.natDegree))
      (gReds uReds : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
      (orbs : List (List (Fin pts.length))),
      GoodInput f a ℓ → 0 < f.natDegree → NormalSubInvInput f ℓ M_amb gReds uReds pts →
      gReds.length ≤ f.natDegree * f.natDegree → uReds.length ≤ f.natDegree * f.natDegree →
      2 ≤ orbs.length → (orbs.map List.length).sum = pts.length →
      (∀ o ∈ orbs, o ≠ [] ∧ o.Nodup ∧ (∀ g ∈ genGroup gReds, ∀ i ∈ o, restrictPerm pts g i ∈ o)) →
      (∀ x : Fin pts.length, ∃ o ∈ orbs, x ∈ o) →
      (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        pts'.length < pts.length →
        (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup gReds) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
        (rec g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
            (M_amb + inSize f a + 2) ^ F) →
      ∀ (seen osRest : List (List (Fin pts.length))) (mReds ts_GM : List (Perm (Fin f.natDegree)))
        (zOpt : Option (SLP f.natDegree)),
        seen ++ osRest = orbs → FoldLoopInv f ℓ M_amb gReds uReds pts seen mReds ts_GM zOpt →
        NormalSubInvOut f ℓ M_amb gReds uReds pts
          ((intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).run O) ∧
        (intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).cost O ≤
          C_loc * ((genGroup uReds).relIndex (genGroup mReds) * osRest.length + 1) *
            2 ^ (E_loc * pts.length) * (M_amb + inSize f a + 2) ^ F_loc +
          C_rec * (2 * (genGroup uReds).relIndex (genGroup mReds) - 1) *
            2 ^ (E * (pts.length - 1)) * (M_amb + inSize f a + 2) ^ F)
    (hKmb : ∀ (d : ℕ) (gens : List (Perm (Fin d))),
      (findMaximalBlocksP d gens).cost O ≤ Kmb * (d + gens.length + 2) ^ Kmb)
    (hKprim : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree))) (gBGens uBGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      (primInvOnPtsP f a M B gGens gBGens uBGens).cost O ≤
        Kprim * 2 ^ (Kprim * B.length) *
          (M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2) ^ Kprim)
    (hKst : ∀ (m : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin m) → α → α)
      (gens : List (Perm (Fin m))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Kst * (cap + m + gens.length + 2) ^ Kst)
    (hKsq : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M : ℕ)
      (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      GoodInput f a ℓ → 0 < f.natDegree → pts ≠ [] → pts.Nodup →
      genGroup gGens ≤ GalLab f ℓ → genGroup uGens ≤ genGroup gGens → genGroup uGens ≠ genGroup gGens →
      ∀ (_hNorm : ((genGroup uGens).subgroupOf (genGroup gGens)).Normal),
      (∃ k : ℕ, Subgroup.derivedSeries (genGroup gGens ⧸ (genGroup uGens).subgroupOf (genGroup gGens)) k = ⊥) →
      (∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts) →
      genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens →
      (genGroup uGens).relIndex (GalLab f ℓ) ≤ M →
      (solvableQuotInvP f a M gGens uGens pts).cost O ≤
        2 ^ (Ksq * pts.length) * (Ksq * (M + gGens.length + uGens.length + inSize f a + 2) ^ Ksq))
    (hKhom : ∀ (m d : ℕ) (A_gens : List (Perm (Fin m))) (φ : Perm (Fin m) → Perm (Fin d))
      (H_gens : List (Perm (Fin d))) (cap : ℕ),
      (homPreimageP m d A_gens φ H_gens cap).cost O ≤
        Khom * (max cap 1) ^ Khom * (m + d + A_gens.length + H_gens.length + 2) ^ Khom)
    (hKcomb : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (gReds uReds : List (Perm (Fin f.natDegree))) (zTop zSub : SLP f.natDegree),
      zTop.WellFormed → zSub.WellFormed → (genGroup uReds).relIndex (genGroup gReds) ≤ M →
      genGroup uReds ≤ genGroup gReds →
      (combineTopInvP f a M gReds uReds zTop zSub).cost O ≤
        Kcomb * (M + gReds.length + uReds.length + zTop.size + zSub.size +
          zTop.deg + zSub.deg + inSize f a + 2) ^ Kcomb)
    (h4bSpec : ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
      (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
        List (Fin f.natDegree) → GProg (SLP f.natDegree))
      (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
      (g'Reds uReds g'B0Gens uB0Gens : List (Perm (Fin f.natDegree)))
      (orbU : List (Fin (b0 :: rest).length × Perm (Fin f.natDegree)))
      (G'_B0 : Subgroup (Perm (Fin f.natDegree))),
      1 ≤ E → GoodInput f a ℓ → 0 < f.natDegree → NormalSubInvInput f ℓ M_amb g'Reds uReds pts →
      g'Reds.length ≤ f.natDegree * f.natDegree → uReds.length ≤ f.natDegree * f.natDegree →
      IsPtsBlockSystem pts (b0 :: rest) (genGroup g'Reds) →
      2 ≤ (b0 :: rest).length → 2 ≤ b0.length → b0.length * (b0 :: rest).length = pts.length →
      (∀ b ∈ (b0 :: rest), b.length ≤ f.natDegree) →
      (∀ g, g ∈ G'_B0 ↔ g ∈ genGroup g'Reds ∧
        blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩) →
      genGroup g'B0Gens = G'_B0 → g'B0Gens.length ≤ f.natDegree * f.natDegree →
      genGroup uB0Gens = genGroup uReds ⊓ G'_B0 → uB0Gens.length ≤ f.natDegree * f.natDegree →
      ¬ genGroup (g'B0Gens.map (restrictPerm b0)) ≤ genGroup (uB0Gens.map (restrictPerm b0)) →
      (orbU.map Prod.fst).Nodup →
      (∀ p ∈ orbU, p.2 ∈ genGroup uReds ∧
        blockPermOf (b0 :: rest) p.2 ⟨0, Nat.zero_lt_succ _⟩ = p.1) →
      (∀ i : Fin (b0 :: rest).length, ∃ p ∈ orbU, p.1 = i) →
      IsLeftTransversal (genGroup uReds) (genGroup uReds ⊓ G'_B0) (orbU.map Prod.snd) →
      (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        (pts'.length < pts.length ∧
          (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) ∨
          (pts'.length = pts.length ∧
            2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
        (rec g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
            (M_amb + inSize f a + 2) ^ F) →
      NormalSubInvOut f ℓ M_amb g'Reds uReds pts
        ((subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O) ∧
      8 * (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).cost O ≤
        8 * (C_4b * 2 ^ (E_4b * pts.length) * (M_amb + inSize f a + 2) ^ F_4b) +
        5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) *
          2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F))
    {fuel : ℕ} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hn : 0 < f.natDegree) {M_amb : ℕ}
    {gGens uGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (hIn : NormalSubInvInput f ℓ M_amb gGens uGens pts)
    (hrec : ∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
      (pts'.length < pts.length ∧
        (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) ∨
        (pts'.length = pts.length ∧
          2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) →
      NormalSubInvInput f ℓ M_amb g' u' pts' →
      g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
      let C_rec := 8 * (2 * Kr + 3 * Ksub + Ko + 2 * C_loc + Kmb + Kprim + Khom + 2 * Kst + Ksq + C_4b + Kcomb + 10)
      let E := max E_loc (max Kprim (max Ksq (max E_4b (max (4 * Kcomb) 2))))
      let F := max (F_loc + 1) (max F_4b (max (4 * Kr) (max (4 * Ksub) (max (4 * Ko)
        (max (4 * Kmb) (max (4 * Kprim) (max (4 * Kst) (max (4 * Ksq) (max (5 * Khom) (18 * Kcomb))))))))))
      NormalSubInvOut f ℓ M_amb g' u' pts' ((normalSubgroupInvAuxP f a M_amb fuel g' u' pts').run O) ∧
      (normalSubgroupInvAuxP f a M_amb fuel g' u' pts').cost O ≤
        C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
          (M_amb + inSize f a + 2) ^ F) :
    let C_rec := 8 * (2 * Kr + 3 * Ksub + Ko + 2 * C_loc + Kmb + Kprim + Khom + 2 * Kst + Ksq + C_4b + Kcomb + 10)
    let E := max E_loc (max Kprim (max Ksq (max E_4b (max (4 * Kcomb) 2))))
    let F := max (F_loc + 1) (max F_4b (max (4 * Kr) (max (4 * Ksub) (max (4 * Ko)
      (max (4 * Kmb) (max (4 * Kprim) (max (4 * Kst) (max (4 * Ksq) (max (5 * Khom) (18 * Kcomb))))))))))
    NormalSubInvOut f ℓ M_amb gGens uGens pts
      ((normalSubgroupInvAuxP f a M_amb (fuel + 1) gGens uGens pts).run O) ∧
    ∃ c_tail : ℕ,
      (normalSubgroupInvAuxP f a M_amb (fuel + 1) gGens uGens pts).cost O =
        (simsReduceP gGens).cost O + (simsReduceP uGens).cost O + c_tail ∧
      c_tail + 2 * Kr * (M_amb + inSize f a + 2) ^ (4 * Kr) ≤
        C_rec * (genGroup uGens).relIndex (genGroup gGens) * 2 ^ (E * pts.length) *
          (M_amb + inSize f a + 2) ^ F := by
  intro C_rec E F
  let n := f.natDegree
  let r := pts.length
  let X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_X : n ≤ X₀ := (natDegree_le_inSize f a).trans (by omega)
  have hn2X : n + 2 ≤ X₀ := by dsimp [X₀]; have := natDegree_le_inSize f a; omega
  have hnsq : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
  have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  have h4X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
  have hr_n : r ≤ n := by simpa [r, Fintype.card_fin] using hIn.2.1.length_le_card
  set gReds := (simsReduceP gGens).run O
  set uReds := (simsReduceP uGens).run O
  have hgReds := simsReduceP_spec O gGens
  have huReds := simsReduceP_spec O uGens
  have hglen : gReds.length ≤ n * n := hgReds.2
  have hulen : uReds.length ≤ n * n := huReds.2
  have hInR : NormalSubInvInput f ℓ M_amb gReds uReds pts :=
    normalSubInvInput_congr hgReds.1.symm huReds.1.symm hIn
  have hrel_eq : (genGroup uReds).relIndex (genGroup gReds) = (genGroup uGens).relIndex (genGroup gGens) :=
    subgroup_relIndex_congr huReds.1 hgReds.1
  have hq1 : 1 ≤ (genGroup uGens).relIndex (genGroup gGens) := relIndex_pos' _ _
  have h2r : 1 ≤ 2 ^ (E * r) := Nat.one_le_pow _ 2 (by decide)
  have hE2 : 2 ≤ E :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hE_loc : E_loc ≤ E := le_max_left _ _
  have hE_prim : Kprim ≤ E := (le_max_left _ _).trans (le_max_right _ _)
  have hE_sq : Ksq ≤ E := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hE_4b : E_4b ≤ E :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hE_comb : 4 * Kcomb ≤ E :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hF_loc : F_loc + 1 ≤ F := le_max_left _ _
  have hF_4b : F_4b ≤ F := (le_max_left _ _).trans (le_max_right _ _)
  have hF_r : 4 * Kr ≤ F := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hF_sub : 4 * Ksub ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hF_o : 4 * Ko ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))
  have hF_mb : 4 * Kmb ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hF_prim : 4 * Kprim ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hF_st : 4 * Kst ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))))
  have hF_sq : 4 * Ksq ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))
  have hF_hom : 5 * Khom ≤ F :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))))
  have hF_comb : 18 * Kcomb ≤ F :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))))))
  let progBody : GProg (SLP n) :=
    if pts.length ≤ 1 then
      pure ⟨[.const 0]⟩
    else do
      let uEq ← isSubgroupGenP n gReds uReds
      if uEq then
        pure ⟨[.const 0]⟩
      else do
        let gOnPts := gReds.map (restrictPerm pts)
        let os ← computeOrbitsP pts.length gOnPts
        if 2 ≤ os.length then
          intransFoldAuxP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) gReds uReds pts gReds [1] none os
        else do
          let mb ← findMaximalBlocksP pts.length gOnPts
          match mb with
          | none =>
            let B := pts.map fun x => [x]
            primInvOnPtsP f a M_amb B gReds (gReds.map (blockPermOf B)) (uReds.map (blockPermOf B))
          | some B0 =>
            let B := B0.map fun b => b.map fun i : Fin pts.length => pts[i]
            match B with
            | [] => pure ⟨[.const 0]⟩
            | b0 :: rest => do
              let idx0 : Fin (b0 :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
              let gBGens := gReds.map (blockPermOf (b0 :: rest))
              let uBGens := uReds.map (blockPermOf (b0 :: rest))
              let bG'eq ← isSubgroupGenP (b0 :: rest).length gBGens uBGens
              if bG'eq then do
                let stU ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length
                let stG' ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) gReds idx0 (b0 :: rest).length
                let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
                if b4a then
                  solvableQuotInvP f a M_amb gReds uReds pts
                else
                  subcase4bInvP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) pts b0 rest
                    gReds uReds stG'.1 stU.1 stU.2
              else do
                let zTop ← primInvOnPtsP f a M_amb (b0 :: rest) gReds gBGens uBGens
                let prG' ← homPreimageP n (b0 :: rest).length gReds (blockPermOf (b0 :: rest)) uBGens M_amb
                let g'Reds := prG'.1
                let bG'U ← isSubgroupGenP n g'Reds uReds
                if bG'U then pure zTop
                else do
                  let stU ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length
                  let z'_U ←
                    if !(stU.2.length == (b0 :: rest).length) then
                      normalSubgroupInvAuxP f a M_amb fuel g'Reds uReds pts
                    else do
                      let stG' ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) g'Reds idx0 (b0 :: rest).length
                      let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
                      if b4a then
                        solvableQuotInvP f a M_amb g'Reds uReds pts
                      else
                        subcase4bInvP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) pts b0 rest
                          g'Reds uReds stG'.1 stU.1 stU.2
                  combineTopInvP f a M_amb gReds uReds zTop z'_U
  have haux_run : (normalSubgroupInvAuxP f a M_amb (fuel + 1) gGens uGens pts).run O = progBody.run O := by
    rw [normalSubgroupInvAuxP, Prog.run_bind, Prog.run_bind]; rfl
  have haux_cost : (normalSubgroupInvAuxP f a M_amb (fuel + 1) gGens uGens pts).cost O =
      (simsReduceP gGens).cost O + (simsReduceP uGens).cost O + progBody.cost O := by
    rw [normalSubgroupInvAuxP, Prog.cost_bind, Prog.cost_bind]; exact (add_assoc _ _ _).symm
  by_cases hpts1 : pts.length ≤ 1
  · have hout : NormalSubInvOut f ℓ M_amb gGens uGens pts ⟨[.const 0]⟩ :=
      normalSubInvOut_congr hgReds.1 huReds.1
        (constZeroSLP_spec (genGroup_eq_of_pts_len_le_one hInR hpts1))
    refine ⟨?_, 0, ?_, ?_⟩
    · rw [haux_run]; dsimp only [progBody]; simp only [hpts1, ↓reduceIte, Prog.run_pure']; exact hout
    · rw [haux_cost]; dsimp only [progBody]; simp only [hpts1, ↓reduceIte, Prog.cost_pure', add_zero]
    · exact rec_add_2Kr_le hq1 h2r hX1 (by dsimp [C_rec]; omega) hF_r hF_r
        (by exact Nat.zero_le _) rfl
  have h2pts : 2 ≤ pts.length := by omega
  have hr1 : 1 ≤ r := by omega
  have hsub_cost : (isSubgroupGenP n gReds uReds).cost O ≤ Ksub * X₀ ^ (4 * Ksub) := by
    have harg : n + gReds.length + uReds.length + 2 ≤ X₀ ^ 4 := by
      calc n + gReds.length + uReds.length + 2
          = (n + 2) + (gReds.length + uReds.length) := by omega
        _ ≤ X₀ ^ 2 + (X₀ ^ 2 + X₀ ^ 2) :=
            Nat.add_le_add (hn2X.trans hXsq) (Nat.add_le_add (hglen.trans hnsq) (hulen.trans hnsq))
        _ ≤ 4 * X₀ ^ 2 := by omega
        _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
        _ = X₀ ^ 4 := by ring
    exact (hKsub n gReds uReds).trans
      ((Nat.mul_le_mul_left Ksub (Nat.pow_le_pow_left harg Ksub)).trans_eq (by rw [← pow_mul]))
  cases huEq : (isSubgroupGenP n gReds uReds).run O with
  | true =>
    have hUG_eq : genGroup uReds = genGroup gReds :=
      le_antisymm hInR.2.2.2.1 ((isSubgroupGenP_spec O n gReds uReds).1 huEq)
    have hout : NormalSubInvOut f ℓ M_amb gGens uGens pts ⟨[.const 0]⟩ :=
      normalSubInvOut_congr hgReds.1 huReds.1 (constZeroSLP_spec hUG_eq)
    refine ⟨?_, (isSubgroupGenP n gReds uReds).cost O, ?_, ?_⟩
    · rw [haux_run]; dsimp only [progBody]
      simp only [hpts1, ↓reduceIte, Prog.run_bind, huEq, Prog.run_pure']; exact hout
    · rw [haux_cost]; dsimp only [progBody]
      simp only [hpts1, ↓reduceIte, Prog.cost_bind, huEq, Prog.cost_pure', add_zero]
    · exact rec_add_2Kr_le hq1 h2r hX1 (by dsimp [C_rec]; omega) hF_sub hF_r hsub_cost rfl
  | false =>
    have hUne : genGroup uReds ≠ genGroup gReds := by
      intro heq
      have hT := (isSubgroupGenP_spec O n gReds uReds).2 heq.ge
      rw [huEq] at hT; exact Bool.false_ne_true hT
    set gOnPts := gReds.map (restrictPerm pts)
    have hos_spec := computeOrbitsP_spec O (by omega : 1 ≤ r) gOnPts
    set os := (computeOrbitsP r gOnPts).run O
    have ho_cost : (computeOrbitsP r gOnPts).cost O ≤ Ko * X₀ ^ (4 * Ko) := by
      have harg : r + gOnPts.length + 2 ≤ X₀ ^ 4 := by
        simp only [gOnPts, List.length_map]
        calc r + gReds.length + 2
            = (r + 2) + gReds.length := by omega
          _ ≤ X₀ ^ 2 + X₀ ^ 2 :=
              Nat.add_le_add ((Nat.add_le_add_right hr_n 2).trans (hn2X.trans hXsq)) (hglen.trans hnsq)
          _ ≤ 4 * X₀ ^ 2 := by omega
          _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
          _ = X₀ ^ 4 := by ring
      exact (hKo r gOnPts).trans
        ((Nat.mul_le_mul_left Ko (Nat.pow_le_pow_left harg Ko)).trans_eq (by rw [← pow_mul]))
    have hrec' : ∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        (pts'.length < pts.length ∧
          (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup gReds)) ∨
          (pts'.length = pts.length ∧
            2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup gReds)) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((normalSubgroupInvAuxP f a M_amb fuel g' u' pts').run O) ∧
        (normalSubgroupInvAuxP f a M_amb fuel g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
            (M_amb + inSize f a + 2) ^ F := by
      intro g' u' pts' hdec hIn' hg' hu'
      refine hrec g' u' pts' ?_ hIn' hg' hu'
      rwa [← hrel_eq]
    by_cases hos2 : 2 ≤ os.length
    · have hFoldCall := hFold C_rec E F f a ℓ M_amb (normalSubgroupInvAuxP f a M_amb fuel)
        gReds uReds pts os hg hn hInR hglen hulen hos2 hos_spec.2.2.2.2
        (fun o ho => ⟨(hos_spec.2.1 o ho).1, (hos_spec.2.1 o ho).2.1,
          fun g hg i hi => (hos_spec.2.1 o ho).2.2.1 (restrictPerm pts g)
            (genGroup_restrictPerm_mem hInR.2.1 hInR.2.2.2.2.2.2.1 rfl hg) i hi⟩)
        hos_spec.2.2.2.1
        (fun g' u' pts' hlt hq' => hrec' g' u' pts' (Or.inl ⟨hlt, hq'⟩))
        [] os gReds [1] none rfl
        ⟨hglen, hInR.2.2.2.1, le_rfl, isLeftTransversal_self_one _, rfl,
          (fun _ h => nomatch h), rfl⟩
      have hos_le : os.length ≤ X₀ := by
        have h1 := list_length_le_sum_of_ne_nil os fun o ho => (hos_spec.2.1 o ho).1
        rw [hos_spec.2.2.2.2] at h1
        exact h1.trans (hr_n.trans hn_X)
      have hout := normalSubInvOut_congr hgReds.1 huReds.1 hFoldCall.1
      refine ⟨?_, (isSubgroupGenP n gReds uReds).cost O +
          ((computeOrbitsP r gOnPts).cost O +
            (intransFoldAuxP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) gReds uReds pts gReds [1] none os).cost O),
          ?_, ?_⟩
      · rw [haux_run]; dsimp only [progBody]
        simp only [hpts1, ↓reduceIte]; rw [Prog.run_bind, huEq]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.run_bind]
        change NormalSubInvOut f ℓ M_amb gGens uGens pts (Prog.run O (if 2 ≤ os.length then _ else _)); simp only [hos2, ↓reduceIte]; exact hout
      · rw [haux_cost]; congr 1; dsimp only [progBody]
        simp only [hpts1, ↓reduceIte]; rw [Prog.cost_bind, huEq]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.cost_bind]
        dsimp only [gOnPts, os]
        change _ + (_ + Prog.cost O (if 2 ≤ os.length then _ else _)) = _
        simp only [hos2, ↓reduceIte]; rfl
      · have hloc : (isSubgroupGenP n gReds uReds).cost O + (computeOrbitsP r gOnPts).cost O +
            2 * Kr * X₀ ^ (4 * Kr) ≤ (Ksub + Ko + 2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by
          have hs' : (isSubgroupGenP n gReds uReds).cost O ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by
            calc _ ≤ Ksub * 1 * X₀ ^ (4 * Ksub) := by simpa using hsub_cost
              _ ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have ho' : (computeOrbitsP r gOnPts).cost O ≤ Ko * 2 ^ (E * r) * X₀ ^ F := by
            calc _ ≤ Ko * 1 * X₀ ^ (4 * Ko) := by simpa using ho_cost
              _ ≤ Ko * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have hr' : 2 * Kr * X₀ ^ (4 * Kr) ≤ (2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by
            calc _ = (2 * Kr) * 1 * X₀ ^ (4 * Kr) := by ring
              _ ≤ (2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by gcongr
          calc _ ≤ Ksub * 2 ^ (E * r) * X₀ ^ F + Ko * 2 ^ (E * r) * X₀ ^ F +
                  (2 * Kr) * 2 ^ (E * r) * X₀ ^ F :=
                Nat.add_le_add (Nat.add_le_add hs' ho') hr'
            _ = (Ksub + Ko + 2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by ring
        have hfb : (intransFoldAuxP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) gReds uReds pts gReds [1] none os).cost O ≤
            C_loc * ((genGroup uGens).relIndex (genGroup gGens) * os.length + 1) *
              2 ^ (E_loc * r) * X₀ ^ F_loc +
            C_rec * (2 * (genGroup uGens).relIndex (genGroup gGens) - 1) *
              2 ^ (E * (r - 1)) * X₀ ^ F := by
          simpa only [hrel_eq] using hFoldCall.2
        have htot := rec_fold_body_le hE2 hE_loc hF_loc hr1 hos_le hq1 hX1
          (by dsimp [C_rec]; omega) hfb _ hloc
        calc (isSubgroupGenP n gReds uReds).cost O +
              ((computeOrbitsP r gOnPts).cost O +
                (intransFoldAuxP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) gReds uReds pts gReds [1] none os).cost O) +
              2 * Kr * X₀ ^ (4 * Kr)
            = ((isSubgroupGenP n gReds uReds).cost O + (computeOrbitsP r gOnPts).cost O +
                2 * Kr * X₀ ^ (4 * Kr)) +
              (intransFoldAuxP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) gReds uReds pts gReds [1] none os).cost O := by ring
          _ ≤ _ := htot
    have htrans0 : ∀ x y : Fin r, ∃ g ∈ genGroup gOnPts, g x = y :=
      transitive_of_orbits_lt_two hos_spec.1 hos_spec.2.1 hos_spec.2.2.2.1 hos2
    have hmb_cost : (findMaximalBlocksP r gOnPts).cost O ≤ Kmb * X₀ ^ (4 * Kmb) := by
      have harg : r + gOnPts.length + 2 ≤ X₀ ^ 4 := by
        simp only [gOnPts, List.length_map]
        calc r + gReds.length + 2
            = (r + 2) + gReds.length := by omega
          _ ≤ X₀ ^ 2 + X₀ ^ 2 :=
              Nat.add_le_add ((Nat.add_le_add_right hr_n 2).trans hn2X |>.trans hXsq) (hglen.trans hnsq)
          _ ≤ 4 * X₀ ^ 2 := by omega
          _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
          _ = X₀ ^ 4 := by ring
      exact (hKmb r gOnPts).trans
        ((Nat.mul_le_mul_left Kmb (Nat.pow_le_pow_left harg Kmb)).trans_eq (by rw [← pow_mul]))
    have hmb_spec := findMaximalBlocksP_spec O h2pts htrans0
    cases hmb : (findMaximalBlocksP r gOnPts).run O with
    | none =>
      rw [hmb] at hmb_spec
      have hprim_call := rec_branch_mb_none hO hPS hKprim hg h2pts hInR hglen hulen hUne hmb_spec
      have hout := normalSubInvOut_congr hgReds.1 huReds.1 hprim_call.1
      let B := pts.map fun x => [x]
      refine ⟨?_, (isSubgroupGenP n gReds uReds).cost O +
          ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
            (primInvOnPtsP f a M_amb B gReds (gReds.map (blockPermOf B)) (uReds.map (blockPermOf B))).cost O)),
          ?_, ?_⟩
      · rw [haux_run]; dsimp only [progBody]
        simp only [hpts1, ↓reduceIte]; rw [Prog.run_bind, huEq]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.run_bind]
        have h2f : ¬ (2 ≤ os.length) := hos2
        change NormalSubInvOut f ℓ M_amb gGens uGens pts (Prog.run O (if 2 ≤ os.length then _ else _))
        simp only [h2f, ↓reduceIte]; rw [Prog.run_bind, hmb]
        exact hout
      · rw [haux_cost]; congr 1; dsimp only [progBody]
        simp only [hpts1, ↓reduceIte]; rw [Prog.cost_bind, huEq]
        simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.cost_bind]
        dsimp only [gOnPts, os]
        change _ + (_ + Prog.cost O (if 2 ≤ os.length then _ else _)) = _
        simp only [hos2, ↓reduceIte]; rw [Prog.cost_bind, hmb]
      · exact rec_mb_none_le hq1 hX1 h2r hE_prim (by dsimp [C_rec]; omega)
          hF_sub hF_o hF_mb hF_r hF_prim hsub_cost ho_cost hmb_cost hprim_call.2
    | some B0 =>
      rw [hmb] at hmb_spec
      obtain ⟨h1B0, hB0r, hIs0, hnd0, hPrim0⟩ := hmb_spec
      have h_lift := isPtsBlockSystem_lift hInR.1 hInR.2.1 hInR.2.2.2.2.2.2.1 rfl
        h1B0 hB0r hIs0 hnd0 hPrim0 htrans0
      let B := B0.map fun b => b.map fun i : Fin pts.length => pts[i]
      have hB_ne : B ≠ [] := fun hemp => by
        have hl : B.length = B0.length := List.length_map _
        rw [hemp] at hl; simp at hl; omega
      cases hB_eq : B with
      | nil => exact absurd hB_eq hB_ne
      | cons b0 rest =>
        obtain ⟨b0', rest', hB', hb0'_len, hB'_mul, _⟩ := h_lift.2.2.2.1
        have hB_unfold : B0.map (fun b => b.map fun i : Fin pts.length => pts[i]) = b0 :: rest := hB_eq
        rw [hB_unfold] at hB' hB'_mul
        cases hB'
        have hIs : IsPtsBlockSystem pts (b0 :: rest) (genGroup gReds) := hB_unfold ▸ h_lift.1
        have h2B : 2 ≤ (b0 :: rest).length := hB_unfold ▸ h_lift.2.1
        have hBall : ∀ b ∈ (b0 :: rest), b.length ≤ n := fun b hb => h_lift.2.2.2.2.1 b (hB_unfold ▸ hb)
        have hPrimB : MulAction.IsPreprimitive (genGroup (gReds.map (blockPermOf (b0 :: rest))))
            (Fin (b0 :: rest).length) := hB_unfold ▸ h_lift.2.2.2.2.2.1
        have hpre_cost : (isSubgroupGenP n gReds uReds).cost O +
            ((computeOrbitsP r gOnPts).cost O + (findMaximalBlocksP r gOnPts).cost O) +
            2 * Kr * X₀ ^ (4 * Kr) ≤ (Ksub + Ko + Kmb + 2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by
          have hs' : (isSubgroupGenP n gReds uReds).cost O ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by
            calc _ ≤ Ksub * 1 * X₀ ^ (4 * Ksub) := by simpa using hsub_cost
              _ ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have ho' : (computeOrbitsP r gOnPts).cost O ≤ Ko * 2 ^ (E * r) * X₀ ^ F := by
            calc _ ≤ Ko * 1 * X₀ ^ (4 * Ko) := by simpa using ho_cost
              _ ≤ Ko * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have hmb' : (findMaximalBlocksP r gOnPts).cost O ≤ Kmb * 2 ^ (E * r) * X₀ ^ F := by
            calc _ ≤ Kmb * 1 * X₀ ^ (4 * Kmb) := by simpa using hmb_cost
              _ ≤ Kmb * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have hr' : 2 * Kr * X₀ ^ (4 * Kr) ≤ (2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by
            calc _ = (2 * Kr) * 1 * X₀ ^ (4 * Kr) := by ring
              _ ≤ (2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by gcongr
          calc _ ≤ Ksub * 2 ^ (E * r) * X₀ ^ F +
                  (Ko * 2 ^ (E * r) * X₀ ^ F + Kmb * 2 ^ (E * r) * X₀ ^ F) +
                  (2 * Kr) * 2 ^ (E * r) * X₀ ^ F :=
                Nat.add_le_add (Nat.add_le_add hs' (Nat.add_le_add ho' hmb')) hr'
            _ = (Ksub + Ko + Kmb + 2 * Kr) * 2 ^ (E * r) * X₀ ^ F := by ring
        let idx0 : Fin (b0 :: rest).length := ⟨0, Nat.zero_lt_succ _⟩
        let gBGens := gReds.map (blockPermOf (b0 :: rest))
        let uBGens := uReds.map (blockPermOf (b0 :: rest))
        cases hbG'eq : (isSubgroupGenP (b0 :: rest).length gBGens uBGens).run O with
        | true =>
          have hb_sub : (isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O ≤
              Ksub * 2 ^ (E * r) * X₀ ^ F := by
            have hB_n : (b0 :: rest).length ≤ n := by
              have hlen : (b0 :: rest).length < r := hB_unfold ▸ h_lift.2.2.1
              exact (hlen.le).trans hr_n
            have harg : (b0 :: rest).length + gBGens.length + uBGens.length + 2 ≤ X₀ ^ 4 := by
              simp only [gBGens, uBGens, List.length_map]
              calc (b0 :: rest).length + gReds.length + uReds.length + 2
                  = ((b0 :: rest).length + 2) + (gReds.length + uReds.length) := by omega
                _ ≤ X₀ ^ 2 + (X₀ ^ 2 + X₀ ^ 2) :=
                    Nat.add_le_add ((Nat.add_le_add_right hB_n 2).trans hn2X |>.trans hXsq)
                      (Nat.add_le_add (hglen.trans hnsq) (hulen.trans hnsq))
                _ ≤ 4 * X₀ ^ 2 := by omega
                _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
                _ = X₀ ^ 4 := by ring
            have hc0 := (hKsub (b0 :: rest).length gBGens uBGens).trans
              ((Nat.mul_le_mul_left Ksub (Nat.pow_le_pow_left harg Ksub)).trans_eq (by rw [← pow_mul]))
            calc _ ≤ Ksub * 1 * X₀ ^ (4 * Ksub) := by simpa using hc0
              _ ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have hUK_blk : ∀ g ∈ genGroup gReds, ∃ u ∈ genGroup uReds,
              blockPermOf (b0 :: rest) u = blockPermOf (b0 :: rest) g := by
            intro g hgG
            have hle := (isSubgroupGenP_spec O (b0 :: rest).length gBGens uBGens).1 hbG'eq
            have hmap := genGroup_map_blockPermOf_eq hIs hInR.2.2.2.2.2.2.1 le_rfl rfl
            have hgBG : blockPermOf (b0 :: rest) g ∈ genGroup uBGens := by
              apply hle
              rw [hmap]
              exact ⟨⟨g, hgG⟩, by change g ∈ genGroup gReds; exact hgG, rfl⟩
            exact blockPermOf_mem_exists hIs hInR.2.2.2.2.2.2.1 hInR.2.2.2.1 rfl hgBG
          have hactU := isLeftAction_blockPermOf hIs hInR.2.2.2.2.2.2.1 hInR.2.2.2.1
          have hcapB : 1 ≤ (b0 :: rest).length := by omega
          have hfinU : ∃ S : Finset (Fin (b0 :: rest).length), S.card ≤ (b0 :: rest).length ∧
              ∀ g ∈ genGroup uReds, blockPermOf (b0 :: rest) g idx0 ∈ S :=
            ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
          have hstU_spec := actionStabP_spec O hcapB hactU hfinU
          set stU := (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length).run O
          have hstU_cov : ∀ i : Fin (b0 :: rest).length, ∃ p ∈ stU.2, p.1 = i :=
            fun i => by
              obtain ⟨g, hgG, hg_bp⟩ := blockPerm_transitive_of_onPts hInR.2.1 hIs hInR.2.2.2.2.2.2.1
                rfl htrans0 idx0 i
              obtain ⟨u', hu'U, hu'_bp⟩ := hUK_blk g hgG
              obtain ⟨p, hp, hp1⟩ := hstU_spec.2.2.2.2.2.1 u' hu'U
              exact ⟨p, hp, hp1.trans (by rw [hu'_bp, hg_bp])⟩
          have hc_stU : (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0
              (b0 :: rest).length).cost O ≤ Kst * 2 ^ (E * r) * X₀ ^ F := by
            have hB_n : (b0 :: rest).length ≤ n := by
              have hlen : (b0 :: rest).length < r := hB_unfold ▸ h_lift.2.2.1
              exact (hlen.le).trans hr_n
            have harg : (b0 :: rest).length + n + uReds.length + 2 ≤ X₀ ^ 4 := by
              calc (b0 :: rest).length + n + uReds.length + 2
                  = (b0 :: rest).length + (n + 2) + uReds.length := by omega
                _ ≤ X₀ ^ 2 + X₀ ^ 2 + X₀ ^ 2 :=
                    Nat.add_le_add (Nat.add_le_add (hB_n.trans hn_X |>.trans hXsq) (hn2X.trans hXsq))
                      (hulen.trans hnsq)
                _ ≤ 4 * X₀ ^ 2 := by omega
                _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
                _ = X₀ ^ 4 := by ring
            have hc0 := (hKst n (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length).trans
              ((Nat.mul_le_mul_left Kst (Nat.pow_le_pow_left harg Kst)).trans_eq (by rw [← pow_mul]))
            calc _ ≤ Kst * 1 * X₀ ^ (4 * Kst) := by simpa using hc0
              _ ≤ Kst * 2 ^ (E * r) * X₀ ^ F := by gcongr
          have h4a_call := rec_branch_sub4a_or_4b hO hA hPS hKst hKsub hKsq h4bSpec hg hn
            (normalSubgroupInvAuxP f a M_amb fuel) pts b0 rest gReds uReds
            (by omega : 1 ≤ E) hInR hglen hulen hIs h2B hb0'_len hB'_mul hBall hUK_blk hUne
            stU.1 stU.2 hactU hstU_spec.1 hstU_spec.2.1 hstU_spec.2.2.1 hstU_spec.2.2.2.2.1
            hstU_cov hstU_spec.2.2.2.2.2.2 hrec'
          set subProg : GProg (SLP n) := do
            let stG' ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) gReds idx0 (b0 :: rest).length
            let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
            if b4a then
              solvableQuotInvP f a M_amb gReds uReds pts
            else
              subcase4bInvP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) pts b0 rest
                gReds uReds stG'.1 stU.1 stU.2
          have hout := normalSubInvOut_congr hgReds.1 huReds.1 h4a_call.1
          let C_loc_4 := Kst + Ksub + Ksq + C_4b
          let E_loc_4 := max Ksq E_4b
          let F_loc_4 := max (4 * Kst) (max (4 * Ksub) (max (4 * Ksq) F_4b))
          have hE_4 : E_loc_4 ≤ E := max_le hE_sq hE_4b
          have hF_4 : F_loc_4 ≤ F := max_le hF_st (max_le hF_sub (max_le hF_sq hF_4b))
          have hc_pre4 : (isSubgroupGenP n gReds uReds).cost O +
              ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
                ((isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O +
                  (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length).cost O))) +
              2 * Kr * X₀ ^ (4 * Kr) ≤
              (Ksub + Ko + Kmb + 2 * Kr + Ksub + Kst) * 2 ^ (E * r) * X₀ ^ F := by
            calc _ = ((isSubgroupGenP n gReds uReds).cost O +
                      ((computeOrbitsP r gOnPts).cost O + (findMaximalBlocksP r gOnPts).cost O) +
                      2 * Kr * X₀ ^ (4 * Kr)) +
                    ((isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O +
                      (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length).cost O) := by ring
              _ ≤ (Ksub + Ko + Kmb + 2 * Kr) * 2 ^ (E * r) * X₀ ^ F +
                    (Ksub * 2 ^ (E * r) * X₀ ^ F + Kst * 2 ^ (E * r) * X₀ ^ F) :=
                  Nat.add_le_add hpre_cost (Nat.add_le_add hb_sub hc_stU)
              _ = (Ksub + Ko + Kmb + 2 * Kr + Ksub + Kst) * 2 ^ (E * r) * X₀ ^ F := by ring
          have hbody4 : 8 * subProg.cost O ≤
              8 * ((Ksub + Ko + Kmb + 2 * Kr + C_loc_4 + Ksub + Kst) * 2 ^ (E * r) * X₀ ^ F) +
              5 * (C_rec * (genGroup uGens).relIndex (genGroup gGens) * 2 ^ (E * r) * X₀ ^ F) := by
            have h1 : C_loc_4 * 2 ^ (E_loc_4 * r) * X₀ ^ F_loc_4 ≤
                (Ksub + Ko + Kmb + 2 * Kr + C_loc_4 + Ksub + Kst) * 2 ^ (E * r) * X₀ ^ F := by
              have hcl : C_loc_4 ≤ Ksub + Ko + Kmb + 2 * Kr + C_loc_4 + Ksub + Kst := by omega
              have h2p : 2 ^ (E_loc_4 * r) ≤ 2 ^ (E * r) :=
                Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r hE_4)
              have hXp : X₀ ^ F_loc_4 ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 hF_4
              exact Nat.mul_le_mul (Nat.mul_le_mul hcl h2p) hXp
            have hstep4 := h4a_call.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 8 h1) _)
            dsimp only [r, X₀]; rw [← hrel_eq]; exact hstep4
          have hpre4' : (isSubgroupGenP n gReds uReds).cost O +
              ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
                ((isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O +
                  (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length).cost O))) +
              2 * Kr * X₀ ^ (4 * Kr) ≤
              (Ksub + Ko + Kmb + 2 * Kr + C_loc_4 + Ksub + Kst) * 2 ^ (E * r) * X₀ ^ F :=
            hc_pre4.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp [C_loc_4]; omega)))
          have hC4 : 4 * (2 * (Ksub + Ko + Kmb + 2 * Kr + C_loc_4 + Ksub + Kst)) ≤ C_rec := by
            dsimp [C_rec, C_loc_4]; omega
          have hpre4'' : _ ≤ (Ksub + Ko + Kmb + 2 * Kr + C_loc_4 + Ksub + Kst) * (2 ^ (E * r) * X₀ ^ F) :=
            hpre4'.trans_eq (mul_assoc _ _ _)
          have hbody4'' : 8 * subProg.cost O ≤
              8 * ((Ksub + Ko + Kmb + 2 * Kr + C_loc_4 + Ksub + Kst) * (2 ^ (E * r) * X₀ ^ F)) +
              5 * (C_rec * (genGroup uGens).relIndex (genGroup gGens) * (2 ^ (E * r) * X₀ ^ F)) := by
            rw [← mul_assoc _ (2 ^ (E * r)) (X₀ ^ F), ← mul_assoc (C_rec * _) (2 ^ (E * r)) (X₀ ^ F)]
            exact hbody4
          have hmul8 := (rec_mul8_absorb hq1 (Nat.mul_pos h2r (Nat.pow_pos (by omega : 0 < X₀)))
            hpre4'' hbody4'' hC4).trans_eq (mul_assoc _ _ _).symm
          refine ⟨?_, (isSubgroupGenP n gReds uReds).cost O +
              ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
                ((isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O +
                  ((actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length).cost O +
                    subProg.cost O)))), ?_, ?_⟩
          · rw [haux_run]; dsimp only [progBody]
            simp only [hpts1, ↓reduceIte]; rw [Prog.run_bind, huEq]
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.run_bind]
            change NormalSubInvOut f ℓ M_amb gGens uGens pts (Prog.run O (if 2 ≤ os.length then _ else _))
            have h2f : ¬ (2 ≤ os.length) := hos2
            simp only [h2f, ↓reduceIte]; rw [Prog.run_bind, hmb]
            dsimp only; rw [hB_unfold]; dsimp only
            rw [Prog.run_bind, hbG'eq]; simp only [↓reduceIte]
            rw [Prog.run_bind]; exact hout
          · rw [haux_cost]; congr 1; dsimp only [progBody]
            simp only [hpts1, ↓reduceIte]; rw [Prog.cost_bind, huEq]
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.cost_bind]
            dsimp only [gOnPts, os]
            change _ + (_ + Prog.cost O (if 2 ≤ os.length then _ else _)) = _
            simp only [hos2, ↓reduceIte]; rw [Prog.cost_bind, hmb]
            dsimp only; rw [hB_unfold]; dsimp only
            rw [Prog.cost_bind, hbG'eq]; simp only [↓reduceIte]
            dsimp only [subProg, stU]; rw [Prog.cost_bind]
          · calc _ = ((isSubgroupGenP n gReds uReds).cost O +
                    ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
                      ((isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O +
                        (actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length).cost O))) +
                    2 * Kr * X₀ ^ (4 * Kr)) + subProg.cost O := by ring
              _ ≤ _ := hmul8
        | false =>
          have hmb_call := rec_branch_mb_some_false hO hA hPS hKprim hKhom hKsub hKst hKsq hKcomb h4bSpec
            hg hn (normalSubgroupInvAuxP f a M_amb fuel) pts b0 rest gReds uReds
            (by omega : 1 ≤ E) hInR hglen hulen hIs h2B hb0'_len hB'_mul hBall hPrimB hbG'eq hrec'
          set subFalseProg : GProg (SLP n) := do
            let zTop ← primInvOnPtsP f a M_amb (b0 :: rest) gReds gBGens uBGens
            let prG' ← homPreimageP n (b0 :: rest).length gReds (blockPermOf (b0 :: rest)) uBGens M_amb
            let g'Reds := prG'.1
            let bG'U ← isSubgroupGenP n g'Reds uReds
            if bG'U then pure zTop
            else do
              let stU ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) uReds idx0 (b0 :: rest).length
              let z'_U ←
                if !(stU.2.length == (b0 :: rest).length) then
                  normalSubgroupInvAuxP f a M_amb fuel g'Reds uReds pts
                else do
                  let stG' ← actionStabP (fun g i => blockPermOf (b0 :: rest) g i) g'Reds idx0 (b0 :: rest).length
                  let b4a ← isSubgroupGenP b0.length (stG'.1.map (restrictPerm b0)) (stU.1.map (restrictPerm b0))
                      if b4a then
                        solvableQuotInvP f a M_amb g'Reds uReds pts
                      else
                        subcase4bInvP f a M_amb (normalSubgroupInvAuxP f a M_amb fuel) pts b0 rest
                          g'Reds uReds stG'.1 stU.1 stU.2
              combineTopInvP f a M_amb gReds uReds zTop z'_U
          have hout := normalSubInvOut_congr hgReds.1 huReds.1 hmb_call.1
          let C_loc_m := (Kprim + Khom + Ksub + Kst + Kcomb) + (Kst + Ksub + Ksq + C_4b)
          let E_loc_m := max Kprim (max Ksq (max E_4b (4 * Kcomb)))
          let F_loc_m := max (4 * Kprim) (max (5 * Khom) (max (4 * Ksub)
            (max (4 * Kst) (max (4 * Ksq) (max F_4b (18 * Kcomb))))))
          have hE_m : E_loc_m ≤ E := max_le hE_prim (max_le hE_sq (max_le hE_4b hE_comb))
          have hF_m : F_loc_m ≤ F :=
            max_le hF_prim (max_le hF_hom (max_le hF_sub (max_le hF_st (max_le hF_sq (max_le hF_4b hF_comb)))))
          have hc_pre_m : (isSubgroupGenP n gReds uReds).cost O +
              ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
                (isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O)) +
              2 * Kr * X₀ ^ (4 * Kr) ≤
              (Ksub + Ko + Kmb + 2 * Kr + C_loc_m) * 2 ^ (E * r) * X₀ ^ F := by
            -- Wait: `isSubgroupGenP (b0 :: rest).length` IS already counted in `hb_sub`? No, count `Ksub`!
            have hB_n : (b0 :: rest).length ≤ n := by
              have hlen : (b0 :: rest).length < r := hB_unfold ▸ h_lift.2.2.1
              exact (hlen.le).trans hr_n
            have hb_sub : (isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O ≤
                Ksub * 2 ^ (E * r) * X₀ ^ F := by
              have harg : (b0 :: rest).length + gBGens.length + uBGens.length + 2 ≤ X₀ ^ 4 := by
                simp only [gBGens, uBGens, List.length_map]
                calc (b0 :: rest).length + gReds.length + uReds.length + 2
                    = ((b0 :: rest).length + 2) + (gReds.length + uReds.length) := by omega
                  _ ≤ X₀ ^ 2 + (X₀ ^ 2 + X₀ ^ 2) :=
                      Nat.add_le_add ((Nat.add_le_add_right hB_n 2).trans hn2X |>.trans hXsq)
                        (Nat.add_le_add (hglen.trans hnsq) (hulen.trans hnsq))
                  _ ≤ 4 * X₀ ^ 2 := by omega
                  _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
                  _ = X₀ ^ 4 := by ring
              have hc0 := (hKsub (b0 :: rest).length gBGens uBGens).trans
                ((Nat.mul_le_mul_left Ksub (Nat.pow_le_pow_left harg Ksub)).trans_eq (by rw [← pow_mul]))
              calc _ ≤ Ksub * 1 * X₀ ^ (4 * Ksub) := by simpa using hc0
                _ ≤ Ksub * 2 ^ (E * r) * X₀ ^ F := by gcongr
            calc _ = ((isSubgroupGenP n gReds uReds).cost O +
                      ((computeOrbitsP r gOnPts).cost O + (findMaximalBlocksP r gOnPts).cost O) +
                      2 * Kr * X₀ ^ (4 * Kr)) +
                    (isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O := by ring
              _ ≤ (Ksub + Ko + Kmb + 2 * Kr) * 2 ^ (E * r) * X₀ ^ F +
                    Ksub * 2 ^ (E * r) * X₀ ^ F := Nat.add_le_add hpre_cost hb_sub
              _ = (Ksub + Ko + Kmb + 2 * Kr + Ksub) * 2 ^ (E * r) * X₀ ^ F := by ring
              _ ≤ (Ksub + Ko + Kmb + 2 * Kr + C_loc_m) * 2 ^ (E * r) * X₀ ^ F := by
                  gcongr; dsimp [C_loc_m]; omega
          have hbody_m : 16 * subFalseProg.cost O ≤
              16 * ((Ksub + Ko + Kmb + 2 * Kr + C_loc_m) * 2 ^ (E * r) * X₀ ^ F) +
              8 * (C_rec * (genGroup uGens).relIndex (genGroup gGens) * 2 ^ (E * r) * X₀ ^ F) := by
            have h1 : C_loc_m * 2 ^ (E_loc_m * r) * X₀ ^ F_loc_m ≤
                (Ksub + Ko + Kmb + 2 * Kr + C_loc_m) * 2 ^ (E * r) * X₀ ^ F := by
              have hcl : C_loc_m ≤ Ksub + Ko + Kmb + 2 * Kr + C_loc_m := by omega
              have h2p : 2 ^ (E_loc_m * r) ≤ 2 ^ (E * r) :=
                Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right r hE_m)
              have hXp : X₀ ^ F_loc_m ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 hF_m
              exact Nat.mul_le_mul (Nat.mul_le_mul hcl h2p) hXp
            have hstep_m := hmb_call.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 16 h1) _)
            dsimp only [r, X₀]; rw [← hrel_eq]; exact hstep_m
          have hCm : 8 * (Ksub + Ko + Kmb + 2 * Kr + C_loc_m) ≤ C_rec := by
            dsimp [C_rec, C_loc_m]; omega
          have hc_pre_m' : _ ≤ (Ksub + Ko + Kmb + 2 * Kr + C_loc_m) * (2 ^ (E * r) * X₀ ^ F) :=
            hc_pre_m.trans_eq (mul_assoc _ _ _)
          have hbody_m' : 16 * subFalseProg.cost O ≤
              16 * ((Ksub + Ko + Kmb + 2 * Kr + C_loc_m) * (2 ^ (E * r) * X₀ ^ F)) +
              8 * (C_rec * (genGroup uGens).relIndex (genGroup gGens) * (2 ^ (E * r) * X₀ ^ F)) := by
            rw [← mul_assoc _ (2 ^ (E * r)) (X₀ ^ F), ← mul_assoc (C_rec * _) (2 ^ (E * r)) (X₀ ^ F)]
            exact hbody_m
          have hmul16 := (rec_mul16_absorb hq1 (Nat.mul_pos h2r (Nat.pow_pos (by omega : 0 < X₀)))
            hc_pre_m' hbody_m' hCm).trans_eq (mul_assoc _ _ _).symm
          refine ⟨?_, (isSubgroupGenP n gReds uReds).cost O +
              ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
                ((isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O +
                  subFalseProg.cost O))), ?_, ?_⟩
          · rw [haux_run]; dsimp only [progBody]
            simp only [hpts1, ↓reduceIte]; rw [Prog.run_bind, huEq]
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.run_bind]
            change NormalSubInvOut f ℓ M_amb gGens uGens pts (Prog.run O (if 2 ≤ os.length then _ else _))
            have h2f : ¬ (2 ≤ os.length) := hos2
            simp only [h2f, ↓reduceIte]; rw [Prog.run_bind, hmb]
            dsimp only; rw [hB_unfold]; dsimp only
            rw [Prog.run_bind, hbG'eq]; simp only [Bool.false_eq_true, ↓reduceIte]
            exact hout
          · rw [haux_cost]; congr 1; dsimp only [progBody]
            simp only [hpts1, ↓reduceIte]; rw [Prog.cost_bind, huEq]
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [Prog.cost_bind]
            dsimp only [gOnPts, os]
            change _ + (_ + Prog.cost O (if 2 ≤ os.length then _ else _)) = _
            simp only [hos2, ↓reduceIte]; rw [Prog.cost_bind, hmb]
            dsimp only; rw [hB_unfold]; dsimp only
            rw [Prog.cost_bind, hbG'eq]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl
          · calc _ = ((isSubgroupGenP n gReds uReds).cost O +
                    ((computeOrbitsP r gOnPts).cost O + ((findMaximalBlocksP r gOnPts).cost O +
                      (isSubgroupGenP (b0 :: rest).length gBGens uBGens).cost O)) +
                    2 * Kr * X₀ ^ (4 * Kr)) + subFalseProg.cost O := by ring
              _ ≤ _ := hmul16

private theorem normalSubgroupInvAuxP_reduced_spec {O : GOracle} (hO : Level0Spec O)
    (hA : AnsSizeBound O) (hPS : PraegerSaxl1980)
    {C_loc E_loc F_loc C_4b E_4b F_4b Kr Ksub Ko Kmb Kprim Kst Ksq Khom Kcomb : ℕ}
    (hKr : ∀ (m : ℕ) (gs : List (Perm (Fin m))), (simsReduceP gs).cost O ≤ Kr * (m + gs.length + 2) ^ Kr)
    (hKsub : ∀ (m : ℕ) (hGens gGens : List (Perm (Fin m))),
      (isSubgroupGenP m hGens gGens).cost O ≤ Ksub * (m + hGens.length + gGens.length + 2) ^ Ksub)
    (hKo : ∀ (d : ℕ) (gens : List (Perm (Fin d))), (computeOrbitsP d gens).cost O ≤ Ko * (d + gens.length + 2) ^ Ko)
    (hFold : ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
      (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
        List (Fin f.natDegree) → GProg (SLP f.natDegree))
      (gReds uReds : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
      (orbs : List (List (Fin pts.length))),
      GoodInput f a ℓ → 0 < f.natDegree → NormalSubInvInput f ℓ M_amb gReds uReds pts →
      gReds.length ≤ f.natDegree * f.natDegree → uReds.length ≤ f.natDegree * f.natDegree →
      2 ≤ orbs.length → (orbs.map List.length).sum = pts.length →
      (∀ o ∈ orbs, o ≠ [] ∧ o.Nodup ∧ (∀ g ∈ genGroup gReds, ∀ i ∈ o, restrictPerm pts g i ∈ o)) →
      (∀ x : Fin pts.length, ∃ o ∈ orbs, x ∈ o) →
      (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        pts'.length < pts.length →
        (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup gReds) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
        (rec g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
            (M_amb + inSize f a + 2) ^ F) →
      ∀ (seen osRest : List (List (Fin pts.length))) (mReds ts_GM : List (Perm (Fin f.natDegree)))
        (zOpt : Option (SLP f.natDegree)),
        seen ++ osRest = orbs → FoldLoopInv f ℓ M_amb gReds uReds pts seen mReds ts_GM zOpt →
        NormalSubInvOut f ℓ M_amb gReds uReds pts
          ((intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).run O) ∧
        (intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).cost O ≤
          C_loc * ((genGroup uReds).relIndex (genGroup mReds) * osRest.length + 1) *
            2 ^ (E_loc * pts.length) * (M_amb + inSize f a + 2) ^ F_loc +
          C_rec * (2 * (genGroup uReds).relIndex (genGroup mReds) - 1) *
            2 ^ (E * (pts.length - 1)) * (M_amb + inSize f a + 2) ^ F)
    (hKmb : ∀ (d : ℕ) (gens : List (Perm (Fin d))),
      (findMaximalBlocksP d gens).cost O ≤ Kmb * (d + gens.length + 2) ^ Kmb)
    (hKprim : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree))) (gBGens uBGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      (primInvOnPtsP f a M B gGens gBGens uBGens).cost O ≤
        Kprim * 2 ^ (Kprim * B.length) *
          (M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2) ^ Kprim)
    (hKst : ∀ (m : ℕ) {α : Type} [DecidableEq α] (act : Perm (Fin m) → α → α)
      (gens : List (Perm (Fin m))) (x₀ : α) (cap : ℕ),
      (actionStabP act gens x₀ cap).cost O ≤ Kst * (cap + m + gens.length + 2) ^ Kst)
    (hKsq : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M : ℕ)
      (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      GoodInput f a ℓ → 0 < f.natDegree → pts ≠ [] → pts.Nodup →
      genGroup gGens ≤ GalLab f ℓ → genGroup uGens ≤ genGroup gGens → genGroup uGens ≠ genGroup gGens →
      ∀ (_hNorm : ((genGroup uGens).subgroupOf (genGroup gGens)).Normal),
      (∃ k : ℕ, Subgroup.derivedSeries (genGroup gGens ⧸ (genGroup uGens).subgroupOf (genGroup gGens)) k = ⊥) →
      (∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts) →
      genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens →
      (genGroup uGens).relIndex (GalLab f ℓ) ≤ M →
      (solvableQuotInvP f a M gGens uGens pts).cost O ≤
        2 ^ (Ksq * pts.length) * (Ksq * (M + gGens.length + uGens.length + inSize f a + 2) ^ Ksq))
    (hKhom : ∀ (m d : ℕ) (A_gens : List (Perm (Fin m))) (φ : Perm (Fin m) → Perm (Fin d))
      (H_gens : List (Perm (Fin d))) (cap : ℕ),
      (homPreimageP m d A_gens φ H_gens cap).cost O ≤
        Khom * (max cap 1) ^ Khom * (m + d + A_gens.length + H_gens.length + 2) ^ Khom)
    (hKcomb : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (gReds uReds : List (Perm (Fin f.natDegree))) (zTop zSub : SLP f.natDegree),
      zTop.WellFormed → zSub.WellFormed → (genGroup uReds).relIndex (genGroup gReds) ≤ M →
      genGroup uReds ≤ genGroup gReds →
      (combineTopInvP f a M gReds uReds zTop zSub).cost O ≤
        Kcomb * (M + gReds.length + uReds.length + zTop.size + zSub.size +
          zTop.deg + zSub.deg + inSize f a + 2) ^ Kcomb)
    (h4bSpec : ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
      (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
        List (Fin f.natDegree) → GProg (SLP f.natDegree))
      (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
      (g'Reds uReds g'B0Gens uB0Gens : List (Perm (Fin f.natDegree)))
      (orbU : List (Fin (b0 :: rest).length × Perm (Fin f.natDegree)))
      (G'_B0 : Subgroup (Perm (Fin f.natDegree))),
      1 ≤ E → GoodInput f a ℓ → 0 < f.natDegree → NormalSubInvInput f ℓ M_amb g'Reds uReds pts →
      g'Reds.length ≤ f.natDegree * f.natDegree → uReds.length ≤ f.natDegree * f.natDegree →
      IsPtsBlockSystem pts (b0 :: rest) (genGroup g'Reds) →
      2 ≤ (b0 :: rest).length → 2 ≤ b0.length → b0.length * (b0 :: rest).length = pts.length →
      (∀ b ∈ (b0 :: rest), b.length ≤ f.natDegree) →
      (∀ g, g ∈ G'_B0 ↔ g ∈ genGroup g'Reds ∧
        blockPermOf (b0 :: rest) g ⟨0, Nat.zero_lt_succ _⟩ = ⟨0, Nat.zero_lt_succ _⟩) →
      genGroup g'B0Gens = G'_B0 → g'B0Gens.length ≤ f.natDegree * f.natDegree →
      genGroup uB0Gens = genGroup uReds ⊓ G'_B0 → uB0Gens.length ≤ f.natDegree * f.natDegree →
      ¬ genGroup (g'B0Gens.map (restrictPerm b0)) ≤ genGroup (uB0Gens.map (restrictPerm b0)) →
      (orbU.map Prod.fst).Nodup →
      (∀ p ∈ orbU, p.2 ∈ genGroup uReds ∧
        blockPermOf (b0 :: rest) p.2 ⟨0, Nat.zero_lt_succ _⟩ = p.1) →
      (∀ i : Fin (b0 :: rest).length, ∃ p ∈ orbU, p.1 = i) →
      IsLeftTransversal (genGroup uReds) (genGroup uReds ⊓ G'_B0) (orbU.map Prod.snd) →
      (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        (pts'.length < pts.length ∧
          (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) ∨
          (pts'.length = pts.length ∧
            2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup g'Reds)) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
        (rec g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
            (M_amb + inSize f a + 2) ^ F) →
      NormalSubInvOut f ℓ M_amb g'Reds uReds pts
        ((subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).run O) ∧
      8 * (subcase4bInvP f a M_amb rec pts b0 rest g'Reds uReds g'B0Gens uB0Gens orbU).cost O ≤
        8 * (C_4b * 2 ^ (E_4b * pts.length) * (M_amb + inSize f a + 2) ^ F_4b) +
        5 * (C_rec * (genGroup uReds).relIndex (genGroup g'Reds) *
          2 ^ (E * pts.length) * (M_amb + inSize f a + 2) ^ F))
    (fuel : ℕ) :
    ∀ {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M_amb : ℕ}
      {gGens uGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)},
      GoodInput f a ℓ → 0 < f.natDegree →
      NormalSubInvInput f ℓ M_amb gGens uGens pts →
      gGens.length ≤ f.natDegree * f.natDegree →
      uGens.length ≤ f.natDegree * f.natDegree →
      pts.length + Nat.size ((genGroup uGens).relIndex (genGroup gGens)) ≤ fuel →
      let C_rec := 8 * (2 * Kr + 3 * Ksub + Ko + 2 * C_loc + Kmb + Kprim + Khom + 2 * Kst + Ksq + C_4b + Kcomb + 10)
      let E := max E_loc (max Kprim (max Ksq (max E_4b (max (4 * Kcomb) 2))))
      let F := max (F_loc + 1) (max F_4b (max (4 * Kr) (max (4 * Ksub) (max (4 * Ko)
        (max (4 * Kmb) (max (4 * Kprim) (max (4 * Kst) (max (4 * Ksq) (max (5 * Khom) (18 * Kcomb))))))))))
      NormalSubInvOut f ℓ M_amb gGens uGens pts
        ((normalSubgroupInvAuxP f a M_amb fuel gGens uGens pts).run O) ∧
      (normalSubgroupInvAuxP f a M_amb fuel gGens uGens pts).cost O ≤
        C_rec * (genGroup uGens).relIndex (genGroup gGens) * 2 ^ (E * pts.length) *
          (M_amb + inSize f a + 2) ^ F := by
  induction fuel with
  | zero =>
    intro f a ℓ M_amb gGens uGens pts _ _ hIn _ _ hfuel
    exfalso
    have hp : 1 ≤ pts.length := List.length_pos_iff.2 hIn.1
    omega
  | succ k ih =>
    intro f a ℓ M_amb gGens uGens pts hg hn hIn hglen hulen hfuel
    let C_rec := 8 * (2 * Kr + 3 * Ksub + Ko + 2 * C_loc + Kmb + Kprim + Khom + 2 * Kst + Ksq + C_4b + Kcomb + 10)
    let E := max E_loc (max Kprim (max Ksq (max E_4b (max (4 * Kcomb) 2))))
    let F := max (F_loc + 1) (max F_4b (max (4 * Kr) (max (4 * Ksub) (max (4 * Ko)
      (max (4 * Kmb) (max (4 * Kprim) (max (4 * Kst) (max (4 * Ksq) (max (5 * Khom) (18 * Kcomb))))))))))
    let n := f.natDegree
    let X₀ := M_amb + inSize f a + 2
    have hX1 : 1 ≤ X₀ := by omega
    have hX2 : 2 ≤ X₀ := by omega
    have hn_X : n ≤ X₀ := (natDegree_le_inSize f a).trans (by omega)
    have hn2X : n + 2 ≤ X₀ := by dsimp [X₀]; have := natDegree_le_inSize f a; omega
    have hnsq : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
    have hXsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
    have h4X : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
    have hrec_ih : ∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
        (pts'.length < pts.length ∧
          (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) ∨
          (pts'.length = pts.length ∧
            2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) →
        NormalSubInvInput f ℓ M_amb g' u' pts' →
        g'.length ≤ n * n → u'.length ≤ n * n →
        NormalSubInvOut f ℓ M_amb g' u' pts' ((normalSubgroupInvAuxP f a M_amb k g' u' pts').run O) ∧
        (normalSubgroupInvAuxP f a M_amb k g' u' pts').cost O ≤
          C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) * X₀ ^ F := by
      intro g' u' pts' hdec hIn' hg' hu'
      have hfk : pts'.length + Nat.size ((genGroup u').relIndex (genGroup g')) ≤ k := by
        rcases hdec with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hs := Nat.size_le_size h2
          omega
        · have hs := nat_size_lt_of_two_mul_le (relIndex_pos' (genGroup u') (genGroup g')) h2
          omega
      exact ih hg hn hIn' hg' hu' hfk
    have hstep := normalSubgroupInvAuxP_step hO hA hPS hKr hKsub hKo hFold hKmb hKprim hKst hKsq hKhom
      hKcomb h4bSpec hg hn hIn hrec_ih
    refine ⟨hstep.1, ?_⟩
    obtain ⟨c_tail, hcost_eq, htail_le⟩ := hstep.2
    have hred_le : List.length gGens ≤ n * n → (simsReduceP gGens).cost O ≤ Kr * X₀ ^ (4 * Kr) := fun hl => by
      have harg : n + gGens.length + 2 ≤ X₀ ^ 4 := by
        calc n + gGens.length + 2 = (n + 2) + gGens.length := by omega
          _ ≤ X₀ ^ 2 + X₀ ^ 2 := Nat.add_le_add (hn2X.trans hXsq) (hl.trans hnsq)
          _ ≤ 4 * X₀ ^ 2 := by omega
          _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
          _ = X₀ ^ 4 := by ring
      exact (hKr n gGens).trans ((Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left harg Kr)).trans_eq (by rw [← pow_mul]))
    have hru_le : List.length uGens ≤ n * n → (simsReduceP uGens).cost O ≤ Kr * X₀ ^ (4 * Kr) := fun hl => by
      have harg : n + uGens.length + 2 ≤ X₀ ^ 4 := by
        calc n + uGens.length + 2 = (n + 2) + uGens.length := by omega
          _ ≤ X₀ ^ 2 + X₀ ^ 2 := Nat.add_le_add (hn2X.trans hXsq) (hl.trans hnsq)
          _ ≤ 4 * X₀ ^ 2 := by omega
          _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4X
          _ = X₀ ^ 4 := by ring
      exact (hKr n uGens).trans ((Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left harg Kr)).trans_eq (by rw [← pow_mul]))
    calc (normalSubgroupInvAuxP f a M_amb (k + 1) gGens uGens pts).cost O
        = (simsReduceP gGens).cost O + (simsReduceP uGens).cost O + c_tail := hcost_eq
      _ ≤ Kr * X₀ ^ (4 * Kr) + Kr * X₀ ^ (4 * Kr) + c_tail :=
          Nat.add_le_add (Nat.add_le_add (hred_le hglen) (hru_le hulen)) le_rfl
      _ = c_tail + 2 * Kr * X₀ ^ (4 * Kr) := by ring
      _ ≤ _ := htail_le

theorem normalSubgroupInvSLPP_spec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : ℕ}
    {gGens uGens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (hg : GoodInput f a ℓ) (hn : 0 < f.natDegree) (hpts_ne : pts ≠ []) (hpts_nd : pts.Nodup)
    (hG : genGroup gGens ≤ GalLab f ℓ) (hUG : genGroup uGens ≤ genGroup gGens)
    (hU_gal : (genGroup uGens).relIndex (GalLab f ℓ) ≤ M)
    (hNorm : ∀ g ∈ genGroup gGens, ∀ u ∈ genGroup uGens, g * u * g⁻¹ ∈ genGroup uGens)
    (hGpts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    (hKer : genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens) :
    NormalSubInvOut f ℓ (pts.length * M) gGens uGens pts
      ((normalSubgroupInvSLPP f a M gGens uGens pts).run O) := by
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨Ko, hKo⟩ := cost_computeOrbitsP hO
  obtain ⟨C_loc, E_loc, F_loc, hFold⟩ := intransFoldAuxP_spec_and_cost hO hA hPS
  obtain ⟨Kmb, hKmb⟩ := cost_findMaximalBlocksP hO
  obtain ⟨Kprim, hKprim⟩ := cost_primInvOnPtsP hO hA
  obtain ⟨Kst, hKst⟩ := cost_actionStabP hO
  obtain ⟨Ksq, hKsq⟩ := cost_solvableQuotInvP hO hA hPS
  obtain ⟨Khom, hKhom⟩ := cost_homPreimageP hO
  obtain ⟨Kcomb, hKcomb⟩ := cost_combineTopInvP_le hO hA
  obtain ⟨C_4b, E_4b, F_4b, h4bSpec⟩ := subcase4bInvP_spec_and_cost hO hA
  let M_amb := pts.length * M
  have hIn : NormalSubInvInput f ℓ M_amb gGens uGens pts :=
    ⟨hpts_ne, hpts_nd, hG, hUG, (Nat.mul_le_mul_right pts.length hU_gal).trans_eq (Nat.mul_comm M pts.length),
      hNorm, hGpts, hKer⟩
  have hq_M : (genGroup uGens).relIndex (genGroup gGens) ≤ M_amb := normalSubInvInput_u_relIndex_g hIn
  have hrec_k : ∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
      (pts'.length < pts.length ∧
        (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) ∨
        (pts'.length = pts.length ∧
          2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) →
      NormalSubInvInput f ℓ M_amb g' u' pts' →
      g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
      let C_rec := 8 * (2 * Kr + 3 * Ksub + Ko + 2 * C_loc + Kmb + Kprim + Khom + 2 * Kst + Ksq + C_4b + Kcomb + 10)
      let E := max E_loc (max Kprim (max Ksq (max E_4b (max (4 * Kcomb) 2))))
      let F := max (F_loc + 1) (max F_4b (max (4 * Kr) (max (4 * Ksub) (max (4 * Ko)
        (max (4 * Kmb) (max (4 * Kprim) (max (4 * Kst) (max (4 * Ksq) (max (5 * Khom) (18 * Kcomb))))))))))
      NormalSubInvOut f ℓ M_amb g' u' pts'
        ((normalSubgroupInvAuxP f a M_amb (pts.length + Nat.size M_amb + 1) g' u' pts').run O) ∧
      (normalSubgroupInvAuxP f a M_amb (pts.length + Nat.size M_amb + 1) g' u' pts').cost O ≤
        C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
          (M_amb + inSize f a + 2) ^ F := by
    intro g' u' pts' hdec hIn' hg' hu'
    have hfk : pts'.length + Nat.size ((genGroup u').relIndex (genGroup g')) ≤
        pts.length + Nat.size M_amb + 1 := by
      have hqm : Nat.size ((genGroup uGens).relIndex (genGroup gGens)) ≤ Nat.size M_amb :=
        Nat.size_le_size hq_M
      rcases hdec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs := Nat.size_le_size h2; omega
      · have hs := nat_size_lt_of_two_mul_le (relIndex_pos' (genGroup u') (genGroup g')) h2; omega
    exact normalSubgroupInvAuxP_reduced_spec hO hA hPS hKr hKsub hKo hFold hKmb hKprim hKst hKsq
      hKhom hKcomb h4bSpec (pts.length + Nat.size M_amb + 1) hg hn hIn' hg' hu' hfk
  exact (normalSubgroupInvAuxP_step hO hA hPS hKr hKsub hKo hFold hKmb hKprim hKst hKsq hKhom
    hKcomb h4bSpec hg hn hIn hrec_k).1

theorem cost_normalSubgroupInvSLPP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M : ℕ)
      (gGens uGens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)),
      GoodInput f a ℓ → 0 < f.natDegree → pts ≠ [] → pts.Nodup →
      genGroup gGens ≤ GalLab f ℓ → genGroup uGens ≤ genGroup gGens →
      (genGroup uGens).relIndex (GalLab f ℓ) ≤ M →
      (∀ g ∈ genGroup gGens, ∀ u ∈ genGroup uGens, g * u * g⁻¹ ∈ genGroup uGens) →
      (∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts) →
      genGroup gGens ⊓ fixKer (.star pts) ≤ genGroup uGens →
      (normalSubgroupInvSLPP f a M gGens uGens pts).cost O ≤
        2 ^ (K * pts.length) *
          (K * (M + gGens.length + uGens.length + inSize f a + 2) ^ K) := by
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨Ko, hKo⟩ := cost_computeOrbitsP hO
  obtain ⟨C_loc, E_loc, F_loc, hFold⟩ := intransFoldAuxP_spec_and_cost hO hA hPS
  obtain ⟨Kmb, hKmb⟩ := cost_findMaximalBlocksP hO
  obtain ⟨Kprim, hKprim⟩ := cost_primInvOnPtsP hO hA
  obtain ⟨Kst, hKst⟩ := cost_actionStabP hO
  obtain ⟨Ksq, hKsq⟩ := cost_solvableQuotInvP hO hA hPS
  obtain ⟨Khom, hKhom⟩ := cost_homPreimageP hO
  obtain ⟨Kcomb, hKcomb⟩ := cost_combineTopInvP_le hO hA
  obtain ⟨C_4b, E_4b, F_4b, h4bSpec⟩ := subcase4bInvP_spec_and_cost hO hA
  let C_rec := 8 * (2 * Kr + 3 * Ksub + Ko + 2 * C_loc + Kmb + Kprim + Khom + 2 * Kst + Ksq + C_4b + Kcomb + 10)
  let E := max E_loc (max Kprim (max Ksq (max E_4b (max (4 * Kcomb) 2))))
  let F := max (F_loc + 1) (max F_4b (max (4 * Kr) (max (4 * Ksub) (max (4 * Ko)
    (max (4 * Kmb) (max (4 * Kprim) (max (4 * Kst) (max (4 * Ksq) (max (5 * Khom) (18 * Kcomb))))))))))
  let K := max E (max (2 * Kr + C_rec) (max (3 * F + 1) (Kr + 1)))
  refine ⟨K, fun f a ℓ M gGens uGens pts hg hn hpts_ne hpts_nd hG hUG hU_gal hNorm hGpts hKer => ?_⟩
  let M_amb := pts.length * M
  have hIn : NormalSubInvInput f ℓ M_amb gGens uGens pts :=
    ⟨hpts_ne, hpts_nd, hG, hUG, (Nat.mul_le_mul_right pts.length hU_gal).trans_eq (Nat.mul_comm M pts.length),
      hNorm, hGpts, hKer⟩
  have hq_M : (genGroup uGens).relIndex (genGroup gGens) ≤ M_amb := normalSubInvInput_u_relIndex_g hIn
  have hq_small : (genGroup uGens).relIndex (genGroup gGens) ≤ M := by
    have hmul := Subgroup.relIndex_mul_relIndex (genGroup uGens) (genGroup gGens) (GalLab f ℓ) hUG hG
    have h1 : (genGroup uGens).relIndex (genGroup gGens) ≤ (genGroup uGens).relIndex (GalLab f ℓ) := by
      rw [← hmul]; exact Nat.le_mul_of_pos_right _ (relIndex_pos' (genGroup gGens) (GalLab f ℓ))
    exact h1.trans hU_gal
  have hrec_k : ∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
      (pts'.length < pts.length ∧
        (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) ∨
        (pts'.length = pts.length ∧
          2 * (genGroup u').relIndex (genGroup g') ≤ (genGroup uGens).relIndex (genGroup gGens)) →
      NormalSubInvInput f ℓ M_amb g' u' pts' →
      g'.length ≤ f.natDegree * f.natDegree → u'.length ≤ f.natDegree * f.natDegree →
      let C_rec := 8 * (2 * Kr + 3 * Ksub + Ko + 2 * C_loc + Kmb + Kprim + Khom + 2 * Kst + Ksq + C_4b + Kcomb + 10)
      let E := max E_loc (max Kprim (max Ksq (max E_4b (max (4 * Kcomb) 2))))
      let F := max (F_loc + 1) (max F_4b (max (4 * Kr) (max (4 * Ksub) (max (4 * Ko)
        (max (4 * Kmb) (max (4 * Kprim) (max (4 * Kst) (max (4 * Ksq) (max (5 * Khom) (18 * Kcomb))))))))))
      NormalSubInvOut f ℓ M_amb g' u' pts'
        ((normalSubgroupInvAuxP f a M_amb (pts.length + Nat.size M_amb + 1) g' u' pts').run O) ∧
      (normalSubgroupInvAuxP f a M_amb (pts.length + Nat.size M_amb + 1) g' u' pts').cost O ≤
        C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
          (M_amb + inSize f a + 2) ^ F := by
    intro g' u' pts' hdec hIn' hg' hu'
    have hfk : pts'.length + Nat.size ((genGroup u').relIndex (genGroup g')) ≤
        pts.length + Nat.size M_amb + 1 := by
      have hqm : Nat.size ((genGroup uGens).relIndex (genGroup gGens)) ≤ Nat.size M_amb :=
        Nat.size_le_size hq_M
      rcases hdec with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs := Nat.size_le_size h2; omega
      · have hs := nat_size_lt_of_two_mul_le (relIndex_pos' (genGroup u') (genGroup g')) h2; omega
    exact normalSubgroupInvAuxP_reduced_spec hO hA hPS hKr hKsub hKo hFold hKmb hKprim hKst hKsq
      hKhom hKcomb h4bSpec (pts.length + Nat.size M_amb + 1) hg hn hIn' hg' hu' hfk
  have hstep := normalSubgroupInvAuxP_step hO hA hPS hKr hKsub hKo hFold hKmb hKprim hKst hKsq hKhom
    hKcomb h4bSpec hg hn hIn hrec_k
  obtain ⟨c_tail, hcost_eq, htail_le⟩ := hstep.2
  set X := M + gGens.length + uGens.length + inSize f a + 2
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hn_X : f.natDegree ≤ inSize f a := natDegree_le_inSize f a
  have hpts_X : pts.length ≤ X := by
    have hp : pts.length ≤ f.natDegree := by simpa [Fintype.card_fin] using hpts_nd.length_le_card
    exact hp.trans (hn_X.trans (by omega))
  have hX0_X : M_amb + inSize f a + 2 ≤ X ^ 3 := by
    have hm : M_amb ≤ X * X := Nat.mul_le_mul hpts_X (by omega)
    have hsq : X ≤ X ^ 2 := le_self_pow₀ hX1 (by decide)
    calc M_amb + inSize f a + 2 = M_amb + (inSize f a + 2) := add_assoc _ _ _
      _ ≤ X ^ 2 + X := by rw [sq X]; exact Nat.add_le_add hm (by omega)
      _ ≤ X ^ 2 + X ^ 2 := Nat.add_le_add_left hsq _
      _ = 2 * X ^ 2 := by ring
      _ ≤ X * X ^ 2 := Nat.mul_le_mul_right _ hX2
      _ = X ^ 3 := by ring
  have hc_g : (simsReduceP gGens).cost O ≤ Kr * X ^ K := by
    have ha : f.natDegree + gGens.length + 2 ≤ X := by omega
    have hKrK : Kr ≤ K :=
      (Nat.le_succ Kr).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc (simsReduceP gGens).cost O ≤ Kr * (f.natDegree + gGens.length + 2) ^ Kr := hKr f.natDegree gGens
      _ ≤ Kr * X ^ K := Nat.mul_le_mul_left Kr ((Nat.pow_le_pow_left ha Kr).trans (Nat.pow_le_pow_right hX1 hKrK))
  have hc_u : (simsReduceP uGens).cost O ≤ Kr * X ^ K := by
    have ha : f.natDegree + uGens.length + 2 ≤ X := by omega
    have hKrK : Kr ≤ K :=
      (Nat.le_succ Kr).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
    calc (simsReduceP uGens).cost O ≤ Kr * (f.natDegree + uGens.length + 2) ^ Kr := hKr f.natDegree uGens
      _ ≤ Kr * X ^ K := Nat.mul_le_mul_left Kr ((Nat.pow_le_pow_left ha Kr).trans (Nat.pow_le_pow_right hX1 hKrK))
  have hc_tail : c_tail ≤ C_rec * 2 ^ (E * pts.length) * X ^ (3 * F + 1) := by
    have hle := (Nat.le_add_right c_tail (2 * Kr * (M_amb + inSize f a + 2) ^ (4 * Kr))).trans htail_le
    have hpowF : (M_amb + inSize f a + 2) ^ F ≤ X ^ (3 * F) :=
      (Nat.pow_le_pow_left hX0_X F).trans_eq (by rw [← pow_mul, mul_comm 3 F])
    have hqX : (genGroup uGens).relIndex (genGroup gGens) ≤ X := hq_small.trans (by omega)
    calc c_tail ≤ C_rec * (genGroup uGens).relIndex (genGroup gGens) * 2 ^ (E * pts.length) *
            (M_amb + inSize f a + 2) ^ F := hle
      _ ≤ C_rec * X * 2 ^ (E * pts.length) * X ^ (3 * F) := by gcongr
      _ = C_rec * 2 ^ (E * pts.length) * X ^ (3 * F + 1) := by ring
  have h1_pow : 1 ≤ 2 ^ (K * pts.length) := Nat.one_le_pow _ 2 (by decide)
  have hEK : E ≤ K := le_max_left _ _
  have h3F1K : 3 * F + 1 ≤ K :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h2KrK : 2 * Kr + C_rec ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  calc (normalSubgroupInvSLPP f a M gGens uGens pts).cost O
      = (simsReduceP gGens).cost O + (simsReduceP uGens).cost O + c_tail := hcost_eq
    _ ≤ Kr * X ^ K + Kr * X ^ K + C_rec * 2 ^ (E * pts.length) * X ^ (3 * F + 1) :=
        Nat.add_le_add (Nat.add_le_add hc_g hc_u) hc_tail
    _ ≤ Kr * 2 ^ (K * pts.length) * X ^ K + Kr * 2 ^ (K * pts.length) * X ^ K +
          C_rec * 2 ^ (K * pts.length) * X ^ K := by
        have h1 : Kr * X ^ K ≤ Kr * 2 ^ (K * pts.length) * X ^ K := by
          calc Kr * X ^ K = Kr * 1 * X ^ K := by ring
            _ ≤ Kr * 2 ^ (K * pts.length) * X ^ K := by gcongr
        have h2 : C_rec * 2 ^ (E * pts.length) * X ^ (3 * F + 1) ≤ C_rec * 2 ^ (K * pts.length) * X ^ K := by
          gcongr
        exact Nat.add_le_add (Nat.add_le_add h1 h1) h2
    _ = 2 ^ (K * pts.length) * ((2 * Kr + C_rec) * X ^ K) := by ring
    _ ≤ 2 ^ (K * pts.length) * (K * X ^ K) := by gcongr

end MainSpecAndCost

end GaloisGroups.E2E.Primitive

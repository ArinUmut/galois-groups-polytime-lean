import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPBase
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvLeaf

/-!
# Primitive Leaf Builders for `ConstructInv` (`SubgroupInvSLPLeaf`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators SimpleQuotients Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.OuterShared
open scoped commutatorElement

section LeafBuilders

private lemma four_pow_le_six_pow (r : ℕ) : 4 ^ r ≤ 6 ^ r :=
  Nat.pow_le_pow_left (by omega) r

private lemma six_pow_mul_six_pow (a b : ℕ) : 6 ^ a * 6 ^ b = 6 ^ (a + b) :=
  (pow_add 6 a b).symm

/-- Non-giant / `m = 6, PSL_2(5)` leaf builder (`cap = 4 ^ d`, no normality required). -/
def constructInvNonGiantLeafP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : List (List (Fin f.natDegree)))
    (gGens : List (Perm (Fin f.natDegree)))
    (gBGens uBGens : List (Perm (Fin B.length))) (c₀ : ℤ) : GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let d := B.length
  let ys := B.map (blockProdAtSLP n c₀)
  let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  let cap := 4 ^ d
  let orbRaw ← actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens
    (1 : Perm (Fin d)) cap
  let orb := orbRaw.take cap
  let uEltsRaw ← allGroupEltsP d uBGens cap
  let uElts := uEltsRaw.take cap
  let tsGBRaw ← cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap
  let tsGB := tsGBRaw.2.take cap
  let ts_UK := uElts.map (liftLookup n d orb)
  let ts_GU := tsGB.map (liftLookup n d orb)
  let gNonId := (orb.filter fun p => p.1 != 1).map (fun p => fstPerm n d p.2)
  let c₁ ← findSepIntP 0 (d * gNonId.length) fun c =>
    sepFromOneP f a (cap * M + 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
  let z₀ := composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)
  symmetrizeSLPP f a M z₀ ts_UK ts_GU

#assert_computable GaloisGroups.E2E.Primitive.constructInvNonGiantLeafP

/-- Primitive leaf builder for `ConstructInv`: if giant `A_d` with `uBGens` fixing some `x₀`,
returns `blockProdAtSLP n c₀ B[x₀]` (single block product); otherwise runs `constructInvNonGiantLeafP`
(`|G_B| ≤ 4 ^ d`, valid for both Praeger–Saxl non-giants and `d = 6, PSL_2(5)`). -/
def constructInvPrimLeafP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
    (B : List (List (Fin f.natDegree)))
    (gGens : List (Perm (Fin f.natDegree)))
    (gBGens uBGens : List (Perm (Fin B.length))) : GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let d := B.length
  let c₀ ← sepBlockProdsP f a (d * d * M + d) B
  let ys := B.map (blockProdAtSLP n c₀)
  let ord ← groupOrderP d gBGens
  if _hgiant : 5 ≤ d ∧ d.factorial ≤ 2 * ord then
    match (List.finRange d).find? fun x => uBGens.all fun u => u x == x with
    | some x₀ => pure (ys[x₀.1]'(by simp [ys]))
    | none => constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀
  else
    constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀

#assert_computable GaloisGroups.E2E.Primitive.constructInvPrimLeafP

private lemma leaf_sym_arith {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    2 + p * (8 * q + 2) ≤ 40 * p * q ∧ 1 + p * (8 * q + 1) ≤ 40 * p * q := by
  have hpq : 2 ≤ p * q := by nlinarith only [hp, hq]
  exact ⟨by nlinarith only [hp, hq, hpq], by nlinarith only [hp, hq, hpq]⟩

private lemma pairStable_liftGens' {n : ℕ} (gGens : List (Perm (Fin n))) (B : List (List (Fin n))) :
    ∀ p ∈ (gGens.map fun g => pairPerm g (blockPermOf B g)), PairStableElt n B.length p := by
  intro p hp; obtain ⟨g, _, rfl⟩ := List.mem_map.1 hp; exact pairStableElt_pairPerm _ _

private lemma fst_snd_mem_liftGens' {n : ℕ} {pts : List (Fin n)} {B : List (List (Fin n))}
    {gGens : List (Perm (Fin n))} (hB : IsPtsBlockSystem pts B (genGroup gGens))
    (hGpts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    {p : Perm (Fin (n + B.length))}
    (hp : p ∈ genGroup (gGens.map fun g => pairPerm g (blockPermOf B g))) :
    fstPerm n B.length p ∈ genGroup gGens ∧ sndPerm n B.length p = blockPermOf B (fstPerm n B.length p) := by
  let φ := induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts
  unfold genGroup at hp
  induction hp using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    rw [fstPerm_pairPerm, sndPerm_pairPerm]
    exact ⟨mem_genGroup_of_mem hg, rfl⟩
  | one =>
    rw [fstPerm_one, sndPerm_one]
    exact ⟨(genGroup gGens).one_mem, (map_one φ).symm⟩
  | mul x y hx hy ihx ihy =>
    have hsx := pairStableElt_genGroup (pairStable_liftGens' gGens B) x hx
    have hsy := pairStableElt_genGroup (pairStable_liftGens' gGens B) y hy
    rw [fstPerm_mul hsx hsy, sndPerm_mul hsx hsy]
    refine ⟨(genGroup gGens).mul_mem ihx.1 ihy.1, ?_⟩
    set fx := fstPerm n B.length x
    set fy := fstPerm n B.length y
    have hmul : blockPermOf B (fx * fy) = blockPermOf B fx * blockPermOf B fy :=
      φ.map_mul ⟨fx, ihx.1⟩ ⟨fy, ihy.1⟩
    rw [hmul, ihx.2, ihy.2]
  | inv x hx ihx =>
    have hsx := pairStableElt_genGroup (pairStable_liftGens' gGens B) x hx
    rw [fstPerm_inv hsx, sndPerm_inv hsx]
    refine ⟨(genGroup gGens).inv_mem ihx.1, ?_⟩
    set fx := fstPerm n B.length x
    have hinv : blockPermOf B fx⁻¹ = (blockPermOf B fx)⁻¹ := φ.map_inv ⟨fx, ihx.1⟩
    rw [hinv, ihx.2]

private lemma hornerFinRange_eval' {d : ℕ} (c : ℤ) (y : Fin d → ℂ) :
    (hornerPtsSLP d (List.finRange d) c).eval y = ∑ j : Fin d, (c : ℂ) ^ j.1 * y j := by
  rw [(hornerPtsSLP_spec.{0} (List.finRange d) c).2.2.2.2.2.2]
  exact Fintype.sum_equiv (finCongr List.length_finRange) _ _ fun j => by simp

private lemma ys_eval_relabel_eq' {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ : ℤ)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ G) (s : Fin B.length) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    slpVal ℓ ((ys.getD s.1 ⟨[]⟩).relabel g) =
      slpVal ℓ (ys.getD (blockPermOf B g s).1 ⟨[]⟩) := by
  intro ys
  rw [List.getD_eq_getElem _ _ (by simp [ys, s.2]),
    List.getD_eq_getElem _ _ (by simp [ys, (blockPermOf B g s).2]),
    List.getElem_map, List.getElem_map]
  exact slpVal_relabel_blockProdAtSLP_pts ℓ hB hGpts c₀ hg s

private lemma horner_ys_relabel_eval' {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ c : ℤ)
    {g : Perm (Fin f.natDegree)} (hg : g ∈ G) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    let y : Fin B.length → ℂ := fun j => slpVal ℓ (ys.getD j.1 ⟨[]⟩)
    slpVal ℓ ((composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) c)).relabel g) =
      ∑ j : Fin B.length, (c : ℂ) ^ j.1 * y (blockPermOf B g j) := by
  intro ys y
  rw [slpVal_composeSLPs_relabel, hornerFinRange_eval']
  exact Finset.sum_congr rfl fun j _ =>
    congrArg ((c : ℂ) ^ j.1 * ·) (ys_eval_relabel_eq' ℓ hB hGpts c₀ hg j)

private lemma horner_ys_ker_fix' {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ c : ℤ)
    {k : Perm (Fin f.natDegree)} (hk : k ∈ G) (hk_ker : blockPermOf B k = 1) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    let z := composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) c)
    slpVal ℓ (z.relabel k) = slpVal ℓ z := by
  intro ys z
  rw [horner_ys_relabel_eval' ℓ hB hGpts c₀ c hk, hk_ker]
  have h1 := horner_ys_relabel_eval' ℓ hB hGpts c₀ c G.one_mem
  have h1' : blockPermOf B (1 : Perm (Fin f.natDegree)) = 1 :=
    (induceOnPtsBlocksHom pts B G hB hGpts).map_one
  simp only [slp_relabel_one, h1'] at h1
  simpa using h1.symm

private lemma horner_ys_exists_sep' {f : ℤ[X]} (ℓ : Labelling f)
    {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    {G : Subgroup (Perm (Fin f.natDegree))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) (c₀ : ℤ)
    (hinj : Function.Injective fun j : Fin B.length =>
      slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j]))
    (gNonId : List (Perm (Fin f.natDegree)))
    (hgNonId : ∀ g ∈ gNonId, g ∈ G ∧ blockPermOf B g ≠ 1) :
    let ys := B.map (blockProdAtSLP f.natDegree c₀)
    ∃ c : ℕ, c ≤ B.length * gNonId.length ∧
      ∀ g ∈ gNonId,
        slpVal ℓ ((composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) (c : ℤ))).relabel g) ≠
          slpVal ℓ (composeSLPs ys (hornerPtsSLP B.length (List.finRange B.length) (c : ℤ))) := by
  intro ys
  let y : Fin B.length → ℂ := fun j => slpVal ℓ (ys.getD j.1 ⟨[]⟩)
  have hy_inj : Function.Injective y := fun i j hij => hinj (by
    simpa [y, ys, List.getD_eq_getElem, i.2, j.2] using hij)
  let polyOf : Perm (Fin f.natDegree) → ℂ[X] := fun g =>
    ∑ j : Fin B.length, Polynomial.C (y (blockPermOf B g j) - y j) * Polynomial.X ^ j.1
  let ps := gNonId.map polyOf
  have hps_ne : ∀ p ∈ ps, p ≠ 0 := by
    intro p hp
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hp
    have hne1 : blockPermOf B g ≠ 1 := (hgNonId g hg).2
    have hex : ∃ j₀ : Fin B.length, blockPermOf B g j₀ ≠ j₀ := by
      by_contra h; push Not at h; exact hne1 (Equiv.Perm.ext h)
    obtain ⟨j₀, hj₀⟩ := hex
    intro h0
    have hc := congrArg (fun q : ℂ[X] => q.coeff j₀.1) h0
    change (Polynomial.lcoeff ℂ j₀.1) _ = _ at hc
    rw [map_sum] at hc
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hc
    rw [Finset.sum_eq_single j₀] at hc
    · simp only [↓reduceIte, Polynomial.coeff_zero] at hc
      exact hj₀ (hy_inj (sub_eq_zero.1 hc))
    · intro k _ hk; have hne_val : j₀.1 ≠ k.1 := fun h => hk (Fin.ext h.symm); simp [hne_val]
    · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
  have hdeg : ∀ p ∈ ps, p.natDegree ≤ B.length := by
    intro p hp; obtain ⟨g, _, rfl⟩ := List.mem_map.1 hp
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    exact Finset.sup_le fun j _ => (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt j.2)
  have hsum : (ps.map Polynomial.natDegree).sum ≤ B.length * gNonId.length := by
    have h1 := List.sum_le_length_nsmul (ps.map Polynomial.natDegree) B.length fun d hd => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hd; exact hdeg p hp
    simpa [ps, List.length_map, smul_eq_mul, mul_comm] using h1
  obtain ⟨c, hc_le, hc_ne⟩ := exists_nat_eval_ne_zero ps hps_ne
  refine ⟨c, hc_le.trans hsum, fun g hg heq => ?_⟩
  have hne := hc_ne (polyOf g) (List.mem_map.2 ⟨g, hg, rfl⟩)
  have hev : (polyOf g).eval (c : ℂ) = 0 := by
    simp only [polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, sub_mul]
    rw [Finset.sum_sub_distrib]
    have hL := horner_ys_relabel_eval' ℓ hB hGpts c₀ (c : ℤ) (hgNonId g hg).1
    have hR := horner_ys_relabel_eval' ℓ hB hGpts c₀ (c : ℤ) G.one_mem
    have h1' : blockPermOf B (1 : Perm (Fin f.natDegree)) = 1 :=
      (induceOnPtsBlocksHom pts B G hB hGpts).map_one
    simp only [slp_relabel_one, h1', Equiv.Perm.one_apply, Int.cast_natCast] at hR
    simp only [Int.cast_natCast] at hL
    have hLR : ∑ j : Fin B.length, y (blockPermOf B g j) * (c : ℂ) ^ j.1 =
        ∑ j : Fin B.length, y j * (c : ℂ) ^ j.1 := by
      have := hL.symm.trans (heq.trans hR)
      dsimp only [y, ys]; simpa [mul_comm] using this
    exact sub_eq_zero.2 hLR
  exact hne hev

/-- Correctness of `constructInvNonGiantLeafP` under `Nat.card ↥(genGroup gBGens) ≤ 4 ^ B.length`. -/
theorem constructInvNonGiantLeafP_spec {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    (hd : 2 ≤ B.length) {gGens uGens : List (Perm (Fin f.natDegree))}
    (hB : IsPtsBlockSystem pts B (genGroup gGens))
    (hGpts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    (hGG : genGroup gGens ≤ GalLab f ℓ) (hUG : genGroup uGens ≤ genGroup gGens)
    (hUidx : (genGroup uGens).relIndex (GalLab f ℓ) ≤ M)
    (hK_le_U : ∀ g ∈ genGroup gGens, blockPermOf B g = 1 → g ∈ genGroup uGens)
    {gBGens uBGens : List (Perm (Fin B.length))}
    (hBG : genGroup gBGens = (⊤ : Subgroup (genGroup gGens)).map (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts))
    (hBU : genGroup uBGens = ((genGroup uGens).subgroupOf (genGroup gGens)).map (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts))
    (hCard_le : Nat.card ↥(genGroup gBGens) ≤ 4 ^ B.length)
    {c₀ : ℤ} (hc₀_lo : 0 ≤ c₀) (hc₀_hi : c₀ ≤ (f.natDegree ^ 3 : ℤ))
    (hc₀_inj : Function.Injective fun j : Fin B.length => slpVal ℓ (blockProdAtSLP f.natDegree c₀ B[j])) :
    let z := (constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀).run O
    let n := f.natDegree
    let d := B.length
    z.WellFormed ∧
    z.VarsIn pts ∧
    z.ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) ∧
    z.gates.length ≤ 40 * (4 ^ d) * d * (n + 2) ∧
    z.deg ≤ 40 * (4 ^ d) * d * (n + 2) ∧
    (∀ g ∈ genGroup gGens, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ genGroup uGens) := by
  classical
  intro z n d
  set G := genGroup gGens
  set U := genGroup uGens
  set G_B := genGroup gBGens
  set U_B := genGroup uBGens
  let φ := induceOnPtsBlocksHom pts B G hB hGpts
  let cap := 4 ^ d
  have hcap1 : 1 ≤ cap := Nat.one_le_pow d 4 (by omega)
  have hφ_mul : ∀ x ∈ G, ∀ y ∈ G,
      blockPermOf B (x⁻¹ * y) = (blockPermOf B x)⁻¹ * blockPermOf B y := fun x hx y hy => by
    have h1 := φ.map_mul ⟨x⁻¹, G.inv_mem hx⟩ ⟨y, hy⟩
    have h2 := φ.map_inv ⟨x, hx⟩
    exact h1.trans (congrArg (· * blockPermOf B y) h2)
  have hUB_le_GB : U_B ≤ G_B := by
    rw [hBU, hBG]
    exact Subgroup.map_mono le_top
  have hcard_UB_le : Nat.card ↥U_B ≤ cap := (Subgroup.card_le_of_le hUB_le_GB).trans hCard_le
  have hmem_U_iff : ∀ g ∈ G, g ∈ U ↔ blockPermOf B g ∈ U_B := by
    intro g hgG
    constructor
    · intro hu; rw [hBU]; exact ⟨⟨g, hgG⟩, Subgroup.mem_subgroupOf.2 hu, rfl⟩
    · intro hbu; rw [hBU] at hbu
      obtain ⟨⟨u, huG⟩, huU, hueq⟩ := hbu
      have hker : blockPermOf B (u⁻¹ * g) = 1 := by
        have h1 : φ (⟨u, huG⟩⁻¹ * ⟨g, hgG⟩) = (φ ⟨u, huG⟩)⁻¹ * φ ⟨g, hgG⟩ :=
          (map_mul φ _ _).trans (by rw [map_inv])
        change blockPermOf B (u⁻¹ * g) = (blockPermOf B u)⁻¹ * blockPermOf B g at h1
        change blockPermOf B u = blockPermOf B g at hueq
        rw [h1, hueq, inv_mul_cancel]
      have huk := hK_le_U (u⁻¹ * g) (G.mul_mem (G.inv_mem huG) hgG) hker
      have heq : g = u * (u⁻¹ * g) := by group
      rw [heq]; exact U.mul_mem huU huk
  have hBnd_le : ∀ b ∈ B, b.length ≤ n := fun b hb =>
    (hB.2.1 b hb).2.1.length_le_card.trans (by simp [n])
  have hpts_len : d ≤ n := by
    have hcard : d ≤ pts.length := by
      have : (Finset.univ : Finset (Fin d)).card ≤ pts.toFinset.card := by
        let choosePt : Fin d → Fin n := fun i => (B[i]).head ((hB.2.1 _ (List.getElem_mem _)).1)
        refine Finset.card_le_card_of_injOn choosePt (fun i _ => ?_) (fun i _ j _ hij => ?_)
        · simp only [Finset.mem_coe, List.mem_toFinset]
          exact (hB.2.1 _ (List.getElem_mem _)).2.2 _ (List.head_mem _)
        · have hi := List.head_mem ((hB.2.1 _ (List.getElem_mem _)).1 : B[i] ≠ [])
          have hj := List.head_mem ((hB.2.1 _ (List.getElem_mem _)).1 : B[j] ≠ [])
          have hj_eq : choosePt i ∈ B[j] := by change choosePt i = choosePt j at hij; rw [hij]; exact hj
          exact (hB.2.2.1 _ ((hB.2.1 _ (List.getElem_mem _)).2.2 _ hi)).unique hi hj_eq
      simpa using this.trans pts.toFinset_card_le
    exact hcard.trans (hB.1.length_le_card.trans (by simp [n]))
  let liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  have hS_lift : ∀ p ∈ genGroup liftGens, PairStableElt n d p :=
    pairStableElt_genGroup (pairStable_liftGens' gGens B)
  have hact : IsLeftActionOn (genGroup liftGens) (fun p σ => normPerm (sndPerm n d p * σ)) := by
    refine ⟨fun σ => by simp [sndPerm_one, normPerm_eq], fun p q hp hq σ => ?_⟩
    simp only [normPerm_eq, sndPerm_mul (hS_lift p hp) (hS_lift q hq), mul_assoc]
  have hlift_cov : ∀ g₀ ∈ G, ∃ q ∈ genGroup liftGens,
      fstPerm n d q = g₀ ∧ sndPerm n d q = blockPermOf B g₀ := by
    intro g₀ hg₀
    dsimp only [G] at hg₀
    unfold genGroup at hg₀
    induction hg₀ using Subgroup.closure_induction with
    | mem x hx =>
      exact ⟨pairPerm x (blockPermOf B x), mem_genGroup_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩),
        fstPerm_pairPerm _ _, sndPerm_pairPerm _ _⟩
    | one =>
      exact ⟨1, (genGroup liftGens).one_mem, fstPerm_one n d, by rw [sndPerm_one]; exact φ.map_one.symm⟩
    | mul x y hx hy ihx ihy =>
      obtain ⟨qx, hqx, hqx1, hqx2⟩ := ihx
      obtain ⟨qy, hqy, hqy1, hqy2⟩ := ihy
      have hpx := hS_lift qx hqx; have hpy := hS_lift qy hqy
      refine ⟨qx * qy, (genGroup liftGens).mul_mem hqx hqy, by rw [fstPerm_mul hpx hpy, hqx1, hqy1], ?_⟩
      rw [sndPerm_mul hpx hpy, hqx2, hqy2]; exact (φ.map_mul ⟨x, hx⟩ ⟨y, hy⟩).symm
    | inv x hx ihx =>
      obtain ⟨qx, hqx, hqx1, hqx2⟩ := ihx
      have hpx := hS_lift qx hqx
      refine ⟨qx⁻¹, (genGroup liftGens).inv_mem hqx, by rw [fstPerm_inv hpx, hqx1], ?_⟩
      rw [sndPerm_inv hpx, hqx2]; exact (φ.map_inv ⟨x, hx⟩).symm
  have horb_fin : ∃ S : Finset (Perm (Fin d)), S.card ≤ cap ∧
      ∀ p ∈ genGroup liftGens, normPerm (sndPerm n d p * 1) ∈ S := by
    let S : Finset (Perm (Fin d)) := (G_B : Set (Perm (Fin d))).toFinset
    refine ⟨S, (Nat.card_eq_card_toFinset (G_B : Set (Perm (Fin d)))).symm ▸ hCard_le, fun p hp => ?_⟩
    simp only [S, Set.mem_toFinset, SetLike.mem_coe, normPerm_eq, mul_one]
    have hfs := fst_snd_mem_liftGens' hB hGpts hp
    rw [hfs.2]
    rw [hBG]; exact ⟨⟨fstPerm n d p, hfs.1⟩, Subgroup.mem_top _, rfl⟩
  have horb_spec := actionOrbitBFSP_spec O hcap1 hact horb_fin
  set orbRaw := (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens
    (1 : Perm (Fin d)) cap).run O
  have horb_take : orbRaw.take cap = orbRaw := List.take_of_length_le horb_spec.2.1
  have huElts_spec := allGroupEltsP_spec O uBGens hcap1 hcard_UB_le
  set uEltsRaw := (allGroupEltsP d uBGens cap).run O
  have huElts_take : uEltsRaw.take cap = uEltsRaw := List.take_of_length_le huElts_spec.2.2.1
  have htsGB_idx : U_B.relIndex G_B ≤ cap := by
    have hidx_pos : 0 < Nat.card ↥(U_B.subgroupOf G_B) := Nat.card_pos
    have hm := Subgroup.card_eq_card_quotient_mul_card_subgroup (U_B.subgroupOf G_B)
    have h1 : U_B.relIndex G_B ≤ Nat.card ↥G_B := by
      change Nat.card (G_B ⧸ U_B.subgroupOf G_B) ≤ Nat.card ↥G_B
      exact (Nat.le_mul_of_pos_right _ hidx_pos).trans_eq hm.symm
    exact h1.trans hCard_le
  have htsGB_spec := cosetSubgroupBFSP_spec O gBGens (memGenP d uBGens) cap U_B hUB_le_GB
    (fun σ _ => memGenP_spec O d uBGens σ) htsGB_idx
  set tsGBRaw := (cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap).run O
  have htsGB_take : tsGBRaw.2.take cap = tsGBRaw.2 :=
    List.take_of_length_le (htsGB_spec.2.2.2.2.trans (le_of_eq (max_eq_left hcap1)))
  have hlkp_mem : ∀ (orb : List (Perm (Fin d) × Perm (Fin (n + d))))
      (horb_p : ∀ p ∈ orb, p.2 ∈ genGroup liftGens ∧ sndPerm n d p.2 = p.1)
      (σ : Perm (Fin d)) (hσ : ∃ p ∈ orb, p.1 = σ),
      liftLookup n d orb σ ∈ G ∧ blockPermOf B (liftLookup n d orb σ) = σ := by
    intro orb horb_p σ hσ
    dsimp only [liftLookup]
    by_cases h1 : (normPerm σ == 1) = true
    · rw [ite_eq_left h1]; have hσ1 : σ = 1 := by simpa [normPerm_eq] using h1
      subst hσ1; exact ⟨G.one_mem, φ.map_one⟩
    · rw [ite_eq_right h1]
      have hex : (orb.find? (fun p => p.1 == normPerm σ)).isSome := by
        rw [List.find?_isSome]; obtain ⟨p, hp, hpeq⟩ := hσ
        exact ⟨p, hp, by simp [normPerm_eq, hpeq]⟩
      obtain ⟨p, hp_find⟩ := Option.isSome_iff_exists.1 hex
      have hp_mem := List.mem_of_find?_eq_some hp_find
      have hp_eq : p.1 = σ := by simpa [normPerm_eq, beq_iff_eq] using List.find?_some hp_find
      rw [hp_find]
      have hfs := fst_snd_mem_liftGens' hB hGpts (horb_p p hp_mem).1
      refine ⟨hfs.1, ?_⟩
      rw [← hfs.2, (horb_p p hp_mem).2, hp_eq]
  have horb_all : ∀ σ ∈ G_B, ∃ p ∈ orbRaw, p.1 = σ := fun σ hσ => by
    rw [hBG] at hσ; rcases hσ with ⟨g, _, rfl⟩
    obtain ⟨q, hq, _, hq2⟩ := hlift_cov g.1 g.2
    obtain ⟨p, hp, hp1⟩ := horb_spec.2.2.2.1 q hq
    have hp1' : p.1 = sndPerm n d q := by simpa [normPerm_eq, mul_one] using hp1
    exact ⟨p, hp, hp1'.trans hq2⟩
  have horb_p : ∀ p ∈ orbRaw, p.2 ∈ genGroup liftGens ∧ sndPerm n d p.2 = p.1 := fun p hp => by
    have h := horb_spec.2.2.1 p hp; simpa [normPerm_eq, mul_one] using h
  set ys := B.map (blockProdAtSLP n c₀)
  have hys_wf : ∀ y ∈ ys, y.WellFormed := fun y hy => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy; exact (blockProdAtSLP_spec.{0} n c₀ b).1
  have hys_vars : ∀ y ∈ ys, y.VarsIn pts := fun y hy => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    exact SLP.varsIn_mono (fun x hx => (hB.2.1 b hb).2.2 x hx) (blockProdAtSLP_varsIn c₀ b)
  have hc₀_bit : bitLen c₀ ≤ 4 * n + 2 := by
    have hc0_nat : c₀.natAbs ≤ n ^ 3 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc₀_lo, Nat.cast_pow]; exact hc₀_hi
    have hlt : c₀.natAbs < 2 ^ (3 * n + 1) := by
      calc c₀.natAbs ≤ n ^ 3 := hc0_nat
        _ < (2 ^ n) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_self (a := 2) (by omega)) (by omega)
        _ = 2 ^ (3 * n) := by rw [← pow_mul]; ring_nf
        _ < 2 ^ (3 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    unfold bitLen; have := Nat.size_le.2 hlt; omega
  have hys_bits : ∀ y ∈ ys, y.ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) := fun y hy => by
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
    exact blockProdAtSLP_constBitsLe (hc₀_bit.trans (by omega)) (by omega) b
  have hys_meas : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤ d * (3 * n + 2) ∧
      ((List.range d).map fun s => (ys.getD s ⟨[]⟩).deg).foldr max 1 ≤ 2 * n + 1 := by
    have h1_each : ∀ s ∈ List.range d, (ys.getD s ⟨[]⟩).gates.length ≤ 3 * n + 2 ∧
        (ys.getD s ⟨[]⟩).deg ≤ 2 * n + 1 := by
      intro s hs
      have hsB : s < B.length := List.mem_range.1 hs
      rw [List.getD_eq_getElem _ _ (by simpa [ys] using hsB), List.getElem_map]
      have hsp := blockProdAtSLP_spec.{0} n c₀ (B[s]'hsB)
      have hb := hBnd_le _ (List.getElem_mem hsB)
      omega
    have hsum1 : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤ d * (3 * n + 2) := by
      have h1 := List.sum_le_length_nsmul ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length)
        (3 * n + 2) fun k hk => by obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk; exact (h1_each s hs).1
      simpa [List.length_map, List.length_range, smul_eq_mul] using h1
    have hfold : ∀ l : List ℕ, (∀ x ∈ l, x ≤ 2 * n + 1) → l.foldr max 1 ≤ 2 * n + 1 := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih => intro hx; exact max_le (hx x List.mem_cons_self) (ih fun y hy => hx y (List.mem_cons_of_mem _ hy))
    refine ⟨hsum1, hfold _ fun k hk => ?_⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hk; exact (h1_each s hs).2
  dsimp only [z, constructInvNonGiantLeafP]
  simp only [Prog.run_bind]
  rw [horb_take, huElts_take, htsGB_take]
  set ts_UK := uEltsRaw.map (liftLookup n d orbRaw)
  set ts_GU := tsGBRaw.2.map (liftLookup n d orbRaw)
  set gNonId := (orbRaw.filter fun p => p.1 != 1).map (fun p => fstPerm n d p.2)
  have hgNonId : ∀ g ∈ gNonId, g ∈ G ∧ blockPermOf B g ≠ 1 := by
    intro g hg_m
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hg_m
    obtain ⟨hp_orb, hp_ne⟩ := List.mem_filter.1 hp
    have hfs := fst_snd_mem_liftGens' hB hGpts (horb_spec.2.2.1 p hp_orb).1
    refine ⟨hfs.1, ?_⟩
    have hne1 : p.1 ≠ 1 := by simpa using hp_ne
    have hpeq := (horb_spec.2.2.1 p hp_orb).2
    simp only [normPerm_eq, mul_one] at hpeq
    rwa [← hfs.2, hpeq]
  let K_blk' : Subgroup (Perm (Fin n)) :=
    { carrier := { g | g ∈ G ∧ blockPermOf B g = 1 }
      one_mem' := ⟨G.one_mem, φ.map_one⟩
      mul_mem' := fun {a b} ha hb => ⟨G.mul_mem ha.1 hb.1, by
        have := φ.map_mul ⟨a, ha.1⟩ ⟨b, hb.1⟩
        change blockPermOf B (a * b) = blockPermOf B a * blockPermOf B b at this
        rw [this, ha.2, hb.2, mul_one]⟩
      inv_mem' := fun {a} ha => ⟨G.inv_mem ha.1, by
        have := φ.map_inv ⟨a, ha.1⟩
        change blockPermOf B a⁻¹ = (blockPermOf B a)⁻¹ at this
        rw [this, ha.2, inv_one]⟩ }
  have hK_le_G : K_blk' ≤ G := fun _ h => h.1
  have hK_le_U' : K_blk' ≤ U := fun g hg => hK_le_U g hg.1 hg.2
  have hK_idx_M : K_blk'.relIndex (GalLab f ℓ) ≤ cap * M := by
    have hKU_rel : K_blk'.relIndex U ≤ cap := by
      let mapKU : U ⧸ K_blk'.subgroupOf U → U_B := Quotient.lift (fun u : U =>
          (⟨blockPermOf B u.1, by rw [hBU]; exact ⟨⟨u.1, hUG u.2⟩, Subgroup.mem_subgroupOf.2 u.2, rfl⟩⟩ : U_B)) fun a b hab => by
        have hab' := (QuotientGroup.leftRel_apply).1 hab
        have hker : blockPermOf B (a.1⁻¹ * b.1) = 1 := hab'.2
        have hmul := hφ_mul a.1 (hUG a.2) b.1 (hUG b.2)
        rw [hmul] at hker
        exact Subtype.ext (inv_mul_eq_one.1 hker)
      have hinj : Function.Injective mapKU := by
        refine Quotient.ind₂ fun a b h => Quotient.sound ?_
        change (QuotientGroup.leftRel _) a b
        rw [QuotientGroup.leftRel_apply]
        have heq : blockPermOf B a.1 = blockPermOf B b.1 := congrArg Subtype.val h
        refine ⟨G.mul_mem (G.inv_mem (hUG a.2)) (hUG b.2), ?_⟩
        change blockPermOf B (a.1⁻¹ * b.1) = 1
        have hmul := hφ_mul a.1 (hUG a.2) b.1 (hUG b.2)
        rw [hmul, heq, inv_mul_cancel]
      calc K_blk'.relIndex U = Nat.card (U ⧸ K_blk'.subgroupOf U) := rfl
        _ ≤ Nat.card ↥U_B := Nat.card_le_card_of_injective mapKU hinj
        _ ≤ cap := hcard_UB_le
    have hmul := Subgroup.relIndex_mul_relIndex K_blk' U (GalLab f ℓ) hK_le_U' (hUG.trans hGG)
    rw [← hmul]
    exact Nat.mul_le_mul hKU_rel hUidx
  obtain ⟨c_ex, hc_le, hc_sep⟩ := horner_ys_exists_sep' ℓ hB hGpts c₀ hc₀_inj gNonId hgNonId
  let test : ℤ → GProg Bool := fun c =>
    sepFromOneP f a (cap * M + 1) (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
  have hgal_orb : ∀ c : ℤ,
      ∃ Eset : Finset ℂ,
        Eset.card ≤ (cap * M + 1) + 1 ∧
        (∀ e ∈ Eset, ∃ π : Perm (Fin n),
          e = slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel π)) ∧
        (∀ π ∈ GalLab f ℓ, ∀ e ∈ Eset, ∀ σ : Perm (Fin n),
          e = slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel σ) →
          slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel ⇑(π * σ)) ∈ Eset) ∧
        (∀ p ∈ gNonId.map fun g => ((1 : Perm (Fin n)), g),
          slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel p.1) ∈ Eset ∧
          slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c)).relabel p.2) ∈ Eset) := by
    intro c
    refine galOrbit_finset_of_stab (f := f) (ℓ := ℓ) (M := cap * M + 1)
      (hK_le_G.trans hGG) (hK_idx_M.trans (Nat.le_succ _)) (fun k hk => ?_)
      (pairs := gNonId.map fun g => ((1 : Perm (Fin n)), g)) (fun p hp => ?_)
    · exact horner_ys_ker_fix' ℓ hB hGpts c₀ c hk.1 hk.2
    · obtain ⟨g, hg_m, rfl⟩ := List.mem_map.1 hp
      exact ⟨(GalLab f ℓ).one_mem, hGG (hgNonId g hg_m).1⟩
  have hex : ∃ k : ℕ, k ≤ d * gNonId.length ∧ (test ((0 + k : ℕ) : ℤ)).run O = true := by
    refine ⟨c_ex, hc_le, ?_⟩
    rw [Nat.zero_add]
    dsimp only [test, sepFromOneP]
    rw [sepPairsRelabelP_spec hO hg (hgal_orb (c_ex : ℤ))]
    intro p hp
    obtain ⟨g, hg_m, rfl⟩ := List.mem_map.1 hp
    rw [slp_relabel_one]; exact (hc_sep g hg_m).symm
  have hc1_spec := findSepIntP_spec O 0 (d * gNonId.length) test hex
  set c₁ := (findSepIntP 0 (d * gNonId.length) test).run O
  have hc1_sep : ∀ g ∈ gNonId,
      slpVal ℓ ((composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)).relabel g) ≠
        slpVal ℓ (composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)) := by
    have htrue := hc1_spec.2.2
    dsimp only [test, sepFromOneP] at htrue
    rw [sepPairsRelabelP_spec hO hg (hgal_orb c₁)] at htrue
    intro g hg_m heq
    exact htrue ((1 : Perm (Fin n)), g) (List.mem_map.2 ⟨g, hg_m, rfl⟩)
      (by rw [slp_relabel_one]; exact heq.symm)
  set z₀ := composeSLPs ys (hornerPtsSLP d (List.finRange d) c₁)
  have hG_horner := hornerPtsSLP_spec.{0} (List.finRange d) c₁
  have hz₀_wf : z₀.WellFormed := composeSLPs_wellFormed hys_wf hG_horner.1
  have hz₀_vars : z₀.VarsIn pts := composeSLPs_varsIn hys_vars
  have hgNonId_len : gNonId.length ≤ cap := by
    calc gNonId.length = (orbRaw.filter fun p => p.1 != 1).length := List.length_map _
      _ ≤ orbRaw.length := List.length_filter_le _ _
      _ ≤ cap := horb_spec.2.1
  have hc1_bit : bitLen c₁ ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := by
    have h1 := hc1_spec.1; have h2 := hc1_spec.2.1
    have hdg_le : d * gNonId.length ≤ d * cap := Nat.mul_le_mul_left d hgNonId_len
    have hnat : c₁.natAbs ≤ d * cap := by omega
    have hlt : c₁.natAbs < 2 ^ (3 * n + 1) := by
      have hd2 : d < 2 ^ n :=
        (Nat.lt_pow_self (a := 2) (by omega)).trans_le (Nat.pow_le_pow_right (by omega) hpts_len)
      have h4d : cap ≤ 2 ^ (2 * n) := by
        calc cap = 2 ^ (2 * d) := by dsimp only [cap]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      calc c₁.natAbs ≤ d * cap := hnat
        _ < 2 ^ n * cap := Nat.mul_lt_mul_of_pos_right hd2 hcap1
        _ ≤ 2 ^ n * 2 ^ (2 * n) := Nat.mul_le_mul_left _ h4d
        _ = 2 ^ (3 * n) := by rw [← pow_add]; ring_nf
        _ < 2 ^ (3 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    unfold bitLen; have := Nat.size_le.2 hlt; omega
  have hz₀_bits : z₀.ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) :=
    composeSLPs_constBitsLe (by omega) hys_bits (hG_horner.2.2.2.2.2.1 (by omega) hc1_bit)
  have htr_UK : IsLeftTransversal U K_blk' ts_UK := by
    refine ⟨fun t ht => ?_, ?_, fun t₁ h1 t₂ h2 hmem => ?_, fun u hu => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 ht
      have hσ_mem : σ ∈ U_B := (huElts_spec.2.2.2 σ).1 hσ
      obtain ⟨hmemG, hblock⟩ := hlkp_mem orbRaw horb_p σ (horb_all σ (hUB_le_GB hσ_mem))
      exact (hmem_U_iff _ hmemG).2 (by rw [hblock]; exact hσ_mem)
    · rw [List.nodup_map_iff_inj_on huElts_spec.1]
      intro σ₁ h1 σ₂ h2 heq
      have p1 := (hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hUB_le_GB ((huElts_spec.2.2.2 σ₁).1 h1)))).2
      have p2 := (hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hUB_le_GB ((huElts_spec.2.2.2 σ₂).1 h2)))).2
      rw [← p1, ← p2, heq]
    · obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.1 h1
      obtain ⟨σ₂, hσ₂, rfl⟩ := List.mem_map.1 h2
      have hl1 := hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hUB_le_GB ((huElts_spec.2.2.2 σ₁).1 hσ₁)))
      have hl2 := hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hUB_le_GB ((huElts_spec.2.2.2 σ₂).1 hσ₂)))
      have hmul := hφ_mul _ hl1.1 _ hl2.1
      have hke : blockPermOf B ((liftLookup n d orbRaw σ₁)⁻¹ * liftLookup n d orbRaw σ₂) = 1 := hmem.2
      rw [hke, hl1.2, hl2.2] at hmul
      have hσeq : σ₁ = σ₂ := inv_mul_eq_one.1 hmul.symm
      subst hσeq; rfl
    · have hσ : blockPermOf B u ∈ U_B := by
        rw [hBU]; exact ⟨⟨u, hUG hu⟩, Subgroup.mem_subgroupOf.2 hu, rfl⟩
      have hmem_l : blockPermOf B u ∈ uEltsRaw := (huElts_spec.2.2.2 _).2 hσ
      refine ⟨liftLookup n d orbRaw (blockPermOf B u), List.mem_map.2 ⟨_, hmem_l, rfl⟩, ?_⟩
      have hl := hlkp_mem orbRaw horb_p (blockPermOf B u) (horb_all _ (hUB_le_GB hσ))
      refine ⟨G.mul_mem (G.inv_mem hl.1) (hUG hu), ?_⟩
      have hmul := hφ_mul _ hl.1 _ (hUG hu)
      rw [hmul, hl.2, inv_mul_cancel]
  have htr_GU : IsLeftTransversal G U ts_GU := by
    have hts_B := htsGB_spec.2.2.1
    refine ⟨fun t ht => ?_, ?_, fun t₁ h1 t₂ h2 hmem => ?_, fun g hg => ?_⟩
    · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.1 ht
      exact (hlkp_mem orbRaw horb_p σ (horb_all σ (hts_B.1 σ hσ))).1
    · rw [List.nodup_map_iff_inj_on hts_B.2.1]
      intro σ₁ h1 σ₂ h2 heq
      have p1 := (hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hts_B.1 σ₁ h1))).2
      have p2 := (hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hts_B.1 σ₂ h2))).2
      rw [← p1, ← p2, heq]
    · obtain ⟨σ₁, hσ₁, rfl⟩ := List.mem_map.1 h1
      obtain ⟨σ₂, hσ₂, rfl⟩ := List.mem_map.1 h2
      have hl1 := hlkp_mem orbRaw horb_p σ₁ (horb_all σ₁ (hts_B.1 σ₁ hσ₁))
      have hl2 := hlkp_mem orbRaw horb_p σ₂ (horb_all σ₂ (hts_B.1 σ₂ hσ₂))
      have hmul := hφ_mul _ hl1.1 _ hl2.1
      rw [hl1.2, hl2.2] at hmul
      have hUB_mem : σ₁⁻¹ * σ₂ ∈ U_B := by
        rw [← hmul, ← hmem_U_iff _ (G.mul_mem (G.inv_mem hl1.1) hl2.1)]
        exact hmem
      have hσeq := hts_B.2.2.1 σ₁ hσ₁ σ₂ hσ₂ hUB_mem
      subst hσeq; rfl
    · have hσG : blockPermOf B g ∈ G_B := by
        rw [hBG]; exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
      obtain ⟨σ, hσ, hσ_U⟩ := hts_B.2.2.2 _ hσG
      refine ⟨liftLookup n d orbRaw σ, List.mem_map.2 ⟨σ, hσ, rfl⟩, ?_⟩
      have hl := hlkp_mem orbRaw horb_p σ (horb_all σ (hts_B.1 σ hσ))
      rw [hmem_U_iff _ (G.mul_mem (G.inv_mem hl.1) hg)]
      have hmul := hφ_mul _ hl.1 _ hg
      rwa [hmul, hl.2]
  have hh_GU : ts_GU.head? = some 1 := by
    have hhead := htsGB_spec.2.2.2.1
    cases hts : tsGBRaw.2 with
    | nil => simp [hts] at hhead
    | cons σ tl =>
      rw [hts] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      dsimp only [ts_GU]
      rw [hts, List.map_cons, List.head?_cons]
      simp [liftLookup, normPerm_eq]
  have hz₀_stab : ∀ g ∈ G, slpVal ℓ (z₀.relabel g) = slpVal ℓ z₀ ↔ g ∈ K_blk' := by
    intro g hgG
    constructor
    · intro heq
      refine ⟨hgG, ?_⟩
      by_contra hne
      obtain ⟨p, hp, hp1⟩ := horb_all (blockPermOf B g) (by
        rw [hBG]; exact ⟨⟨g, hgG⟩, Subgroup.mem_top _, rfl⟩)
      have hp_filt : p ∈ orbRaw.filter fun p => p.1 != 1 :=
        List.mem_filter.2 ⟨hp, by simp [hp1, hne]⟩
      let g' := fstPerm n d p.2
      have hg'_mem : g' ∈ gNonId := List.mem_map.2 ⟨p, hp_filt, rfl⟩
      have hg'_prop := hgNonId g' hg'_mem
      have hk_ker : blockPermOf B (g'⁻¹ * g) = 1 := by
        have hfs := fst_snd_mem_liftGens' hB hGpts (horb_spec.2.2.1 p hp).1
        have hpeq := (horb_spec.2.2.1 p hp).2
        simp only [normPerm_eq, mul_one] at hpeq
        have hg'B : blockPermOf B g' = blockPermOf B g := by rw [← hfs.2, hpeq, hp1]
        have hmul := hφ_mul _ hg'_prop.1 _ hgG
        rw [hmul, hg'B, inv_mul_cancel]
      have hk_fix := horner_ys_ker_fix' ℓ hB hGpts c₀ c₁
        (G.mul_mem (G.inv_mem hg'_prop.1) hgG) hk_ker
      have hcomp : slpVal ℓ (z₀.relabel g) = slpVal ℓ (z₀.relabel g') := by
        have hgg' : g = g' * (g'⁻¹ * g) := by group
        conv_lhs => rw [hgg', ← slp_relabel_comp]
        exact slpVal_relabel_eq_of_mem_galLab (hGG hg'_prop.1) hk_fix
      exact hc1_sep g' hg'_mem (hcomp.symm.trans heq)
    · intro hk; exact horner_ys_ker_fix' ℓ hB hGpts c₀ c₁ hk.1 hk.2
  have hsym_spec := symmetrizeSLPP_spec hO hg hGG hUG hK_le_U' hUidx htr_UK htr_GU hh_GU hz₀_wf hz₀_stab
  have hsym_vars := symmetrizeSLPP_varsIn O (f := f) (a := a) (M := M)
    hz₀_vars (ts_AK := ts_GU) fun c hc x hx => hGpts c (hUG (htr_UK.1 c hc)) x hx
  have hlen_UK : ts_UK.length ≤ cap := by
    dsimp only [ts_UK]; rw [List.length_map]; exact huElts_spec.2.2.1
  have hlen_GU : ts_GU.length ≤ cap := by
    dsimp only [ts_GU]; rw [List.length_map]; exact htsGB_spec.2.2.2.2.trans (le_of_eq (max_eq_left hcap1))
  have hbit_prod : bitLen ((ts_UK.length * ts_GU.tail.length : ℕ) : ℤ) ≤
      10 * n + 4 * Nat.size (M + 2) + 20 := by
    have htail : ts_GU.tail.length ≤ cap :=
      (by simp only [List.length_tail]; exact Nat.sub_le _ 1 : ts_GU.tail.length ≤ ts_GU.length).trans hlen_GU
    have h44 : ts_UK.length * ts_GU.tail.length < 2 ^ (4 * n + 1) := by
      have h4d2 : cap ≤ 2 ^ (2 * n) := by
        calc cap = 2 ^ (2 * d) := by dsimp only [cap]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by omega) (by omega)
      calc ts_UK.length * ts_GU.tail.length ≤ cap * cap := Nat.mul_le_mul hlen_UK htail
        _ ≤ 2 ^ (2 * n) * 2 ^ (2 * n) := Nat.mul_le_mul h4d2 h4d2
        _ = 2 ^ (4 * n) := by rw [← pow_add]; ring_nf
        _ < 2 ^ (4 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact (bitLen_natCast_lt_pow h44).trans (by omega)
  have hmeas_z0 := composeSLPs_measure_le ys (hornerPtsSLP d (List.finRange d) c₁)
  have hG_len : (hornerPtsSLP d (List.finRange d) c₁).gates.length ≤ 3 * d + 2 := by
    simpa using hG_horner.2.2.1.le
  have hG_deg : (hornerPtsSLP d (List.finRange d) c₁).deg ≤ 2 * d + 1 := by
    simpa using hG_horner.2.2.2.1
  have hz0_g : z₀.gates.length ≤ 8 * d * (n + 2) := by
    have hsum : ((List.range d).map fun s => (ys.getD s ⟨[]⟩).gates.length).sum ≤ d * (3 * n + 2) := hys_meas.1
    have hstep1 : z₀.gates.length ≤ 1 + d * (3 * n + 2) + (3 * d + 2) + 1 := by
      have := hmeas_z0.1; linarith only [this, hsum, hG_len]
    exact hstep1.trans (by nlinarith only [hd])
  have hz0_d : z₀.deg ≤ 8 * d * (n + 2) := by
    have hdm : max (2 * n + 1) ((2 * d + 1) * (2 * n + 2)) ≤ 8 * d * (n + 2) :=
      max_le (by nlinarith only [hd]) (by nlinarith only [hd])
    exact hmeas_z0.2.2.2.trans ((max_le_max hys_meas.2 (Nat.mul_le_mul hG_deg (by omega))).trans hdm)
  have h40 := leaf_sym_arith hcap1 (by nlinarith only [hd] : 2 ≤ d * (n + 2))
  refine ⟨hsym_spec.1, hsym_vars, hsym_spec.2.2.2.1 (by omega) hbit_prod hz₀_bits, ?_, ?_, hsym_spec.2.2.2.2⟩
  · calc ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).gates.length
        = 2 + ts_UK.length * (z₀.gates.length + 2) := hsym_spec.2.1
      _ ≤ 2 + cap * (8 * d * (n + 2) + 2) :=
          Nat.add_le_add_left (Nat.mul_le_mul hlen_UK (Nat.add_le_add_right hz0_g 2)) 2
      _ ≤ 40 * cap * d * (n + 2) := by simpa only [mul_assoc] using h40.1
  · have h1 : 1 ≤ 8 * d * (n + 2) := by nlinarith only [hd]
    calc ((symmetrizeSLPP f a M z₀ ts_UK ts_GU).run O).deg
        ≤ 1 + ts_UK.length * (max z₀.deg 1 + 1) := hsym_spec.2.2.1
      _ ≤ 1 + cap * (8 * d * (n + 2) + 1) :=
          Nat.add_le_add_left (Nat.mul_le_mul hlen_UK (Nat.add_le_add_right (max_le hz0_d h1) 1)) 1
      _ ≤ 40 * cap * d * (n + 2) := by simpa only [mul_assoc] using h40.2

private lemma cost_hornerComposeSep' {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (B : List (List (Fin f.natDegree)))
      (c₀ : ℤ) (gNonId : List (Perm (Fin f.natDegree))) (M_hor cap X : ℕ),
      2 ≤ X → f.natDegree ≤ X → inSize f a ≤ X →
      0 ≤ c₀ → c₀ ≤ f.natDegree ^ 3 →
      B.length ≤ f.natDegree → (∀ b ∈ B, b.length ≤ f.natDegree) →
      1 ≤ cap → Nat.size cap ≤ 3 * X → gNonId.length ≤ cap → M_hor ≤ cap * X →
      (findSepIntP 0 (B.length * gNonId.length) fun c =>
        sepFromOneP f a M_hor
          (composeSLPs (B.map (blockProdAtSLP f.natDegree c₀))
            (hornerPtsSLP B.length (List.finRange B.length) c)) gNonId).cost O ≤
        K * cap ^ K * X ^ K := by
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let C : ℕ := 2 * Ksp * 44 ^ Ksp + 4 * Ksp + 4
  refine ⟨C, fun f a B c₀ gNonId M_hor cap X hX2 hnX haX hc0_lo hc0_hi hd_n hBlen hcap1
      hcap_sz hgLen hM_le => ?_⟩
  let n := f.natDegree; let d := B.length; let ys := B.map (blockProdAtSLP n c₀)
  have hX1 : 1 ≤ X := by omega
  have hd_X : d ≤ X := hd_n.trans hnX
  let test : ℤ → GProg Bool := fun c =>
    sepFromOneP f a M_hor (composeSLPs ys (hornerPtsSLP d (List.finRange d) c)) gNonId
  have hper : ∀ k ≤ d * gNonId.length, (test (k : ℤ)).cost O ≤ Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp) := by
    intro k hk
    have hk_bit : bitLen (k : ℤ) ≤ 5 * X := by
      have hk_le : k ≤ X * cap := hk.trans (Nat.mul_le_mul hd_X hgLen)
      have hX_pow : X < 2 ^ X := Nat.lt_pow_self (a := 2) (by omega)
      have hcap_pow : cap < 2 ^ Nat.size cap := Nat.size_le.1 le_rfl
      have hlt : k < 2 ^ (4 * X) := by
        calc k ≤ X * cap := hk_le
          _ < 2 ^ X * 2 ^ Nat.size cap := Nat.mul_lt_mul'' hX_pow hcap_pow
          _ = 2 ^ (X + Nat.size cap) := (pow_add 2 X _).symm
          _ ≤ 2 ^ (4 * X) := Nat.pow_le_pow_right (by omega) (by omega)
      unfold bitLen; rw [Int.natAbs_natCast]; have := Nat.size_le.2 hlt; omega
    let H := hornerPtsSLP d (List.finRange d) (k : ℤ)
    have hz_meas : slpMeasure (composeSLPs ys H) ≤ 40 * X ^ 2 :=
      hornerCompose_measure_le B c₀ (k : ℤ) hX2 hnX hc0_lo hc0_hi hd_n hBlen hk_bit
    have harg : M_hor + slpMeasure (composeSLPs ys H) + (gNonId.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length + inSize f a + 2 ≤
        44 * cap * X ^ 2 := by
      have hm_len : (gNonId.map fun g => ((1 : Perm (Fin f.natDegree)), g)).length = gNonId.length := List.length_map _
      have hXX : X ^ 2 ≤ cap * X ^ 2 := Nat.le_mul_of_pos_left _ hcap1
      have h1X : 1 ≤ X ^ 2 := by nlinarith only [hX2]
      have hX_sq : X ≤ X ^ 2 := by nlinarith only [hX2]
      have hM_sq : M_hor ≤ cap * X ^ 2 := hM_le.trans (Nat.mul_le_mul_left cap hX_sq)
      have hg_sq : gNonId.length ≤ cap * X ^ 2 := hgLen.trans (Nat.le_mul_of_pos_right cap h1X)
      have h40 : slpMeasure (composeSLPs ys H) ≤ 40 * (cap * X ^ 2) := hz_meas.trans (Nat.mul_le_mul_left 40 hXX)
      have hin_sq : inSize f a + 2 ≤ cap * X ^ 2 := by
        calc inSize f a + 2 ≤ X + X := by omega
          _ = 2 * X := by ring
          _ ≤ X * X := Nat.mul_le_mul_right X hX2
          _ = X ^ 2 := by ring
          _ ≤ cap * X ^ 2 := hXX
      have h44 : 44 * cap * X ^ 2 = 44 * (cap * X ^ 2) := by ring
      rw [h44]
      linarith only [hm_len, hM_sq, hg_sq, h40, hin_sq]
    dsimp only [test, sepFromOneP]
    calc (sepPairsRelabelP f a M_hor (composeSLPs ys H) (gNonId.map fun g => (1, g))).cost O
        ≤ Ksp * (M_hor + slpMeasure (composeSLPs ys H) + (gNonId.map fun g => (1, g)).length + inSize f a + 2) ^ Ksp :=
          hKsp f a M_hor (composeSLPs ys H) _
      _ ≤ Ksp * (44 * cap * X ^ 2) ^ Ksp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ksp)
      _ = Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp) := by
          rw [mul_assoc 44 cap, mul_pow, mul_pow, ← pow_mul]; ring
  have hc := cost_findSepIntP_le O 0 (d * gNonId.length)
    (Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp)) test (fun k hk => by simpa using hper k hk)
  have hlen_bound : d * gNonId.length + 1 ≤ 2 * cap * X := by
    have h1 : d * gNonId.length ≤ cap * X := (Nat.mul_le_mul hd_X hgLen).trans_eq (mul_comm _ _)
    have h2 : 1 ≤ cap * X := Nat.mul_le_mul hcap1 hX1
    have hbc : 2 * cap * X = 2 * (cap * X) := by ring
    omega
  have hC1 : 2 * (Ksp * 44 ^ Ksp) ≤ C := by dsimp only [C]; rw [← Nat.mul_assoc]; omega
  calc (findSepIntP 0 (d * gNonId.length) test).cost O
      ≤ (d * gNonId.length + 1) * (Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp)) := hc
    _ ≤ (2 * cap * X) * (Ksp * 44 ^ Ksp * cap ^ Ksp * X ^ (2 * Ksp)) := Nat.mul_le_mul_right _ hlen_bound
    _ = (2 * (Ksp * 44 ^ Ksp)) * cap ^ (Ksp + 1) * X ^ (2 * Ksp + 1) := by ring
    _ ≤ C * cap ^ C * X ^ C :=
        Nat.mul_le_mul (Nat.mul_le_mul hC1 (Nat.pow_le_pow_right hcap1 (by dsimp only [C]; omega)))
          (Nat.pow_le_pow_right hX1 (by dsimp only [C]; omega))

/-- Cost bound for `constructInvNonGiantLeafP`. -/
theorem cost_constructInvNonGiantLeafP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree)))
      (gBGens uBGens : List (Perm (Fin B.length))) (c₀ : ℤ),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      0 ≤ c₀ → c₀ ≤ f.natDegree ^ 3 →
      (constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀).cost O ≤
        K * 2 ^ (K * B.length) *
          (M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2) ^ K := by
  obtain ⟨Korb, hKorb⟩ := cost_actionOrbitBFSP hO
  obtain ⟨Kell, hKell⟩ := cost_allGroupEltsP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Kmem, hKmem⟩ := cost_memGenP hO
  obtain ⟨Khc, hKhc⟩ := cost_hornerComposeSep' hO hA
  obtain ⟨Ksym, hKsym⟩ := cost_symmetrizeSLPP hO hA
  let C0 : ℕ := Korb + Kell + Kr + Kmem + Khc + Ksym + 10
  let E : ℕ := 20 * C0
  let M_coef : ℕ := 20 * C0 * 100 ^ C0
  let K : ℕ := max M_coef E
  refine ⟨K, fun f a M B gGens gBGens uBGens c₀ hBlen hdn hc₀_lo hc₀_hi => ?_⟩
  let n := f.natDegree; let d := B.length
  let X := M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hn_X : n ≤ X := (natDegree_le_inSize f a).trans (by omega)
  have hd_X : d ≤ X := hdn.trans hn_X
  have hd_in : d ≤ inSize f a := hdn.trans (natDegree_le_inSize f a)
  have ha_X : inSize f a ≤ X := by omega
  have hcap1 : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
  have hcap_sz : Nat.size (4 ^ d) ≤ 3 * X := by
    have hlt : 4 ^ d < 2 ^ (2 * X + 1) := by
      calc 4 ^ d = 2 ^ (2 * d) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 2 ^ (2 * X) := Nat.pow_le_pow_right (by omega) (by omega)
        _ < 2 ^ (2 * X + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    exact (Nat.size_le.2 hlt).trans (by omega)
  have hb_all : ∀ {m k_b k_d k_x b : ℕ}, k_b ≤ C0 → k_d ≤ 4 * C0 → k_x ≤ 4 * C0 → b ≤ 100 →
      m * b ^ k_b * 2 ^ (k_d * d) * X ^ k_x ≤ m * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
    intro m k_b k_d k_x b hkb hkd hkx hb
    have hE1 : 4 * C0 ≤ E := by dsimp only [E]; omega
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul_left m ((Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) hkb)))
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d (hkd.trans hE1))))
      (Nat.pow_le_pow_right hX1 (hkx.trans hE1))
  dsimp only [constructInvNonGiantLeafP]
  rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind]
  set liftGens := gGens.map fun g => pairPerm g (blockPermOf B g)
  set orbRaw := (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens (1 : Perm (Fin d)) (4 ^ d)).run O
  set orb := orbRaw.take (4 ^ d)
  set uEltsRaw := (allGroupEltsP d uBGens (4 ^ d)).run O
  set uElts := uEltsRaw.take (4 ^ d)
  set tsGBRaw := (cosetSubgroupBFSP d gBGens (memGenP d uBGens) (4 ^ d)).run O
  set tsGB := tsGBRaw.2.take (4 ^ d)
  set ts_UK := uElts.map (liftLookup n d orb)
  set ts_GU := tsGB.map (liftLookup n d orb)
  set gNonId := (orb.filter fun p => p.1 != 1).map (fun p => fstPerm n d p.2)
  let cap := 4 ^ d
  have h4p : ∀ k, (4 ^ d) ^ k = 2 ^ (2 * k * d) := fun k => by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul (2 : ℕ) 2 d, ← pow_mul, Nat.mul_right_comm]
  have h1 : (actionOrbitBFSP (fun p σ => normPerm (sndPerm n d p * σ)) liftGens (1 : Perm (Fin d)) cap).cost O ≤
      C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
    have harg : cap + (n + d) + liftGens.length + 2 ≤ 4 * cap * X := by
      have hll : liftGens.length = gGens.length := List.length_map _
      have hg2 : liftGens.length + 2 ≤ X := by rw [hll]; dsimp only [X]; omega
      have hX3 : (n + d) + liftGens.length + 2 ≤ 3 * X := by
        calc (n + d) + liftGens.length + 2 = n + d + (liftGens.length + 2) := by ring
          _ ≤ X + X + X := Nat.add_le_add (Nat.add_le_add hn_X hd_X) hg2
          _ = 3 * X := by ring
      calc cap + (n + d) + liftGens.length + 2 ≤ cap * 1 + 3 * X := by linarith only [hX3]
        _ ≤ cap * X + 3 * (cap * X) :=
            Nat.add_le_add (Nat.mul_le_mul_left cap hX1) (Nat.mul_le_mul_left 3 (Nat.le_mul_of_pos_left X hcap1))
        _ = 4 * cap * X := by ring
    calc _ ≤ Korb * (cap + (n + d) + liftGens.length + 2) ^ Korb := hKorb _ _ _ _ _
      _ ≤ Korb * (4 * cap * X) ^ Korb := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = Korb * 4 ^ Korb * 2 ^ (2 * Korb * d) * X ^ Korb := by
          rw [mul_assoc 4 cap, mul_pow, mul_pow, h4p]; ring
      _ ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
          have := hb_all (m := C0) (k_b := Korb) (k_d := 2 * Korb) (k_x := Korb) (b := 4)
            (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by omega)
          exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)))) this
  have h2 : (allGroupEltsP d uBGens cap).cost O ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
    have harg : cap + d + uBGens.length + 2 ≤ 4 * cap * X := by
      have hu2 : uBGens.length + 2 ≤ X := by dsimp only [X]; omega
      have huX : d + uBGens.length + 2 ≤ 2 * X := by
        calc d + uBGens.length + 2 = d + (uBGens.length + 2) := by ring
          _ ≤ X + X := Nat.add_le_add hd_X hu2
          _ = 2 * X := by ring
      have hcap1' : 1 ≤ cap := hcap1
      set T := cap * X
      calc cap + d + uBGens.length + 2 ≤ cap * 1 + 2 * X := by linarith only [huX]
        _ ≤ cap * X + 2 * (cap * X) :=
            Nat.add_le_add (Nat.mul_le_mul_left cap hX1) (Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left X hcap1'))
        _ = T + 2 * T := rfl
        _ ≤ 4 * T := by omega
        _ = 4 * cap * X := by dsimp only [T]; rw [← mul_assoc]
    calc _ ≤ Kell * (cap + d + uBGens.length + 2) ^ Kell := hKell _ _ _
      _ ≤ Kell * (4 * cap * X) ^ Kell := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = Kell * 4 ^ Kell * 2 ^ (2 * Kell * d) * X ^ Kell := by
          rw [mul_assoc 4 cap, mul_pow, mul_pow, h4p]; ring
      _ ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E :=
          le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))))
            (hb_all (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by omega))
  have h3 : (cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap).cost O ≤
      3 * C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
    have hmem_le : ∀ σ : Perm (Fin d), (memGenP d uBGens σ).cost O ≤ Kmem * X ^ Kmem := fun σ =>
      (hKmem d uBGens σ).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [X]; omega) _))
    have hcb := cosetSubgroupBFSP_cost_le O gBGens (memGenP d uBGens) cap (Kmem * X ^ Kmem) Kr hKr hmem_le
    dsimp only at hcb
    have hca : Kr * (d + gBGens.length + 2) ^ Kr ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
      have harg : d + gBGens.length + 2 ≤ X := by dsimp only [X]; omega
      calc _ ≤ Kr * 1 ^ 0 * 2 ^ (0 * d) * X ^ Kr := by
            simpa using Nat.mul_le_mul_left Kr (Nat.pow_le_pow_left harg Kr)
        _ ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E :=
            le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))))
              (hb_all (by omega) (by omega) (by dsimp only [C0]; omega) (by omega))
    have hcb' : Kr * (d + max cap 1 * (d * d) + 2) ^ Kr ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
      have harg : d + max cap 1 * (d * d) + 2 ≤ 3 * cap * X ^ 2 := by
        rw [max_eq_left hcap1]
        have hdd : d * d ≤ X ^ 2 := by
          calc d * d ≤ X * X := Nat.mul_le_mul hd_X hd_X
            _ = X ^ 2 := by ring
        have hcap1' : 1 ≤ cap := hcap1
        have h1d : d + 2 ≤ cap * X ^ 2 := by
          calc d + 2 ≤ X + X := by linarith only [hd_X, hX2]
            _ = 2 * X := by ring
            _ ≤ X * X := Nat.mul_le_mul_right X hX2
            _ = X ^ 2 := by ring
            _ ≤ cap * X ^ 2 := Nat.le_mul_of_pos_left _ hcap1'
        have h2d : cap * (d * d) ≤ cap * X ^ 2 := Nat.mul_le_mul_left cap hdd
        set T := cap * X ^ 2
        calc d + cap * (d * d) + 2 = (d + 2) + cap * (d * d) := by ring
          _ ≤ T + T := Nat.add_le_add h1d h2d
          _ ≤ 3 * T := by omega
          _ = 3 * cap * X ^ 2 := by dsimp only [T]; rw [← mul_assoc]
      calc _ ≤ Kr * (3 * cap * X ^ 2) ^ Kr := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
        _ = Kr * 3 ^ Kr * 2 ^ (2 * Kr * d) * X ^ (2 * Kr) := by
            rw [mul_assoc 3 cap, mul_pow, mul_pow, h4p, ← pow_mul]; ring
        _ ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E :=
            le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))))
              (hb_all (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by omega))
    have hcc : max cap 1 * (2 * (d * d) * (max cap 1 * (Kmem * X ^ Kmem))) +
        max cap 1 * (d * d) * (max cap 1 * (Kmem * X ^ Kmem)) ≤
        C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
      rw [max_eq_left hcap1]
      have hdd : d * d ≤ X ^ 2 := by
        calc d * d ≤ X * X := Nat.mul_le_mul hd_X hd_X
          _ = X ^ 2 := by ring
      calc cap * (2 * (d * d) * (cap * (Kmem * X ^ Kmem))) + cap * (d * d) * (cap * (Kmem * X ^ Kmem))
          = Kmem * 3 * (d * d) * cap ^ 2 * X ^ Kmem := by ring
        _ ≤ Kmem * 3 * X ^ 2 * cap ^ 2 * X ^ Kmem :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdd))
        _ = Kmem * 3 ^ 1 * 2 ^ (4 * d) * X ^ (Kmem + 2) := by rw [h4p 2]; ring
        _ ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
            have hkm : Kmem ≤ C0 := by dsimp only [C0]; omega
            exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hkm)))
              (hb_all (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by omega))
    set T := C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E
    calc (cosetSubgroupBFSP d gBGens (memGenP d uBGens) cap).cost O
        ≤ T + T + T := hcb.trans (Nat.add_le_add (Nat.add_le_add hca hcb') hcc)
      _ = 3 * T := by omega
      _ = 3 * C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by dsimp only [T]; simp only [mul_assoc]
  have hgLen : gNonId.length ≤ cap :=
    (List.length_map _).trans_le ((List.length_filter_le _ _).trans (List.length_take_le _ _))
  have hc4 : (findSepIntP 0 (d * gNonId.length) fun c =>
      sepFromOneP f a (cap * M + 1) (composeSLPs (B.map (blockProdAtSLP n c₀))
        (hornerPtsSLP d (List.finRange d) c)) gNonId).cost O ≤
      C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
    have hM_hor : cap * M + 1 ≤ cap * X := by
      have hm1 : M + 1 ≤ X := by dsimp only [X]; omega
      calc cap * M + 1 ≤ cap * M + cap := Nat.add_le_add_left hcap1 _
        _ = cap * (M + 1) := by ring
        _ ≤ cap * X := Nat.mul_le_mul_left cap hm1
    have hbase := hKhc f a B c₀ gNonId (cap * M + 1) cap X hX2 hn_X ha_X hc₀_lo hc₀_hi hdn hBlen
      hcap1 hcap_sz hgLen hM_hor
    calc _ ≤ Khc * cap ^ Khc * X ^ Khc := hbase
      _ = Khc * 1 ^ 0 * 2 ^ (2 * Khc * d) * X ^ Khc := by rw [h4p Khc]; ring
      _ ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E :=
          le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [C0]; omega))))
            (hb_all (by omega) (by dsimp only [C0]; omega) (by dsimp only [C0]; omega) (by omega))
  have hc1_spec := findSepIntP_run_bounds O 0 (d * gNonId.length)
    (fun c => sepFromOneP f a (cap * M + 1)
      (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c)) gNonId)
  set c₁ := (findSepIntP 0 (d * gNonId.length) _).run O
  have hc1_bit : bitLen c₁ ≤ 5 * X := by
    have h1c := hc1_spec.1; have h2c := hc1_spec.2
    have hle : c₁.natAbs ≤ X * cap := by
      have : (d * gNonId.length : ℕ) ≤ X * cap := Nat.mul_le_mul hd_X hgLen
      omega
    have hlt : c₁.natAbs < 2 ^ (4 * X) := by
      have hX_pow : X < 2 ^ X := Nat.lt_pow_self (a := 2) (by omega)
      have hcap_pow : cap < 2 ^ Nat.size cap := Nat.size_le.1 le_rfl
      calc c₁.natAbs ≤ X * cap := hle
        _ < 2 ^ X * 2 ^ Nat.size cap := Nat.mul_lt_mul'' hX_pow hcap_pow
        _ = 2 ^ (X + Nat.size cap) := (pow_add 2 X _).symm
        _ ≤ 2 ^ (4 * X) := Nat.pow_le_pow_right (by omega) (by linarith only [hcap_sz])
    unfold bitLen; have := Nat.size_le.2 hlt; omega
  have hc5 : (symmetrizeSLPP f a M (composeSLPs (B.map (blockProdAtSLP n c₀))
      (hornerPtsSLP d (List.finRange d) c₁)) ts_UK ts_GU).cost O ≤
      C0 * 44 ^ C0 * 2 ^ (E * d) * X ^ E := by
    have hzm : (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c₁)).size +
        (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c₁)).deg ≤ 40 * X ^ 2 :=
      hornerCompose_measure_le B c₀ c₁ hX2 hn_X hc₀_lo hc₀_hi hdn hBlen hc1_bit
    have hzwf : (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c₁)).WellFormed := by
      refine composeSLPs_wellFormed (fun y hy => ?_) (hornerPtsSLP_spec.{0} (List.finRange d) c₁).1
      obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy; exact (blockProdAtSLP_spec.{0} n c₀ b).1
    have hts1 : ts_UK.length ≤ cap := by
      dsimp only [ts_UK]; rw [List.length_map]; exact List.length_take_le _ _
    have hts2 : ts_GU.length ≤ cap := by
      dsimp only [ts_GU]; rw [List.length_map]; exact List.length_take_le _ _
    have harg : M + (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c₁)).size +
        (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c₁)).deg +
        ts_UK.length + ts_GU.length + inSize f a + 2 ≤ 44 * cap * X ^ 2 := by
      have hmx : M + inSize f a + 2 ≤ X := by dsimp only [X]; omega
      have h1a : M + inSize f a + 2 ≤ cap * X ^ 2 := by
        calc M + inSize f a + 2 ≤ X := hmx
          _ ≤ X * X := Nat.le_mul_self X
          _ = X ^ 2 := by ring
          _ ≤ cap * X ^ 2 := Nat.le_mul_of_pos_left _ hcap1
      have h2a : ts_UK.length + ts_GU.length ≤ 2 * (cap * X ^ 2) := by
        have hX_sq : 1 ≤ X ^ 2 := by nlinarith only [hX2]
        calc ts_UK.length + ts_GU.length ≤ cap + cap := Nat.add_le_add hts1 hts2
          _ = 2 * (cap * 1) := by ring
          _ ≤ 2 * (cap * X ^ 2) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left cap hX_sq)
      have h3a : (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c₁)).size +
          (composeSLPs (B.map (blockProdAtSLP n c₀)) (hornerPtsSLP d (List.finRange d) c₁)).deg ≤
          40 * (cap * X ^ 2) := by
        calc _ ≤ 40 * X ^ 2 := hzm
          _ ≤ cap * (40 * X ^ 2) := Nat.le_mul_of_pos_left _ hcap1
          _ = 40 * (cap * X ^ 2) := by ring
      have h44 : 44 * cap * X ^ 2 = 44 * (cap * X ^ 2) := by ring
      rw [h44]; linarith only [h1a, h2a, h3a]
    calc _ ≤ Ksym * (44 * cap * X ^ 2) ^ Ksym :=
          (hKsym f a M _ hzwf ts_UK ts_GU).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _))
      _ = Ksym * 44 ^ Ksym * 2 ^ (2 * Ksym * d) * X ^ (2 * Ksym) := by
          rw [mul_assoc 44 cap, mul_pow, mul_pow, h4p, ← pow_mul]; ring
      _ ≤ C0 * 44 ^ C0 * 2 ^ (E * d) * X ^ E := by
          have h1 : Ksym ≤ C0 := by dsimp only [C0]; omega
          have h2 : 44 ^ Ksym ≤ 44 ^ C0 := Nat.pow_le_pow_right (by omega) h1
          have h3 : 2 ^ (2 * Ksym * d) ≤ 2 ^ (E * d) :=
            Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d (by dsimp only [E, C0]; omega))
          have h4 : X ^ (2 * Ksym) ≤ X ^ E := Nat.pow_le_pow_right hX1 (by dsimp only [E, C0]; omega)
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
  have hc5' : (symmetrizeSLPP f a M _ ts_UK ts_GU).cost O ≤ C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E :=
    hc5.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))))
  refine le_trans (Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add hc4 hc5')))) ?_
  set T := C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E
  have hle_M : 7 * C0 * 100 ^ C0 ≤ M_coef := by
    dsimp only [M_coef]
    calc 7 * C0 * 100 ^ C0 = 7 * (C0 * 100 ^ C0) := by rw [mul_assoc]
      _ ≤ 20 * (C0 * 100 ^ C0) := Nat.mul_le_mul_right _ (by omega)
      _ = 20 * C0 * 100 ^ C0 := by rw [← mul_assoc]
  have hsum7 : T + (T + (3 * C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E + (T + T))) ≤
      7 * C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by
    have h3T : 3 * C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E = 3 * T := by
      dsimp only [T]; simp only [mul_assoc]
    rw [h3T]
    refine le_of_eq ?_
    calc T + (T + (3 * T + (T + T))) = 7 * T := by omega
      _ = 7 * C0 * 100 ^ C0 * 2 ^ (E * d) * X ^ E := by dsimp only [T]; simp only [mul_assoc]
  exact hsum7.trans (Nat.mul_le_mul (Nat.mul_le_mul (hle_M.trans (le_max_left _ _))
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d (le_max_right _ _))))
    (Nat.pow_le_pow_right hX1 (le_max_right _ _)))

/-- Correctness of `constructInvPrimLeafP` for any primitive block action `G_B` where either
`G_B` is not a giant (bounded by `hPS`), or `G_B` is a giant with `[G_B : U_B] = d` (`d ≥ 5`). -/
theorem constructInvPrimLeafP_spec {O : GOracle} (hO : Level0Spec O) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M : ℕ} {pts : List (Fin f.natDegree)} {B : List (List (Fin f.natDegree))}
    (hd : 2 ≤ B.length) {gGens uGens : List (Perm (Fin f.natDegree))}
    (hB : IsPtsBlockSystem pts B (genGroup gGens))
    (hGpts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    (hGG : genGroup gGens ≤ GalLab f ℓ) (hUG : genGroup uGens ≤ genGroup gGens)
    (hUidx : (genGroup uGens).relIndex (GalLab f ℓ) ≤ M)
    (hK_le_U : ∀ g ∈ genGroup gGens, blockPermOf B g = 1 → g ∈ genGroup uGens)
    {gBGens uBGens : List (Perm (Fin B.length))}
    (hPrim : MulAction.IsPreprimitive (genGroup gBGens) (Fin B.length))
    (hBG : genGroup gBGens = (⊤ : Subgroup (genGroup gGens)).map (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts))
    (hBU : genGroup uBGens = ((genGroup uGens).subgroupOf (genGroup gGens)).map (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts))
    (hGiantIdx : alternatingGroup (Fin B.length) ≤ genGroup gBGens →
      (genGroup uBGens).relIndex (genGroup gBGens) = B.length) :
    let z := (constructInvPrimLeafP f a M B gGens gBGens uBGens).run O
    let n := f.natDegree
    let d := B.length
    z.WellFormed ∧
    z.VarsIn pts ∧
    z.ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) ∧
    z.gates.length ≤ 40 * (4 ^ d) * d * (n + 2) ∧
    z.deg ≤ 40 * (4 ^ d) * d * (n + 2) ∧
    (∀ g ∈ genGroup gGens, slpVal ℓ (z.relabel g) = slpVal ℓ z ↔ g ∈ genGroup uGens) := by
  classical
  intro z n d
  set G := genGroup gGens
  set U := genGroup uGens
  set G_B := genGroup gBGens
  set U_B := genGroup uBGens
  let φ := induceOnPtsBlocksHom pts B G hB hGpts
  have hmem_U_iff : ∀ g ∈ G, g ∈ U ↔ blockPermOf B g ∈ U_B := by
    intro g hgG; constructor
    · intro hu; rw [hBU]; exact ⟨⟨g, hgG⟩, Subgroup.mem_subgroupOf.2 hu, rfl⟩
    · intro hbu; rw [hBU] at hbu
      obtain ⟨⟨u, huG⟩, huU, hueq⟩ := hbu
      have hker : blockPermOf B (u⁻¹ * g) = 1 := by
        have h1 : φ (⟨u, huG⟩⁻¹ * ⟨g, hgG⟩) = (φ ⟨u, huG⟩)⁻¹ * φ ⟨g, hgG⟩ := (map_mul φ _ _).trans (by rw [map_inv])
        change blockPermOf B (u⁻¹ * g) = (blockPermOf B u)⁻¹ * blockPermOf B g at h1
        change blockPermOf B u = blockPermOf B g at hueq
        rw [h1, hueq, inv_mul_cancel]
      have huk := hK_le_U (u⁻¹ * g) (G.mul_mem (G.inv_mem huG) hgG) hker
      have heq : g = u * (u⁻¹ * g) := by group
      rw [heq]; exact U.mul_mem huU huk
  have hc₀_spec := sepBlockProdsP_spec hO hg (M := M) hB hGpts hGG hUG hUidx
  set c₀ := (sepBlockProdsP f a (d * d * M + d) B).run O
  have hc₀_bit : bitLen c₀ ≤ 4 * n + 2 := by
    have hc0_nat : c₀.natAbs ≤ n ^ 3 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc₀_spec.1, Nat.cast_pow]; exact hc₀_spec.2.1
    have hlt : c₀.natAbs < 2 ^ (3 * n + 1) := by
      have hn1 : 1 ≤ n := by
        have hbn : ∀ b ∈ B, b.length ≤ n := fun b hb =>
          (hB.2.1 b hb).2.1.length_le_card.trans (by simp [n])
        have : 1 ≤ B[0].length := List.length_pos_of_ne_nil (hB.2.1 _ (List.getElem_mem _)).1
        exact this.trans (hbn _ (List.getElem_mem _))
      calc c₀.natAbs ≤ n ^ 3 := hc0_nat
        _ < (2 ^ n) ^ 3 := Nat.pow_lt_pow_left (Nat.lt_pow_self (a := 2) (by omega)) (by omega)
        _ = 2 ^ (3 * n) := by rw [← pow_mul]; ring_nf
        _ < 2 ^ (3 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    unfold bitLen; have := Nat.size_le.2 hlt; omega
  have hord_eq : (groupOrderP d gBGens).run O = Nat.card ↥G_B := by
    rw [run_groupOrderP]
  dsimp only [z, constructInvPrimLeafP]
  rw [Prog.run_bind, Prog.run_bind]
  rw [hord_eq]
  by_cases hgiant : 5 ≤ d ∧ d.factorial ≤ 2 * Nat.card ↥G_B
  · rw [dite_eq_left hgiant]
    have hAG : alternatingGroup (Fin d) ≤ G_B :=
      (isGiant_iff_card_ge hd G_B).2 hgiant.2
    have hUB_idx : U_B.relIndex G_B = d := hGiantIdx hAG
    have hUB_le_GB : U_B ≤ G_B := by
      rw [hBU, hBG]
      exact Subgroup.map_mono le_top
    cases hfind : (List.finRange d).find? fun x => uBGens.all fun u => u x == x with
    | some x₀ =>
      simp only [Prog.run_pure']
      have hfix_gens : ∀ u ∈ uBGens, u x₀ = x₀ := by
        have h1 := List.find?_some hfind
        rw [List.all_eq_true] at h1
        intro u hu; simpa [beq_iff_eq] using h1 u hu
      have hUB_le_stab : U_B ≤ permPointStab d x₀ ⊓ G_B := fun u hu => by
        refine ⟨?_, hUB_le_GB hu⟩
        change u x₀ = x₀
        unfold U_B genGroup at hu
        induction hu using Subgroup.closure_induction with
        | mem z hz => exact hfix_gens z hz
        | one => rfl
        | mul a b _ _ iha ihb => rw [Perm.mul_apply, ihb, iha]
        | inv a _ iha => exact a.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply, iha])
      have hstab_idx : (permPointStab d x₀ ⊓ G_B).relIndex G_B = d := by
        let S := (permPointStab d x₀ ⊓ G_B).subgroupOf G_B
        let f : G_B ⧸ S → Fin d := Quotient.lift (fun g : G_B => g.1 x₀) fun g₁ g₂ hr => by
          have h1 : (g₁.1⁻¹ * g₂.1) x₀ = x₀ := (QuotientGroup.leftRel_apply.1 hr).1
          have h2 : g₂.1 x₀ = g₁.1 x₀ := calc
            g₂.1 x₀ = (g₁.1 * (g₁.1⁻¹ * g₂.1)) x₀ := by simp
            _ = g₁.1 ((g₁.1⁻¹ * g₂.1) x₀) := Perm.mul_apply _ _ _
            _ = g₁.1 x₀ := congrArg g₁.1 h1
          exact h2.symm
        have hbij : Function.Bijective f := by
          refine ⟨fun q₁ q₂ heq => ?_, fun y => ?_⟩
          · induction q₁ using Quotient.inductionOn' with | _ g₁ =>
            induction q₂ using Quotient.inductionOn' with | _ g₂ =>
            apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
            refine ⟨?_, (g₁⁻¹ * g₂).2⟩
            change (g₁.1⁻¹ * g₂.1) x₀ = x₀; rw [Perm.mul_apply]
            exact g₁.1.injective (by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]; exact heq.symm)
          · obtain ⟨g, hgA, hgx⟩ := alt_trans_pair (by omega : 3 ≤ d) x₀ y
            exact ⟨QuotientGroup.mk ⟨g, hAG hgA⟩, hgx⟩
        exact (Nat.card_congr (Equiv.ofBijective f hbij)).trans (by rw [Nat.card_fin])
      have hUB_eq_stab : U_B = permPointStab d x₀ ⊓ G_B := by
        have hcard_eq : Nat.card ↥(permPointStab d x₀ ⊓ G_B) = Nat.card ↥U_B := by
          have h1 := Subgroup.index_mul_card ((permPointStab d x₀ ⊓ G_B).subgroupOf G_B)
          have h2 := Subgroup.index_mul_card (U_B.subgroupOf G_B)
          have hc1 : Nat.card ↥((permPointStab d x₀ ⊓ G_B).subgroupOf G_B) = Nat.card ↥(permPointStab d x₀ ⊓ G_B) :=
            Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, x.2.2⟩, x.2⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
          have hc2 : Nat.card ↥(U_B.subgroupOf G_B) = Nat.card ↥U_B :=
            Nat.card_congr ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, hUB_le_GB x.2⟩, x.2⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, _⟩ => rfl⟩
          change (permPointStab d x₀ ⊓ G_B).relIndex G_B * _ = _ at h1
          change U_B.relIndex G_B * _ = _ at h2
          rw [hc1, hstab_idx] at h1
          rw [hc2, hUB_idx] at h2
          exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < d) (h1.trans h2.symm)
        exact Subgroup.eq_of_le_of_card_ge hUB_le_stab hcard_eq.le
      set b0 := B[x₀.1]'x₀.isLt
      have hb0_mem : b0 ∈ B := List.getElem_mem x₀.isLt
      have hb0_len : b0.length ≤ n := (hB.2.1 b0 hb0_mem).2.1.length_le_card.trans (by simp [n])
      simp only [List.getElem_map]
      have hsp := blockProdAtSLP_spec.{0} n c₀ b0
      have hcb_lo : bitLen c₀ ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := hc₀_bit.trans (by omega)
      have h1_lo : bitLen (1 : ℤ) ≤ 10 * n + 4 * Nat.size (M + 2) + 20 := by
        have : bitLen (1 : ℤ) ≤ 2 := by simp [bitLen]
        omega
      change (blockProdAtSLP n c₀ b0).WellFormed ∧
        (blockProdAtSLP n c₀ b0).VarsIn pts ∧
        (blockProdAtSLP n c₀ b0).ConstBitsLe (10 * n + 4 * Nat.size (M + 2) + 20) ∧
        (blockProdAtSLP n c₀ b0).gates.length ≤ 40 * (4 ^ d) * d * (n + 2) ∧
        (blockProdAtSLP n c₀ b0).deg ≤ 40 * (4 ^ d) * d * (n + 2) ∧
        (∀ g ∈ G, slpVal ℓ ((blockProdAtSLP n c₀ b0).relabel g) = slpVal ℓ (blockProdAtSLP n c₀ b0) ↔ g ∈ U)
      refine ⟨hsp.1, SLP.varsIn_mono (fun x hx => (hB.2.1 b0 hb0_mem).2.2 x hx) (blockProdAtSLP_varsIn c₀ b0),
        blockProdAtSLP_constBitsLe hcb_lo h1_lo b0, ?_, ?_, ?_⟩
      · have hpow : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
        have hlen : (blockProdAtSLP n c₀ b0).gates.length ≤ 3 * n + 2 := by omega
        have hmul1 : 3 * n + 2 ≤ 40 * 1 * d * (n + 2) := by nlinarith only [hd]
        calc (blockProdAtSLP n c₀ b0).gates.length
            ≤ 3 * n + 2 := hlen
          _ ≤ 40 * 1 * d * (n + 2) := hmul1
          _ ≤ 40 * 4 ^ d * d * (n + 2) := by gcongr
      · have hpow : 1 ≤ 4 ^ d := Nat.one_le_pow d 4 (by omega)
        have hdeg : (blockProdAtSLP n c₀ b0).deg ≤ 2 * n + 1 := by omega
        have hmul1 : 2 * n + 1 ≤ 40 * 1 * d * (n + 2) := by nlinarith only [hd]
        calc (blockProdAtSLP n c₀ b0).deg
            ≤ 2 * n + 1 := hdeg
          _ ≤ 40 * 1 * d * (n + 2) := hmul1
          _ ≤ 40 * 4 ^ d * d * (n + 2) := by gcongr
      · intro g hgG
        have hrel := slpVal_relabel_blockProdAtSLP_pts ℓ hB hGpts c₀ hgG x₀
        change slpVal ℓ ((blockProdAtSLP n c₀ B[x₀]).relabel g) = slpVal ℓ (blockProdAtSLP n c₀ B[x₀]) ↔ g ∈ U
        rw [hrel]
        constructor
        · intro heq
          have hfix : blockPermOf B g x₀ = x₀ := hc₀_spec.2.2 heq
          rw [hmem_U_iff g hgG, hUB_eq_stab]
          exact ⟨hfix, by change blockPermOf B g ∈ G_B; rw [hBG]; exact ⟨⟨g, hgG⟩, Subgroup.mem_top _, rfl⟩⟩
        · intro hu
          have hbu : blockPermOf B g ∈ U_B := (hmem_U_iff g hgG).1 hu
          rw [hUB_eq_stab] at hbu
          have hfix : blockPermOf B g x₀ = x₀ := hbu.1
          exact congrArg (fun idx : Fin B.length => slpVal ℓ (blockProdAtSLP n c₀ B[idx])) hfix
    | none =>
      have hd6 : d = 6 := by
        by_contra hne6
        obtain ⟨x₀, hx₀⟩ := giant_index_m_sub_classified hgiant.1 hne6 hAG hUB_le_GB hUB_idx
        have hnone := List.find?_eq_none.1 hfind x₀ (List.mem_finRange x₀)
        simp only [List.all_eq_true, beq_iff_eq, not_forall] at hnone
        push Not at hnone
        obtain ⟨u, hu_mem, hu_ne⟩ := hnone
        have hu_in : u ∈ U_B := mem_genGroup_of_mem hu_mem
        rw [hx₀] at hu_in
        exact hu_ne hu_in.2
      have hcard6 : Nat.card ↥G_B ≤ 4 ^ d := by
        have htop : Nat.card ↥G_B ≤ Nat.card (Perm (Fin d)) := by
          have := Subgroup.card_le_of_le (show G_B ≤ ⊤ from le_top)
          rwa [Subgroup.card_top] at this
        have hperm : Nat.card (Perm (Fin d)) = d.factorial := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
        rw [hperm, hd6] at htop
        rw [hd6]
        exact htop.trans (by norm_num)
      exact constructInvNonGiantLeafP_spec hO hg hd hB hGpts hGG hUG hUidx hK_le_U hBG hBU hcard6
        hc₀_spec.1 hc₀_spec.2.1 hc₀_spec.2.2
  · rw [dite_eq_right hgiant]
    have hcard_ng : Nat.card ↥G_B ≤ 4 ^ d := by
      by_cases hd5 : 5 ≤ d
      · have hng : ¬ IsGiant G_B := by rw [isGiant_iff_card_ge hd G_B]; intro hle; exact hgiant ⟨hd5, hle⟩
        exact (hPS (Fin d) G_B (by rw [Fintype.card_fin]; omega) hPrim hng).le.trans (by simp)
      · have htop : Nat.card ↥G_B ≤ d.factorial := by
          have h1 : Nat.card ↥G_B ≤ Nat.card (Perm (Fin d)) := by
            have := Subgroup.card_le_of_le (show G_B ≤ ⊤ from le_top)
            rwa [Subgroup.card_top] at this
          have hperm : Nat.card (Perm (Fin d)) = d.factorial := by
            rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
          exact h1.trans_eq hperm
        have h4d : d = 2 ∨ d = 3 ∨ d = 4 := by omega
        have hf : d.factorial ≤ 4 ^ d := by
          rcases h4d with h | h | h <;> rw [h] <;> norm_num
        exact htop.trans hf
    exact constructInvNonGiantLeafP_spec hO hg hd hB hGpts hGG hUG hUidx hK_le_U hBG hBU hcard_ng
      hc₀_spec.1 hc₀_spec.2.1 hc₀_spec.2.2

/-- Cost bound for `constructInvPrimLeafP`. -/
theorem cost_constructInvPrimLeafP {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ)
      (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree)))
      (gBGens uBGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      (constructInvPrimLeafP f a M B gGens gBGens uBGens).cost O ≤
        K * 2 ^ (K * B.length) *
          (M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2) ^ K := by
  obtain ⟨Ksep, hKsep⟩ := cost_sepBlockProdsP hO hA
  obtain ⟨Kord, hKord⟩ := cost_groupOrderP hO
  obtain ⟨Kng, hKng⟩ := cost_constructInvNonGiantLeafP hO hA
  let C : ℕ := max (Ksep * 4 ^ Ksep + Kord + Kng) (max (3 * Ksep) (max Kord Kng))
  refine ⟨C, fun f a M B gGens gBGens uBGens hBlen hdn => ?_⟩
  let n := f.natDegree; let d := B.length
  let X := M + gGens.length + gBGens.length + uBGens.length + inSize f a + 2
  have hX2 : 2 ≤ X := by omega
  have hX1 : 1 ≤ X := by omega
  have hd_X : d ≤ X := hdn.trans ((natDegree_le_inSize f a).trans (by omega))
  have hd_in : d ≤ inSize f a := hdn.trans (natDegree_le_inSize f a)
  have hc₀_bnds := findSepIntP_run_bounds O 0 (n ^ 3)
    (fun c => sepDistinctSLPsP f a (d * d * M + d) (B.map (blockProdAtSLP n c)))
  set c₀ := (sepBlockProdsP f a (d * d * M + d) B).run O
  have hc₀_lo : 0 ≤ c₀ := by simpa [c₀, sepBlockProdsP] using hc₀_bnds.1
  have hc₀_hi : c₀ ≤ (n ^ 3 : ℤ) := by simpa [c₀, sepBlockProdsP] using hc₀_bnds.2
  have hpow2 : 1 ≤ 2 ^ (C * d) := Nat.one_le_pow _ _ (by omega)
  have hC_3Ks : 3 * Ksep ≤ C := by dsimp only [C]; omega
  have hC_Ko : Kord ≤ C := by dsimp only [C]; omega
  have hC_Kng : Kng ≤ C := by dsimp only [C]; omega
  have hc1 : (sepBlockProdsP f a (d * d * M + d) B).cost O ≤ (Ksep * 4 ^ Ksep) * 2 ^ (C * d) * X ^ C := by
    have harg : d * d * M + d + d + inSize f a + 2 ≤ 4 * X ^ 3 := by
      have h1 : d * d * M ≤ X * X * X := Nat.mul_le_mul (Nat.mul_le_mul hd_X hd_X) (by omega)
      have h2 : X ≤ X ^ 3 := le_self_pow₀ hX1 (by omega)
      have : X * X * X = X ^ 3 := by ring
      omega
    calc _ ≤ Ksep * (d * d * M + d + d + inSize f a + 2) ^ Ksep := hKsep f a _ B hBlen
      _ ≤ Ksep * (4 * X ^ 3) ^ Ksep := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg _)
      _ = (Ksep * 4 ^ Ksep) * 1 * X ^ (3 * Ksep) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ (Ksep * 4 ^ Ksep) * 2 ^ (C * d) * X ^ C :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2) (Nat.pow_le_pow_right hX1 hC_3Ks)
  have hc2 : (groupOrderP d gBGens).cost O ≤ Kord * 2 ^ (C * d) * X ^ C := by
    calc _ ≤ Kord * (d + gBGens.length + 2) ^ Kord := hKord d gBGens
      _ ≤ Kord * 1 * X ^ Kord := by
          simpa using Nat.mul_le_mul_left Kord (Nat.pow_le_pow_left (by dsimp only [X]; omega) Kord)
      _ ≤ Kord * 2 ^ (C * d) * X ^ C :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2) (Nat.pow_le_pow_right hX1 hC_Ko)
  have hc3 : (constructInvNonGiantLeafP f a M B gGens gBGens uBGens c₀).cost O ≤
      Kng * 2 ^ (C * d) * X ^ C :=
    (hKng f a M B gGens gBGens uBGens c₀ hBlen hdn hc₀_lo hc₀_hi).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right d hC_Kng)))
        (Nat.pow_le_pow_right hX1 hC_Kng))
  dsimp only [constructInvPrimLeafP]
  rw [Prog.cost_bind, Prog.cost_bind]
  refine le_trans (Nat.add_le_add hc1 (Nat.add_le_add hc2 (?_ : _ ≤ Kng * 2 ^ (C * d) * X ^ C))) ?_
  · split_ifs
    · cases (List.finRange d).find? fun x => uBGens.all fun u => u x == x with
      | none => exact hc3
      | some _ => dsimp only; rw [Prog.cost_pure']; exact Nat.zero_le _
    · exact hc3
  · set T := 2 ^ (C * d) * X ^ C
    rw [mul_assoc (Ksep * 4 ^ Ksep), mul_assoc Kord, mul_assoc Kng, mul_assoc C]
    change (Ksep * 4 ^ Ksep) * T + (Kord * T + Kng * T) ≤ C * T
    have hC_sum : Ksep * 4 ^ Ksep + (Kord + Kng) ≤ C := by dsimp only [C]; omega
    calc (Ksep * 4 ^ Ksep) * T + (Kord * T + Kng * T)
        = (Ksep * 4 ^ Ksep + (Kord + Kng)) * T := by ring
      _ ≤ C * T := Nat.mul_le_mul_right T hC_sum


end LeafBuilders

end GaloisGroups.E2E.Primitive

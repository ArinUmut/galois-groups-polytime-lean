import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupCore
import GaloisGroups.E2E.Primitive.Omega2fSLP.O6Minus

set_option autoImplicit false

/-!
# Product-Action Projective Symplectic `PSp_{2m₀}(q)` Outer Invariants (`PhaseB_PA_Classical.PSpInv`)

Tier 0 outer-quotient invariants for `PA` components with socle `PSp_{2m₀}(q)` (`2m₀ ≥ 10`):
1. `paPSpCaseQ2InvP`: `q = 2` (`PΓSp = PSp` on `PG`, `Case (Q)` 4-blocks, `qBlocks` vs `nonBlocks`).
2. `paPSpEvenCrossInvP`: `q = 2^f ≥ 4` even (`PGSp = PSp`, `Out = C_f`), reusing `SetupCore` & `PolyTools`.
3. `paPSpOddTrilinInvP`: odd `q` (`PGSp / PSp = C_2`), building `J_+ - J_-` via
   `PolyTools.{ordered3LinearSumSLP,multilinearSepFamilyP}`, `OuterShared.composeSLPs`, and
   `Omega2fSLP.symplectic_triple_similitude_cube`.
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open scoped LinearAlgebra.Projectivization

section ComputableDefs

/-- Convert raw 3-tuples `col3 : List (Fin 3 → ℕ)` into deduplicated tuples on `Fin n`. -/
def col3ToFinTuples (n : ℕ) (col3 : List (Fin 3 → ℕ)) : List (Fin 3 → Fin n) :=
  dedupFirst <| col3.filterMap fun u => if h : ∀ j : Fin 3, u j < n then some (fun j => ⟨u j, h j⟩) else none

/-- Assemble the weighted ordered-3-tuple trilinear sum via `ordered3LinearSumSLP` and `composeSLPs`. -/
def buildTrilinSLP {n : ℕ} (pts : List (SLP n)) (ws : List (ℤ × (Fin 3 → Fin n))) (S : List (Fin 3 → Fin n)) : SLP n :=
  let triples := S.map fun u => (u 0, u 1, u 2)
  let terms := ws.map fun p => ordered3LinearSumSLP n (p.2 0, p.2 1, p.2 2) triples
  let linExpr : SExpr ws.length := SExpr.sumE ((List.finRange ws.length).map fun i => SExpr.mul (.const ((ws.map Prod.fst).getD i.1 0)) (.var i))
  OuterShared.composeSLPs pts (OuterShared.composeSLPs terms linExpr.toSLP)

/-- Difference `P - Q` of two `SLP n`s in a shared DAG via `OuterShared.composeSLPs`. -/
def subSLPPair {n : ℕ} (P Q : SLP n) : SLP n :=
  OuterShared.composeSLPs [P, Q] (SExpr.sub (.var (0 : Fin 2)) (.var (1 : Fin 2))).toSLP

/-- **`PSp_{2m₀}(2)` (`q = 2`) invariant builder (`paPSpCaseQ2InvP`)**. -/
def paPSpCaseQ2InvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (pts : List (SLP f.natDegree)) (qBlocks nonBlocks : List (Fin 4 → ℕ)) : GProg (Option (SLP f.natDegree)) := do
  let S := col4ToFinTuples f.natDegree qBlocks; let T := col4ToFinTuples f.natDegree nonBlocks; let ptsSz := (pts.map SLP.size).sum
  stepsLinP (qBlocks.length * (qBlocks.length + 1) + nonBlocks.length * (nonBlocks.length + 1) + S.length + T.length + ptsSz + 1)
  if S.isEmpty then pure (some ⟨[.const 1]⟩)
  else if T.isEmpty || !(listSetNe S T) then paCrossRatioInvP f a pts qBlocks
  else match ← multilinearSepFamilyP f a 4 3 [(S, T), (S, [])] with
    | none => pure none
    | some ws => do
      let ws' := ws.take [(S, T), (S, [])].length
      stepsLinP (ws'.length * (S.length + T.length + 1) + ptsSz + 1)
      pure (some (subSLPPair (buildCrossRatioSLP pts ws' S) (buildCrossRatioSLP pts ws' T)))

/-- **Even-`q` `PSp_{2m₀}(2^f)` cross-ratio invariant (`paPSpEvenCrossInvP`)**. -/
def paPSpEvenCrossInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (pts : List (SLP f.natDegree)) (col4 : List (Fin 4 → ℕ)) (frobConjCol4 : List (List (Fin 4 → ℕ))) : GProg (Option (SLP f.natDegree)) := do
  if frobConjCol4.isEmpty then paCrossRatioInvP f a pts col4
  else
    let S := col4ToFinTuples f.natDegree col4; let Ts := frobConjCol4.map (col4ToFinTuples f.natDegree); let ptsSz := (pts.map SLP.size).sum
    stepsLinP (col4.length * (col4.length + 1) + (Ts.map List.length).sum + S.length * 30 + ptsSz + 1)
    if S.isEmpty then pure none
    else
      let pairs := crossRatioSepPairs S ++ Ts.filterMap fun T => if listSetNe S T then some (S, T) else none
      match ← multilinearSepFamilyP f a 4 (Ts.length + 26) pairs with
      | none => pure none
      | some ws => do
        let ws' := ws.take pairs.length; stepsLinP (ws'.length * (S.length + 1) + ptsSz + 1); pure (some (buildCrossRatioSLP pts ws' S))

/-- **Odd-`q` `PSp_{2m₀}(q)` trilinear `PGSp / PSp` separator (`paPSpOddTrilinInvP`)**. -/
def paPSpOddTrilinInvP (f : ℤ[X]) (a : List (ℚ × ℚ)) (pts : List (SLP f.natDegree)) (tPlus tMinus : List (Fin 3 → ℕ)) : GProg (Option (SLP f.natDegree)) := do
  let SPlus := col3ToFinTuples f.natDegree tPlus; let SMinus := col3ToFinTuples f.natDegree tMinus; let ptsSz := (pts.map SLP.size).sum
  stepsLinP (tPlus.length * (tPlus.length + 1) + tMinus.length * (tMinus.length + 1) + SPlus.length + SMinus.length + ptsSz + 1)
  if SPlus.isEmpty || SMinus.isEmpty || !(listSetNe SPlus SMinus) then pure none
  else match ← multilinearSepFamilyP f a 3 3 [(SPlus, SMinus), (SPlus, [])] with
    | none => pure none
    | some ws => do
      let ws' := ws.take [(SPlus, SMinus), (SPlus, [])].length
      stepsLinP (ws'.length * (SPlus.length + SMinus.length + 1) + ptsSz + 1)
      pure (some (subSLPPair (buildTrilinSLP pts ws' SPlus) (buildTrilinSLP pts ws' SMinus)))

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.col3ToFinTuples
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.buildTrilinSLP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.subSLPPair
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSpCaseQ2InvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSpEvenCrossInvP
#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.paPSpOddTrilinInvP

end ComputableDefs

noncomputable section Proofs

local macro "polyB_auto" : tactic =>
  `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)

section SymplecticAlgebra

/-- For `q = 2` (`K = GaloisField 2 1`), `Out(PSp(V, B)) = 1`: `PΓSp(V, B) = PSp(V, B)`. -/
theorem PGammaSp_eq_PSp_of_q2 (V : Type*) [AddCommGroup V] [Module (GaloisField 2 1) V] (B : LinearMap.BilinForm (GaloisField 2 1) V) :
    PGammaSp (GaloisField 2 1) V B = PSp (GaloisField 2 1) V B := by
  classical
  have : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 2 1) = 2 := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 1 one_ne_zero]; norm_num
  have hsubAut : Subsingleton (RingAut (GaloisField 2 1)) := (Nat.card_eq_one_iff_unique.1 (card_ringAut_galoisField 2 one_ne_zero)).1
  have hsubU : Subsingleton (GaloisField 2 1)ˣ := Fintype.card_le_one_iff_subsingleton.1 (by rw [Fintype.card_units, hcardK])
  refine le_antisymm ?_ (fun π ⟨g, ⟨L, hLiso, hLg⟩, h⟩ => ?_)
  · rintro π ⟨g, ⟨σ, c, hc, ha, hs, hb⟩, h⟩
    have hσ : σ = RingEquiv.refl (GaloisField 2 1) := @Subsingleton.elim _ hsubAut σ _
    have hc1 : c = 1 := congrArg Units.val (@Subsingleton.elim _ hsubU (Units.mk0 c hc) 1)
    subst hσ hc1
    let L : V ≃ₗ[GaloisField 2 1] V := { toFun := g, invFun := g.symm, map_add' := ha, map_smul' := (by intro a x; simpa using hs a x), left_inv := g.left_inv, right_inv := g.right_inv }
    exact ⟨g, ⟨L, (fun x y => by simpa [L] using hb x y), rfl⟩, h⟩
  · subst hLg; exact ⟨linearToPerm (GaloisField 2 1) V L, ⟨RingEquiv.refl _, 1, one_ne_zero, (fun x y => L.map_add x y), (fun a x => by change L (a • x) = a • L x; simp), (fun x y => by change B (L x) (L y) = 1 * B x y; rw [one_mul, hLiso x y])⟩, h⟩

/-- In characteristic `2`, every linear similitude of `B` projects into `PSp(V, B)` (`PGSp = PSp`). -/
theorem PGSp_eq_PSp_of_even {e : ℕ} (he : 1 ≤ e) (V : Type*) [AddCommGroup V] [Module (GaloisField 2 e) V]
    (B : LinearMap.BilinForm (GaloisField 2 e) V) {g : Perm V} (c : GaloisField 2 e) (hc : c ≠ 0)
    (ha : ∀ x y, g (x + y) = g x + g y) (hs : ∀ (a : GaloisField 2 e) x, g (a • x) = a • g x) (hb : ∀ x y, B (g x) (g y) = c * B x y) :
    ∃ s ∈ Sp (GaloisField 2 e) V B, ∀ (v : V) (_hv : v ≠ 0), ∃ (hv' : g v ≠ 0) (hs' : s v ≠ 0),
      Projectivization.mk (GaloisField 2 e) (g v) hv' = Projectivization.mk (GaloisField 2 e) (s v) hs' := by
  let K := GaloisField 2 e; have : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = 2 ^ e := by rw [← Nat.card_eq_fintype_card, GaloisField.card 2 e (by omega)]
  let d : K := c ^ (2 ^ (e - 1))
  have hd2 : d ^ 2 = c := by dsimp only [d]; rw [← pow_mul, ← pow_succ, show e - 1 + 1 = e by omega, ← hcardK]; exact FiniteField.pow_card c
  have hd0 : d ≠ 0 := fun h0 => hc (by rw [← hd2, h0]; norm_num)
  have hadd : ∀ x y, d⁻¹ • g (x + y) = d⁻¹ • g x + d⁻¹ • g y := fun x y => by simp only [ha, smul_add]
  have hsmul : ∀ (a : K) x, d⁻¹ • g (a • x) = a • (d⁻¹ • g x) := fun a x => by simp only [hs, smul_comm d⁻¹ a]
  have hli : ∀ v, g⁻¹ (d • (d⁻¹ • g v)) = v := fun v => by simp [smul_smul, hd0]
  have hri : ∀ v, d⁻¹ • g (g⁻¹ (d • v)) = v := fun v => by simp [smul_smul, hd0]
  let L : V ≃ₗ[K] V := { toFun := fun v => d⁻¹ • g v, invFun := fun v => g⁻¹ (d • v), map_add' := hadd, map_smul' := hsmul, left_inv := hli, right_inv := hri }
  have hLiso : ∀ x y, B (L x) (L y) = B x y := fun x y => by change B (d⁻¹ • g x) (d⁻¹ • g y) = B x y; rw [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hb, ← mul_assoc, ← mul_assoc, ← sq, inv_pow, hd2, inv_mul_cancel₀ hc, one_mul]
  refine ⟨L.toEquiv, ⟨L, hLiso, rfl⟩, fun v _ => ?_⟩
  have hgv : g v ≠ 0 := fun h0 => ‹v ≠ 0› (g.injective (h0.trans (by have hz := ha 0 0; rw [add_zero] at hz; exact (add_eq_left.1 hz.symm).symm)))
  have hsv : L.toEquiv v ≠ 0 := fun h0 => hgv ((smul_eq_zero.1 (by simpa [L] using h0)).resolve_left (inv_ne_zero hd0))
  exact ⟨hgv, hsv, (Projectivization.mk_eq_mk_iff K (g v) (L.toEquiv v) hgv hsv).2 ⟨Units.mk0 d hd0, by change d • (d⁻¹ • g v) = g v; simp [smul_smul, hd0]⟩⟩
private lemma finiteField_isSquare_mul_of_not_isSquare {K : Type*} [Field K] [Finite K] {a b : K} (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) : IsSquare (a * b) := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ); obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 a ha0)); obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 b hb0))
  have odd_of_nsq : ∀ {x : K} {k : ℤ} (_ : x ≠ 0), g ^ k = Units.mk0 x ‹x ≠ 0› → ¬ IsSquare x → k % 2 = 1 := by
    intro x k _ hk hns; by_contra he; have h2 : k = (k / 2) * 2 := by omega
    apply hns; refine ⟨((g ^ (k / 2) : Kˣ) : K), ?_⟩; have := congrArg Units.val hk; rw [h2, zpow_mul, zpow_two, Units.val_mul] at this; exact this.symm
  have hev : ka + kb = ((ka + kb) / 2) * 2 := by have := odd_of_nsq ha0 hka ha; have := odd_of_nsq hb0 hkb hb; omega
  set m := (ka + kb) / 2
  have ha1 : a = ((g ^ ka : Kˣ) : K) := by simpa using (congrArg Units.val hka).symm
  have hb1 : b = ((g ^ kb : Kˣ) : K) := by simpa using (congrArg Units.val hkb).symm
  exact ⟨((g ^ m : Kˣ) : K), by rw [ha1, hb1, ← Units.val_mul, ← zpow_add, hev, zpow_mul, zpow_two, Units.val_mul]⟩
/-- Symplectic triple product invariance (`IsSquare μ`) and `T_+ ↔ T_-` swap (`¬ IsSquare μ`) under `ΓSp(V, B)` over a finite field, via `Omega2fSLP.symplectic_triple_similitude_cube`. -/
theorem symplectic_trilin_similitude_spec {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (g : Perm V) (σ : K ≃+* K) (μ : K) (hμ : μ ≠ 0) (hb : ∀ x y, B (g x) (g y) = μ * σ (B x y))
    (v₁ v₂ v₃ : V) (c₁ c₂ c₃ : K) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    let trilin : V → V → V → K := fun u₁ u₂ u₃ => B u₁ u₂ * B u₂ u₃ * B u₃ u₁; let t := trilin v₁ v₂ v₃; let t' := trilin (c₁ • g v₁) (c₂ • g v₂) (c₃ • g v₃)
    t' = μ ^ 3 * (c₁ * c₂ * c₃) ^ 2 * σ t ∧ ((t' ≠ 0 ∧ IsSquare t') ↔ (t ≠ 0 ∧ ((IsSquare μ ∧ IsSquare t) ∨ (¬ IsSquare μ ∧ ¬ IsSquare t)))) := by
  intro trilin t t'
  have ht' : t' = μ ^ 3 * (c₁ * c₂ * c₃) ^ 2 * σ t := by dsimp only [t', trilin, t]; simp only [LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, hb, map_mul]; linear_combination Omega2fSLP.symplectic_triple_similitude_cube (σ (B v₁ v₂)) (σ (B v₂ v₃)) (σ (B v₃ v₁)) μ c₁ c₂ c₃
  have hs0 : μ * (c₁ * c₂ * c₃) ≠ 0 := mul_ne_zero hμ (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc₃)
  have hsq_mul : ∀ (a s : K), s ≠ 0 → (IsSquare (a * s ^ 2) ↔ IsSquare a) := fun a s hs => ⟨fun ⟨r, hr⟩ => ⟨r * s⁻¹, by calc a = (a * s ^ 2) * (s⁻¹) ^ 2 := by field_simp [hs]
        _ = (r * r) * (s⁻¹ * s⁻¹) := by rw [hr]; ring
        _ = _ := by ring⟩, fun ⟨r, hr⟩ => ⟨r * s, by rw [hr]; ring⟩⟩
  have hsq_σ : ∀ x : K, IsSquare (σ x) ↔ IsSquare x := fun x => ⟨fun ⟨r, hr⟩ => ⟨σ.symm r, σ.injective (by simp [map_mul, hr])⟩, fun ⟨r, hr⟩ => ⟨σ r, by rw [hr, map_mul]⟩⟩
  have hne_iff : μ * (μ * (c₁ * c₂ * c₃)) ^ 2 * σ t ≠ 0 ↔ t ≠ 0 := by simp [hμ, hs0, σ.map_eq_zero_iff]
  refine ⟨ht', ?_⟩; rw [ht', show μ ^ 3 * (c₁ * c₂ * c₃) ^ 2 * σ t = μ * (μ * (c₁ * c₂ * c₃)) ^ 2 * σ t by ring]; constructor
  · rintro ⟨hne, hsq⟩; have ht0 : t ≠ 0 := hne_iff.1 hne; have hsq' : IsSquare (μ * σ t) := by rwa [mul_assoc, mul_comm ((μ * (c₁ * c₂ * c₃)) ^ 2) (σ t), ← mul_assoc, hsq_mul _ _ hs0] at hsq
    refine ⟨ht0, ?_⟩
    by_cases hμs : IsSquare μ
    · left; refine ⟨hμs, (hsq_σ t).1 ?_⟩; obtain ⟨r, hr⟩ := hμs; have hr0 : r ≠ 0 := fun h0 => hμ (by rw [hr, h0, mul_zero]); rw [hr, mul_comm (r * r), ← sq] at hsq'; exact (hsq_mul (σ t) r hr0).1 hsq'
    · right; refine ⟨hμs, fun hts => hμs ?_⟩; obtain ⟨r, hr⟩ := (hsq_σ t).2 hts; have hr0 : r ≠ 0 := fun h0 => ht0 (σ.injective (by rw [map_zero, hr, h0, mul_zero])); rw [hr, ← sq] at hsq'; exact (hsq_mul μ r hr0).1 hsq'
  · rintro ⟨ht0, ⟨hμs, hts⟩ | ⟨hμns, htns⟩⟩
    · obtain ⟨r₁, hr₁⟩ := hμs; obtain ⟨r₂, hr₂⟩ := (hsq_σ t).2 hts; exact ⟨hne_iff.2 ht0, ⟨r₁ * (μ * (c₁ * c₂ * c₃)) * r₂, by rw [hr₁, hr₂]; ring⟩⟩
    · have hσt0 : σ t ≠ 0 := fun h0 => ht0 (σ.injective (h0.trans (map_zero σ).symm)); obtain ⟨r, hr⟩ := finiteField_isSquare_mul_of_not_isSquare hμ hσt0 hμns fun h => htns ((hsq_σ t).1 h)
      exact ⟨hne_iff.2 ht0, ⟨r * (μ * (c₁ * c₂ * c₃)), by rw [mul_assoc, mul_comm ((μ * (c₁ * c₂ * c₃)) ^ 2), ← mul_assoc, hr]; ring⟩⟩
end SymplecticAlgebra
section EvalAndHelpers

private lemma ne_nil_isEmpty_false {α : Type*} {l : List α} (h : l ≠ []) : l.isEmpty = false := by cases l with | nil => exact absurd rfl h | cons _ _ => rfl
private lemma listSetNe_eq_true_iff {α : Type*} [DecidableEq α] (l₁ l₂ : List α) : listSetNe l₁ l₂ = true ↔ l₁.toFinset ≠ l₂.toFinset := by
  simp only [listSetNe, Bool.or_eq_true, List.any_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h heq => h.elim (fun ⟨_, hx1, hx2⟩ => hx2 (List.mem_toFinset.1 (heq ▸ List.mem_toFinset.2 hx1))) (fun ⟨_, hx2, hx1⟩ => hx1 (List.mem_toFinset.1 (heq.symm ▸ List.mem_toFinset.2 hx2))),
    fun hne => by by_contra h; push Not at h; exact hne (Finset.ext fun x => by simp only [List.mem_toFinset]; exact ⟨h.1 x, h.2 x⟩)⟩
private lemma listSetNe_false_eq {α : Type*} [DecidableEq α] {l₁ l₂ : List α} (h : listSetNe l₁ l₂ = false) : l₁.toFinset = l₂.toFinset := by
  by_contra hne; have := (listSetNe_eq_true_iff l₁ l₂).2 hne; rw [h] at this; simp at this
private lemma maxPairLen_le_of {α : Type*} {B : ℕ} (pairs : List (List α × List α)) (h : ∀ p ∈ pairs, p.1.length ≤ B ∧ p.2.length ≤ B) : maxPairLen pairs ≤ B := by
  unfold maxPairLen; have hgen : ∀ (l : List (List α × List α)) (m₀ : ℕ), m₀ ≤ B → (∀ p ∈ l, p.1.length ≤ B ∧ p.2.length ≤ B) → l.foldl (fun m p => max m (max p.1.length p.2.length)) m₀ ≤ B := by
    intro l; induction l with
    | nil => intro _ hm₀ _; exact hm₀
    | cons x l ih => intro _ hm₀ hl; rw [List.foldl_cons]; have hx := hl x List.mem_cons_self; exact ih _ (max_le hm₀ (max_le hx.1 hx.2)) fun p hp => hl p (List.mem_cons_of_mem _ hp)
  exact hgen pairs 0 (Nat.zero_le _) h
private lemma colTuple_len_le {d n : ℕ} (L : List (Fin d → Fin n)) (hnd : L.Nodup) : L.length ≤ n ^ d := by have := hnd.length_le_card; simpa [Fintype.card_fun] using this
private lemma mem_nonIdPerms4' {σ : Perm (Fin 4)} (h : σ ≠ 1) : σ ∈ nonIdPerms4 := by
  have hnd : allPerms4.Nodup := by decide
  have hlen : allPerms4.length = 24 := by decide
  have hall : allPerms4.toFinset = Finset.univ := Finset.eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hlen, Fintype.card_perm]; decide)
  exact (by decide : ∀ τ ∈ allPerms4, τ ≠ 1 → τ ∈ nonIdPerms4) σ (List.mem_toFinset.1 (hall.symm ▸ Finset.mem_univ σ)) h
/-- Exact evaluation semantics of `buildTrilinSLP` over any commutative ring `R`. -/
theorem buildTrilinSLP_eval {n : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n)) (ws : List (ℤ × (Fin 3 → Fin n))) (S : List (Fin 3 → Fin n)) (x : Fin n → R) :
    (buildTrilinSLP pts ws S).eval x = (comboMultilinearSLP n 3 ws S).eval (fun i : Fin n => (pts.getD i.1 ⟨[]⟩).eval x) := by
  unfold buildTrilinSLP; rw [OuterShared.composeSLPs_eval, OuterShared.composeSLPs_eval, SExpr.eval_toSLP, SExpr.eval_sumE, eval_comboMultilinearSLP, List.map_map]
  refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_); simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply, SExpr.eval]
  have hi : i < ws.length := by simpa using h2
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map, eval_ordered3LinearSumSLP, List.map_map]
  congr 1; congr 1; exact List.map_congr_left fun u _ => by simp [Fin.prod_univ_three, mul_assoc]
/-- Exact evaluation semantics of `subSLPPair` over any commutative ring `R`. -/
@[simp] theorem subSLPPair_eval {n : ℕ} {R : Type*} [CommRing R] (P Q : SLP n) (x : Fin n → R) : (subSLPPair P Q).eval x = P.eval x - Q.eval x := by
  unfold subSLPPair; rw [OuterShared.composeSLPs_eval, SExpr.eval_toSLP]; simp [SExpr.eval]
private lemma combo_eval_perm {n d : ℕ} {R : Type*} [CommRing R] (pts : List (SLP n)) (ws : List (ℤ × (Fin d → Fin n)))
    {S₁ S₂ : List (Fin d → Fin n)} (hnd₁ : S₁.Nodup) (hnd₂ : S₂.Nodup) (x : Fin n → R) (π πp : Perm (Fin n))
    (hpts : ∀ i : Fin n, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) (hmap : ∀ u : Fin d → Fin n, u ∈ S₁ ↔ (fun j => πp (u j)) ∈ S₂) :
    (comboMultilinearSLP n d ws S₁).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k))) = (comboMultilinearSLP n d ws S₂).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x) := by
  rw [funext hpts, eval_comboMultilinearSLP_nodup ws hnd₁, eval_comboMultilinearSLP_nodup ws hnd₂]; congr 1; refine List.map_congr_left fun p _ => congrArg ((p.1 : R) * ·) ?_
  let eπ : (Fin d → Fin n) ≃ (Fin d → Fin n) := ⟨fun u j => πp (u j), fun u j => πp⁻¹ (u j), fun _ => funext fun _ => by simp, fun _ => funext fun _ => by simp⟩
  exact Finset.sum_bij (fun u _ => eπ u) (fun u hu => List.mem_toFinset.2 ((hmap u).1 (List.mem_toFinset.1 hu))) (fun _ _ _ _ h => eπ.injective h)
    (fun v hv => ⟨eπ.symm v, List.mem_toFinset.2 ((hmap (eπ.symm v)).2 (by convert List.mem_toFinset.1 hv using 1; ext j; simp [eπ])), eπ.apply_symm_apply v⟩) (fun _ _ => rfl)
private lemma pairSep_complete_aux {O : GOracle} (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (d : ℕ) (S T : List (Fin d → Fin f.natDegree)) (hSne : S ≠ []) (hSnd : S.Nodup) (hTnd : T.Nodup) (hneST : S.toFinset ≠ T.toFinset)
    (hgal : ∀ π ∈ GalLab f ℓ, TupleFamilyStable [S, T, []] π) : ∃ ws, (multilinearSepFamilyP f a d 3 [(S, T), (S, [])]).run O = some ws ∧ ws.length = 2 := by
  obtain ⟨ws, hws, hlen, -⟩ := multilinearSepFamilyP_complete hO hg d 3 [S, T, []] [(S, T), (S, [])] (by simp)
    (fun X hX => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hX; rcases hX with h | h | h; rw [h]; exact hSnd; rw [h]; exact hTnd; rw [h]; exact List.nodup_nil)
    (fun X hX => by have hp := maxPairLen_spec [(S, T), (S, [])]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hX; rcases hX with h | h | h; rw [h]; exact (hp (S, T) List.mem_cons_self).1; rw [h]; exact (hp (S, T) List.mem_cons_self).2; rw [h]; exact (hp (S, []) (List.mem_cons_of_mem _ List.mem_cons_self)).2)
    (fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; simp; rw [List.mem_singleton.1 hp]; simp)
    (fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact hneST; rw [List.mem_singleton.1 hp]; intro h0; obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil S hSne; have := List.mem_toFinset.2 hu; rw [h0] at this; simp at this) hgal
  exact ⟨ws, hws, hlen⟩

private lemma pairSep_cost_aux {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) (d : ℕ) {B_s B_pts : ℕ → ℕ} (hB_s : PolyB B_s) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ f a (pts : List (SLP f.natDegree)) (S T : List (Fin d → Fin f.natDegree)) (cnt₁ : ℕ),
      cnt₁ ≤ B_s (inSize f a) * (B_s (inSize f a) + 1) + B_s (inSize f a) * (B_s (inSize f a) + 1) + inSize f a ^ d + inSize f a ^ d + (pts.map SLP.size).sum + 1 →
      S.Nodup → T.Nodup → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (do stepsLinP cnt₁; match ← multilinearSepFamilyP f a d 3 [(S, T), (S, [])] with
        | none => pure (none : Option (SLP f.natDegree))
        | some ws => do stepsLinP ((ws.take 2).length * (S.length + T.length + 1) + (pts.map SLP.size).sum + 1); pure none).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kfam, hKfam⟩ := cost_multilinearSepFamilyP hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => (B_s X * (B_s X + 1) + B_s X * (B_s X + 1) + X ^ d + X ^ d + B_pts X + 1) * (K₀ * 3 ^ K₀) +
    Kfam * (X + X ^ d + 2 + X ^ d + d + 3 + 2) ^ Kfam + (2 * (X ^ d + X ^ d + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  dsimp only [G] at hK; refine ⟨K, fun f a pts S T cnt₁ hcnt hSnd hTnd hpts => ?_⟩
  set X := inSize f a with hX; have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hS_le : S.length ≤ X ^ d := (colTuple_len_le S hSnd).trans (Nat.pow_le_pow_left hdeg d)
  have hT_le : T.length ≤ X ^ d := (colTuple_len_le T hTnd).trans (Nat.pow_le_pow_left hdeg d)
  rw [Prog.cost_bind, Prog.cost_bind]
  have hc1 : (stepsLinP cnt₁).cost O ≤ (B_s X * (B_s X + 1) + B_s X * (B_s X + 1) + X ^ d + X ^ d + B_pts X + 1) * (K₀ * 3 ^ K₀) := (cost_stepsLinP hK₀ cnt₁).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by omega))
  have hmp : maxPairLen [(S, T), (S, [])] ≤ X ^ d := maxPairLen_le_of _ fun p hp => by rcases List.mem_cons.1 hp with rfl | hp; exact ⟨hS_le, hT_le⟩; rw [List.mem_singleton.1 hp]; exact ⟨hS_le, by simp⟩
  have hc2 : (multilinearSepFamilyP f a d 3 [(S, T), (S, [])]).cost O ≤ Kfam * (X + X ^ d + 2 + X ^ d + d + 3 + 2) ^ Kfam := (hKfam f a d 3 [(S, T), (S, [])]).trans (Nat.mul_le_mul_left Kfam (Nat.pow_le_pow_left (by have := Nat.pow_le_pow_left hdeg d; rw [← hX]; simp only [List.length_cons, List.length_nil]; omega) Kfam))
  have hkb := hK X
  cases hm : (multilinearSepFamilyP f a d 3 [(S, T), (S, [])]).run O with
  | none => simp only [Prog.cost_pure', add_zero]; omega
  | some ws =>
    simp only [Prog.cost_bind, Prog.cost_pure', add_zero]; have hmul3 : (ws.take 2).length * (S.length + T.length + 1) ≤ 2 * (X ^ d + X ^ d + 1) := Nat.mul_le_mul (List.length_take_le _ _) (by omega)
    have hc3 : (stepsLinP ((ws.take 2).length * (S.length + T.length + 1) + (pts.map SLP.size).sum + 1)).cost O ≤ (2 * (X ^ d + X ^ d + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀) := (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by omega)); omega
end EvalAndHelpers
section CaseQ2AndOddSpecs
variable {O : GOracle}

/-- Soundness of `paPSpCaseQ2InvP`. -/
theorem paPSpCaseQ2InvP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {pts : List (SLP f.natDegree)} {qBlocks nonBlocks : List (Fin 4 → ℕ)} {J : SLP f.natDegree} (hrun : (paPSpCaseQ2InvP f a pts qBlocks nonBlocks).run O = some J) :
    let S := col4ToFinTuples f.natDegree qBlocks; let T := col4ToFinTuples f.natDegree nonBlocks
    (S = [] → J = ⟨[.const 1]⟩ ∧ ∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π : Perm (Fin f.natDegree)), J.eval (fun k => x (π k)) = J.eval x) ∧
    (S ≠ [] → (T = [] ∨ S.toFinset = T.toFinset) → ∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)),
      (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → TupleSetStable S πp → J.eval (fun k => x (π k)) = J.eval x) ∧
    (S ≠ [] → T ≠ [] → S.toFinset ≠ T.toFinset → ∃ ws : List (ℤ × (Fin 4 → Fin f.natDegree)),
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R), J.eval x = (comboMultilinearSLP f.natDegree 4 ws S).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x) - (comboMultilinearSLP f.natDegree 4 ws T).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x)) ∧
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)), (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → TupleSetStable S πp → TupleSetStable T πp → J.eval (fun k => x (π k)) = J.eval x) ∧
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)), (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → (∀ u, u ∈ S ↔ (fun j => πp (u j)) ∈ T) → (∀ u, u ∈ T ↔ (fun j => πp (u j)) ∈ S) → J.eval (fun k => x (π k)) = -J.eval x) ∧
      slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws S) ≠ slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws T) ∧ slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws S) ≠ 0) := by
  intro S T; unfold paPSpCaseQ2InvP at hrun; rw [Prog.run_bind] at hrun; dsimp only at hrun
  change (if S.isEmpty then pure (some ⟨[.const 1]⟩) else if T.isEmpty || !(listSetNe S T) then paCrossRatioInvP f a pts qBlocks else do let ws ← multilinearSepFamilyP f a 4 3 [(S, T), (S, [])]; match ws with | none => pure none | some ws => do stepsLinP ((ws.take [(S, T), (S, [])].length).length * (S.length + T.length + 1) + (pts.map SLP.size).sum + 1); pure (some (subSLPPair (buildCrossRatioSLP pts (ws.take [(S, T), (S, [])].length) S) (buildCrossRatioSLP pts (ws.take [(S, T), (S, [])].length) T)))).run O = some J at hrun
  have hSnd : S.Nodup := nodup_dedupFirst _; have hTnd : T.Nodup := nodup_dedupFirst _
  by_cases hSE : S.isEmpty = true
  · have hS0 : S = [] := by cases hS : S <;> simp_all
    simp only [hSE, ↓reduceIte, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
    refine ⟨fun _ => ⟨rfl, fun _ _ x π => by simp [SLP.eval, SLP.values, slpScan_cons, SLPGate.eval]⟩, ?_, ?_⟩
    · intro h; exact absurd hS0 h
    · intro h; exact absurd hS0 h
  · have hSne : S ≠ [] := fun h => hSE (by simp [h])
    simp only [hSE, Bool.false_eq_true, ↓reduceIte] at hrun
    by_cases hTE : (T.isEmpty || !(listSetNe S T)) = true
    · simp only [hTE, ↓reduceIte] at hrun; obtain ⟨_, _, _, _, hInv, _, _⟩ := paCrossRatioInvP_sound.{0, _} hO hg hrun
      refine ⟨fun h => absurd h hSne, fun _ _ => hInv, ?_⟩
      intro _ hTne hST; exfalso; simp only [Bool.or_eq_true, Bool.not_eq_true'] at hTE
      rcases hTE with h0 | h1; exact hTne (by cases hT : T <;> simp_all); exact hST (listSetNe_false_eq h1)
    · simp only [hTE, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
      rw [Bool.not_eq_true] at hTE; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hTE
      have hTne : T ≠ [] := fun h => by simp [h] at hTE
      have hneST : S.toFinset ≠ T.toFinset := (listSetNe_eq_true_iff S T).1 hTE.2
      cases hm : (multilinearSepFamilyP f a 4 3 [(S, T), (S, [])]).run O with
      | none => rw [hm] at hrun; simp at hrun
      | some ws =>
        rw [hm] at hrun; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
        obtain ⟨hws_len, -, hsep⟩ := multilinearSepFamilyP_sound hO hg 4 3 [(S, T), (S, [])] ws hm
        have htake : ws.take [(S, T), (S, [])].length = ws := List.take_of_length_le hws_len.le
        refine ⟨fun h => absurd h hSne, fun _ h => absurd h (by simp [hTne, hneST]), fun _ _ _ => ⟨ws,
          fun R _ x => by rw [htake, subSLPPair_eval, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval],
          fun R _ x π πp hpts hSst hTst => by rw [htake, subSLPPair_eval, subSLPPair_eval, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval, combo_eval_perm pts ws hSnd hSnd x π πp hpts hSst, combo_eval_perm pts ws hTnd hTnd x π πp hpts hTst],
          fun R _ x π πp hpts hST hTS => by rw [htake, subSLPPair_eval, subSLPPair_eval, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval, combo_eval_perm pts ws hSnd hTnd x π πp hpts hST, combo_eval_perm pts ws hTnd hSnd x π πp hpts hTS]; ring,
          hsep (S, T) List.mem_cons_self, by simpa [slpVal, eval_comboMultilinearSLP] using hsep (S, []) (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩

/-- Completeness of `paPSpCaseQ2InvP`. -/
theorem paPSpCaseQ2InvP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (pts : List (SLP f.natDegree)) (qBlocks nonBlocks : List (Fin 4 → ℕ))
    (hgal : let S := col4ToFinTuples f.natDegree qBlocks; let T := col4ToFinTuples f.natDegree nonBlocks
      (T = [] ∨ S.toFinset = T.toFinset → ∀ π ∈ GalLab f ℓ, TupleSetStable S π) ∧
      (S ≠ [] → T ≠ [] → S.toFinset ≠ T.toFinset → ∀ π ∈ GalLab f ℓ, TupleFamilyStable [S, T, []] π)) :
    ∃ J : SLP f.natDegree, (paPSpCaseQ2InvP f a pts qBlocks nonBlocks).run O = some J := by
  unfold paPSpCaseQ2InvP; rw [Prog.run_bind]; dsimp only
  set S := col4ToFinTuples f.natDegree qBlocks; set T := col4ToFinTuples f.natDegree nonBlocks
  by_cases hSE : S.isEmpty = true
  · exact ⟨⟨[.const 1]⟩, by simp [hSE]⟩
  · have hSne : S ≠ [] := fun h => hSE (by simp [h])
    simp only [hSE, Bool.false_eq_true, ↓reduceIte]
    by_cases hTE : (T.isEmpty || !(listSetNe S T)) = true
    · simp only [hTE, ↓reduceIte]
      have hsub : T = [] ∨ S.toFinset = T.toFinset := by
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hTE
        exact hTE.elim (fun h0 => Or.inl (by cases hT : T <;> simp_all)) (fun h1 => Or.inr (listSetNe_false_eq h1))
      exact paCrossRatioInvP_complete hO hg pts qBlocks hSne (hgal.1 hsub)
    · simp only [hTE, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
      rw [Bool.not_eq_true] at hTE; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hTE
      have hTne : T ≠ [] := fun h => by simp [h] at hTE
      have hneST : S.toFinset ≠ T.toFinset := (listSetNe_eq_true_iff S T).1 hTE.2
      obtain ⟨ws, hws, -⟩ := pairSep_complete_aux hO hg 4 S T hSne (nodup_dedupFirst _) (nodup_dedupFirst _) hneST (hgal.2 hSne hTne hneST)
      rw [hws]; exact ⟨subSLPPair (buildCrossRatioSLP pts (ws.take 2) S) (buildCrossRatioSLP pts (ws.take 2) T), by simp⟩

/-- Uniform `PolyB` cost bound for `paPSpCaseQ2InvP`. -/
theorem paPSpCaseQ2InvP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_q B_pts : ℕ → ℕ} (hB_q : PolyB B_q) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ f a (pts : List (SLP f.natDegree)) (qBlocks nonBlocks : List (Fin 4 → ℕ)),
      qBlocks.length ≤ B_q (inSize f a) → nonBlocks.length ≤ B_q (inSize f a) → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paPSpCaseQ2InvP f a pts qBlocks nonBlocks).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kcr, hKcr⟩ := paCrossRatioInvP_cost hO hA hB_q hB_pts; obtain ⟨Kp, hKp⟩ := pairSep_cost_aux hO hA 4 hB_q hB_pts; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => Kp * (X + 2) ^ Kp + Kcr * (X + 2) ^ Kcr + (B_q X * (B_q X + 1) + B_q X * (B_q X + 1) + X ^ 4 + X ^ 4 + B_pts X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  dsimp only [G] at hK; refine ⟨K, fun f a pts qBlocks nonBlocks hq hnb hpts => ?_⟩
  set X := inSize f a with hX
  set S := col4ToFinTuples f.natDegree qBlocks; set T := col4ToFinTuples f.natDegree nonBlocks
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hS_le : S.length ≤ X ^ 4 := (colTuple_len_le S (nodup_dedupFirst _)).trans (Nat.pow_le_pow_left hdeg 4)
  have hT_le : T.length ≤ X ^ 4 := (colTuple_len_le T (nodup_dedupFirst _)).trans (Nat.pow_le_pow_left hdeg 4)
  have hcnt : qBlocks.length * (qBlocks.length + 1) + nonBlocks.length * (nonBlocks.length + 1) + S.length + T.length + (pts.map SLP.size).sum + 1 ≤
      B_q X * (B_q X + 1) + B_q X * (B_q X + 1) + X ^ 4 + X ^ 4 + (pts.map SLP.size).sum + 1 := by
    have h1 := Nat.mul_le_mul hq (show qBlocks.length + 1 ≤ B_q X + 1 by omega); have h2 := Nat.mul_le_mul hnb (show nonBlocks.length + 1 ≤ B_q X + 1 by omega); omega
  have hc1 : (stepsLinP (qBlocks.length * (qBlocks.length + 1) + nonBlocks.length * (nonBlocks.length + 1) + S.length + T.length + (pts.map SLP.size).sum + 1)).cost O ≤
      (B_q X * (B_q X + 1) + B_q X * (B_q X + 1) + X ^ 4 + X ^ 4 + B_pts X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by omega))
  have hkb := hK X
  have hSd : col4ToFinTuples f.natDegree qBlocks = S := rfl; have hTd : col4ToFinTuples f.natDegree nonBlocks = T := rfl
  by_cases hSE : S.isEmpty = true
  · unfold paPSpCaseQ2InvP; rw [Prog.cost_bind]; dsimp only; rw [hSd, hTd]; simp only [hSE, ↓reduceIte, Prog.cost_pure', add_zero]; omega
  · by_cases hTE : (T.isEmpty || !(listSetNe S T)) = true
    · unfold paPSpCaseQ2InvP; rw [Prog.cost_bind]; dsimp only; rw [hSd, hTd]; simp only [hSE, Bool.false_eq_true, ↓reduceIte, hTE]; have hcr := hKcr f a pts qBlocks hq hpts; rw [← hX] at hcr; omega
    · have hp := hKp f a pts S T (qBlocks.length * (qBlocks.length + 1) + nonBlocks.length * (nonBlocks.length + 1) + S.length + T.length + (pts.map SLP.size).sum + 1) hcnt (nodup_dedupFirst _) (nodup_dedupFirst _) hpts
      have heq : (paPSpCaseQ2InvP f a pts qBlocks nonBlocks).cost O ≤ Kp * (X + 2) ^ Kp := by
        unfold paPSpCaseQ2InvP; rw [Prog.cost_bind]; dsimp only; rw [hSd, hTd]; simp only [hSE, Bool.false_eq_true, ↓reduceIte, hTE, Prog.cost_bind]
        rw [← hX] at hp; refine le_trans ?_ hp; rw [Prog.cost_bind]; refine Nat.add_le_add le_rfl ?_; rw [Prog.cost_bind]
        cases hm : (multilinearSepFamilyP f a 4 3 [(S, T), (S, [])]).run O <;> simp [Prog.cost_pure']
      omega

/-- Soundness of `paPSpOddTrilinInvP`. -/
theorem paPSpOddTrilinInvP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {pts : List (SLP f.natDegree)} {tPlus tMinus : List (Fin 3 → ℕ)} {J : SLP f.natDegree} (hrun : (paPSpOddTrilinInvP f a pts tPlus tMinus).run O = some J) :
    let SPlus := col3ToFinTuples f.natDegree tPlus; let SMinus := col3ToFinTuples f.natDegree tMinus
    SPlus ≠ [] ∧ SMinus ≠ [] ∧ SPlus.toFinset ≠ SMinus.toFinset ∧ SPlus.Nodup ∧ SMinus.Nodup ∧
      ∃ ws : List (ℤ × (Fin 3 → Fin f.natDegree)),
        (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R), J.eval x = (comboMultilinearSLP f.natDegree 3 ws SPlus).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x) - (comboMultilinearSLP f.natDegree 3 ws SMinus).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x)) ∧
        (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)), (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → TupleSetStable SPlus πp → TupleSetStable SMinus πp → J.eval (fun k => x (π k)) = J.eval x) ∧
        (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)), (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → (∀ u, u ∈ SPlus ↔ (fun j => πp (u j)) ∈ SMinus) → (∀ u, u ∈ SMinus ↔ (fun j => πp (u j)) ∈ SPlus) → J.eval (fun k => x (π k)) = -J.eval x) ∧
        slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws SPlus) ≠ slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws SMinus) ∧ slpVal ℓ (comboMultilinearSLP f.natDegree 3 ws SPlus) ≠ 0 := by
  intro SPlus SMinus; unfold paPSpOddTrilinInvP at hrun; rw [Prog.run_bind] at hrun; dsimp only at hrun
  split_ifs at hrun with hcond
  · simp at hrun
  · rw [Prog.run_bind] at hrun
    cases hm : (multilinearSepFamilyP f a 3 3 [(SPlus, SMinus), (SPlus, [])]).run O with
    | none => rw [hm] at hrun; simp at hrun
    | some ws =>
      rw [hm] at hrun; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
      obtain ⟨hws_len, -, hsep⟩ := multilinearSepFamilyP_sound hO hg 3 3 [(SPlus, SMinus), (SPlus, [])] ws hm
      have htake : ws.take [(SPlus, SMinus), (SPlus, [])].length = ws := List.take_of_length_le hws_len.le
      rw [Bool.not_eq_true] at hcond; simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hcond
      have hPne : SPlus ≠ [] := fun h => by have hp0 : SPlus.isEmpty = false := hcond.1.1; rw [h] at hp0; simp at hp0
      have hMne : SMinus ≠ [] := fun h => by have hm0 : SMinus.isEmpty = false := hcond.1.2; rw [h] at hm0; simp at hm0
      have hnePM : SPlus.toFinset ≠ SMinus.toFinset := (listSetNe_eq_true_iff SPlus SMinus).1 hcond.2
      have hPnd : SPlus.Nodup := nodup_dedupFirst _; have hMnd : SMinus.Nodup := nodup_dedupFirst _
      refine ⟨hPne, hMne, hnePM, hPnd, hMnd, ws, fun R _ x => by rw [htake, subSLPPair_eval, buildTrilinSLP_eval, buildTrilinSLP_eval],
        fun R _ x π πp hpts hPst hMst => by rw [htake, subSLPPair_eval, subSLPPair_eval, buildTrilinSLP_eval, buildTrilinSLP_eval, buildTrilinSLP_eval, buildTrilinSLP_eval, combo_eval_perm pts ws hPnd hPnd x π πp hpts hPst, combo_eval_perm pts ws hMnd hMnd x π πp hpts hMst],
        fun R _ x π πp hpts hPM hMP => by rw [htake, subSLPPair_eval, subSLPPair_eval, buildTrilinSLP_eval, buildTrilinSLP_eval, buildTrilinSLP_eval, buildTrilinSLP_eval, combo_eval_perm pts ws hPnd hMnd x π πp hpts hPM, combo_eval_perm pts ws hMnd hPnd x π πp hpts hMP]; ring,
        hsep (SPlus, SMinus) List.mem_cons_self, by simpa [slpVal, eval_comboMultilinearSLP] using hsep (SPlus, []) (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Completeness of `paPSpOddTrilinInvP`. -/
theorem paPSpOddTrilinInvP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (pts : List (SLP f.natDegree)) (tPlus tMinus : List (Fin 3 → ℕ)) (hPne : col3ToFinTuples f.natDegree tPlus ≠ []) (hMne : col3ToFinTuples f.natDegree tMinus ≠ [])
    (hnePM : (col3ToFinTuples f.natDegree tPlus).toFinset ≠ (col3ToFinTuples f.natDegree tMinus).toFinset)
    (hgal : ∀ π ∈ GalLab f ℓ, TupleFamilyStable [col3ToFinTuples f.natDegree tPlus, col3ToFinTuples f.natDegree tMinus, []] π) :
    ∃ J : SLP f.natDegree, (paPSpOddTrilinInvP f a pts tPlus tMinus).run O = some J := by
  unfold paPSpOddTrilinInvP; rw [Prog.run_bind]; dsimp only
  set SPlus := col3ToFinTuples f.natDegree tPlus; set SMinus := col3ToFinTuples f.natDegree tMinus
  have hcond : (SPlus.isEmpty || SMinus.isEmpty || !(listSetNe SPlus SMinus)) = false := by simp [ne_nil_isEmpty_false hPne, ne_nil_isEmpty_false hMne, (listSetNe_eq_true_iff SPlus SMinus).2 hnePM]
  simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
  obtain ⟨ws, hws, -⟩ := pairSep_complete_aux hO hg 3 SPlus SMinus hPne (nodup_dedupFirst _) (nodup_dedupFirst _) hnePM hgal
  rw [hws]; exact ⟨subSLPPair (buildTrilinSLP pts (ws.take 2) SPlus) (buildTrilinSLP pts (ws.take 2) SMinus), by simp⟩

/-- Uniform `PolyB` cost bound for `paPSpOddTrilinInvP`. -/
theorem paPSpOddTrilinInvP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_t B_pts : ℕ → ℕ} (hB_t : PolyB B_t) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ f a (pts : List (SLP f.natDegree)) (tPlus tMinus : List (Fin 3 → ℕ)),
      tPlus.length ≤ B_t (inSize f a) → tMinus.length ≤ B_t (inSize f a) → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paPSpOddTrilinInvP f a pts tPlus tMinus).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kp, hKp⟩ := pairSep_cost_aux hO hA 3 hB_t hB_pts; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => Kp * (X + 2) ^ Kp + (B_t X * (B_t X + 1) + B_t X * (B_t X + 1) + X ^ 3 + X ^ 3 + B_pts X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  dsimp only [G] at hK; refine ⟨K, fun f a pts tPlus tMinus hp hm hpts => ?_⟩
  set X := inSize f a with hX
  set SPlus := col3ToFinTuples f.natDegree tPlus; set SMinus := col3ToFinTuples f.natDegree tMinus
  have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize])
  have hP_le : SPlus.length ≤ X ^ 3 := (colTuple_len_le SPlus (nodup_dedupFirst _)).trans (Nat.pow_le_pow_left hdeg 3)
  have hM_le : SMinus.length ≤ X ^ 3 := (colTuple_len_le SMinus (nodup_dedupFirst _)).trans (Nat.pow_le_pow_left hdeg 3)
  have hcnt : tPlus.length * (tPlus.length + 1) + tMinus.length * (tMinus.length + 1) + SPlus.length + SMinus.length + (pts.map SLP.size).sum + 1 ≤
      B_t X * (B_t X + 1) + B_t X * (B_t X + 1) + X ^ 3 + X ^ 3 + (pts.map SLP.size).sum + 1 := by
    have h1 := Nat.mul_le_mul hp (show tPlus.length + 1 ≤ B_t X + 1 by omega); have h2 := Nat.mul_le_mul hm (show tMinus.length + 1 ≤ B_t X + 1 by omega); omega
  have hc1 : (stepsLinP (tPlus.length * (tPlus.length + 1) + tMinus.length * (tMinus.length + 1) + SPlus.length + SMinus.length + (pts.map SLP.size).sum + 1)).cost O ≤
      (B_t X * (B_t X + 1) + B_t X * (B_t X + 1) + X ^ 3 + X ^ 3 + B_pts X + 1) * (K₀ * 3 ^ K₀) :=
    (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by omega))
  have hkb := hK X; have hPd : col3ToFinTuples f.natDegree tPlus = SPlus := rfl; have hMd : col3ToFinTuples f.natDegree tMinus = SMinus := rfl
  by_cases hcond : (SPlus.isEmpty || SMinus.isEmpty || !(listSetNe SPlus SMinus)) = true
  · unfold paPSpOddTrilinInvP; rw [Prog.cost_bind]; dsimp only; rw [hPd, hMd]; simp only [hcond, ↓reduceIte, Prog.cost_pure', add_zero]; omega
  · have hp2 := hKp f a pts SPlus SMinus (tPlus.length * (tPlus.length + 1) + tMinus.length * (tMinus.length + 1) + SPlus.length + SMinus.length + (pts.map SLP.size).sum + 1) hcnt (nodup_dedupFirst _) (nodup_dedupFirst _) hpts
    have heq : (paPSpOddTrilinInvP f a pts tPlus tMinus).cost O ≤ Kp * (X + 2) ^ Kp := by
      unfold paPSpOddTrilinInvP; rw [Prog.cost_bind]; dsimp only; rw [hPd, hMd]; simp only [hcond, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]
      rw [← hX] at hp2; refine le_trans ?_ hp2; rw [Prog.cost_bind]; refine Nat.add_le_add le_rfl ?_; rw [Prog.cost_bind]
      cases hm : (multilinearSepFamilyP f a 3 3 [(SPlus, SMinus), (SPlus, [])]).run O <;> simp [Prog.cost_pure']
    omega
end CaseQ2AndOddSpecs
section EvenCrossSpecs
variable {O : GOracle}

/-- Soundness of `paPSpEvenCrossInvP`. -/
theorem paPSpEvenCrossInvP_sound (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {pts : List (SLP f.natDegree)} {col4 : List (Fin 4 → ℕ)} {frobConjCol4 : List (List (Fin 4 → ℕ))} {J : SLP f.natDegree}
    (hrun : (paPSpEvenCrossInvP f a pts col4 frobConjCol4).run O = some J) :
    let S := col4ToFinTuples f.natDegree col4; let Ts := frobConjCol4.map (col4ToFinTuples f.natDegree)
    S ≠ [] ∧ S.Nodup ∧ ∃ ws : List (ℤ × (Fin 4 → Fin f.natDegree)),
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R), J.eval x = (comboMultilinearSLP f.natDegree 4 ws S).eval (fun i => (pts.getD i.1 ⟨[]⟩).eval x)) ∧
      (∀ (R : Type*) [CommRing R] (x : Fin f.natDegree → R) (π πp : Perm (Fin f.natDegree)), (∀ i : Fin f.natDegree, (pts.getD i.1 ⟨[]⟩).eval (fun k => x (π k)) = (pts.getD (πp i).1 ⟨[]⟩).eval x) → TupleSetStable S πp → J.eval (fun k => x (π k)) = J.eval x) ∧
      slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws S) ≠ 0 ∧
      (∀ σ : Perm (Fin 4), S.toFinset ≠ (S.map fun u j => u (σ j)).toFinset → slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws S) ≠ slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws (S.map fun u j => u (σ j)))) ∧
      (frobConjCol4 ≠ [] → ∀ T ∈ Ts, S.toFinset ≠ T.toFinset → slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws S) ≠ slpVal ℓ (comboMultilinearSLP f.natDegree 4 ws T)) := by
  classical
  intro S Ts; unfold paPSpEvenCrossInvP at hrun
  by_cases hfe : frobConjCol4 = []
  · simp only [hfe, List.isEmpty_nil, ↓reduceIte] at hrun; obtain ⟨hSne, hSnd, ws, hev, hinv, hnz, hcr⟩ := paCrossRatioInvP_sound hO hg hrun
    exact ⟨hSne, hSnd, ws, hev, hinv, hnz, hcr, fun hne => absurd hfe hne⟩
  · simp only [ne_nil_isEmpty_false hfe, Bool.false_eq_true, ↓reduceIte, Prog.run_bind] at hrun
    split_ifs at hrun with hSE
    · simp at hrun
    · rw [Prog.run_bind] at hrun
      let pairs := crossRatioSepPairs S ++ Ts.filterMap fun T => if listSetNe S T then some (S, T) else none
      cases hm : (multilinearSepFamilyP f a 4 (Ts.length + 26) pairs).run O with
      | none => rw [hm] at hrun; simp at hrun
      | some ws =>
        rw [hm] at hrun; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at hrun; subst hrun
        obtain ⟨hws_len, -, hsep⟩ := multilinearSepFamilyP_sound hO hg 4 (Ts.length + 26) pairs ws hm
        have htake : ws.take pairs.length = ws := List.take_of_length_le hws_len.le
        have hEmpF : S.isEmpty = false := Bool.eq_false_iff.2 hSE
        have hSne : S ≠ [] := fun h => by simp [h] at hEmpF
        have hSnd : S.Nodup := nodup_dedupFirst _
        refine ⟨hSne, hSnd, ws, fun R _ x => by rw [htake]; exact buildCrossRatioSLP_eval pts ws S x,
          fun R _ x π πp hpts hst => by rw [htake, buildCrossRatioSLP_eval, buildCrossRatioSLP_eval]; exact combo_eval_perm pts ws hSnd hSnd x π πp hpts hst,
          by simpa [slpVal, eval_comboMultilinearSLP] using hsep (S, []) (List.mem_append_left _ (by unfold crossRatioSepPairs; simp [hEmpF])),
          fun σ hne_set => hsep _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨σ, mem_nonIdPerms4' (fun h => hne_set (by subst h; simp)), by dsimp only; rw [(listSetNe_eq_true_iff _ _).2 hne_set]; rfl⟩))),
          fun _ T hT hne_ST => hsep _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨T, hT, by rw [(listSetNe_eq_true_iff S T).2 hne_ST]; rfl⟩))⟩

/-- Completeness of `paPSpEvenCrossInvP`. -/
theorem paPSpEvenCrossInvP_complete (hO : Level0Spec O) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (pts : List (SLP f.natDegree)) (col4 : List (Fin 4 → ℕ)) (frobConjCol4 : List (List (Fin 4 → ℕ))) (hSne : col4ToFinTuples f.natDegree col4 ≠ [])
    (hgal : let S := col4ToFinTuples f.natDegree col4; let Ts := frobConjCol4.map (col4ToFinTuples f.natDegree)
      (frobConjCol4 = [] → ∀ π ∈ GalLab f ℓ, TupleSetStable S π) ∧
      (frobConjCol4 ≠ [] → ∀ π ∈ GalLab f ℓ, TupleFamilyStable ([S, []] ++ (nonIdPerms4.map fun σ => S.map fun u j => u (σ j)) ++ Ts) π)) :
    ∃ J : SLP f.natDegree, (paPSpEvenCrossInvP f a pts col4 frobConjCol4).run O = some J := by
  unfold paPSpEvenCrossInvP; set S := col4ToFinTuples f.natDegree col4; set Ts := frobConjCol4.map (col4ToFinTuples f.natDegree)
  by_cases hfe : frobConjCol4 = []
  · simp only [hfe, List.isEmpty_nil, ↓reduceIte]; exact paCrossRatioInvP_complete hO hg pts col4 hSne (hgal.1 hfe)
  · have hEmpF : (col4ToFinTuples f.natDegree col4).isEmpty = false := ne_nil_isEmpty_false hSne
    simp only [ne_nil_isEmpty_false hfe, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]
    let pairs := crossRatioSepPairs S ++ Ts.filterMap fun T => if listSetNe S T then some (S, T) else none
    let Sσs := nonIdPerms4.map fun σ => S.map fun u j => u (σ j); let fam := [S, []] ++ Sσs ++ Ts; have hSnd : S.Nodup := nodup_dedupFirst _
    have hS_le : S.length ≤ maxPairLen pairs := (maxPairLen_spec pairs (S, []) (List.mem_append_left _ (by unfold crossRatioSepPairs; simp [show S.isEmpty = false from hEmpF]))).1
    have hfam_len : fam.length ≤ Ts.length + 26 := by have hn : nonIdPerms4.length ≤ 24 := (by decide); simp [fam, Sσs]; omega
    have hfam_nd : ∀ X ∈ fam, X.Nodup := fun X hX => by
      simp only [fam, Ts, Sσs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hX
      rcases hX with ((h | h) | ⟨σ, -, h⟩) | ⟨_, _, h⟩ <;> [ (rw [h]; exact hSnd); (rw [h]; exact List.nodup_nil); (rw [← h]; exact hSnd.map fun u v huv => funext fun j => by have := congrFun huv (σ⁻¹ j); simpa using this); (rw [← h]; exact nodup_dedupFirst _) ]
    have hfam_le : ∀ X ∈ fam, X.length ≤ maxPairLen pairs := fun X hX => by
      simp only [fam, Ts, Sσs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hX
      rcases hX with ((h | h) | ⟨_, _, h⟩) | ⟨u, hTmem, h⟩
      · rw [h]; exact hS_le
      · rw [h]; simp
      · rw [← h]; simpa using hS_le
      · rw [← h]; set T := col4ToFinTuples f.natDegree u; by_cases hST : listSetNe S T = true
        · exact (maxPairLen_spec pairs (S, T) (List.mem_append_right _ (List.mem_filterMap.2 ⟨T, List.mem_map.2 ⟨u, hTmem, rfl⟩, by simp [hST]⟩))).2
        · have hTnd : T.Nodup := nodup_dedupFirst _; rw [← List.toFinset_card_of_nodup hTnd, ← listSetNe_false_eq (Bool.eq_false_iff.2 hST), List.toFinset_card_of_nodup hSnd]; exact hS_le
    have hpairs_mem : ∀ p ∈ pairs, p.1 ∈ fam ∧ p.2 ∈ fam := fun p hp => by
      rcases List.mem_append.1 hp with hcr | hfr
      · simp only [crossRatioSepPairs, show S.isEmpty = false from hEmpF, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_filterMap] at hcr
        rcases hcr with rfl | ⟨σ, hσ, hif⟩; exact ⟨by simp [fam], by simp [fam]⟩; split_ifs at hif; cases hif; exact ⟨by simp [fam], List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨σ, hσ, rfl⟩))⟩
      · obtain ⟨T, hT, hif⟩ := List.mem_filterMap.1 hfr; split_ifs at hif; cases hif; exact ⟨by simp [fam], List.mem_append_right _ hT⟩
    have hne : ∀ p ∈ pairs, p.1.toFinset ≠ p.2.toFinset := fun p hp => by
      rcases List.mem_append.1 hp with hcr | hfr
      · simp only [crossRatioSepPairs, show S.isEmpty = false from hEmpF, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_filterMap] at hcr
        rcases hcr with rfl | ⟨σ, _, hif⟩
        · intro h0; obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil S hSne; have := List.mem_toFinset.2 hu; rw [h0] at this; simp at this
        · split_ifs at hif with hne; cases hif; exact (listSetNe_eq_true_iff _ _).1 hne
      · obtain ⟨T, _, hif⟩ := List.mem_filterMap.1 hfr; split_ifs at hif with hne; cases hif; exact (listSetNe_eq_true_iff _ _).1 hne
    obtain ⟨ws, hws, -⟩ := multilinearSepFamilyP_complete hO hg 4 (Ts.length + 26) fam pairs hfam_len hfam_nd hfam_le hpairs_mem hne (hgal.2 hfe)
    dsimp only [Ts, pairs] at hws; change ∃ J, Prog.run O (if S.isEmpty = true then pure none else do let ws ← multilinearSepFamilyP f a 4 (Ts.length + 26) pairs; match ws with | none => pure none | some ws => do stepsLinP ((ws.take pairs.length).length * (S.length + 1) + (pts.map SLP.size).sum + 1); pure (some (buildCrossRatioSLP pts (ws.take pairs.length) S))) = some J
    simp only [show S.isEmpty = false from hEmpF, Bool.false_eq_true, ↓reduceIte, Prog.run_bind]; rw [show Prog.run O (multilinearSepFamilyP f a 4 (Ts.length + 26) pairs) = some ws from hws]
    exact ⟨buildCrossRatioSLP pts (ws.take pairs.length) S, by simp⟩
/-- Uniform `PolyB` cost bound for `paPSpEvenCrossInvP`. -/
theorem paPSpEvenCrossInvP_cost (hO : Level0Spec O) (hA : AnsSizeBound O) {B_c B_f B_pts : ℕ → ℕ} (hB_c : PolyB B_c) (hB_f : PolyB B_f) (hB_pts : PolyB B_pts) :
    ∃ K : ℕ, ∀ f a (pts : List (SLP f.natDegree)) (col4 : List (Fin 4 → ℕ)) (frobConjCol4 : List (List (Fin 4 → ℕ))),
      col4.length ≤ B_c (inSize f a) → frobConjCol4.length ≤ B_f (inSize f a) → (pts.map SLP.size).sum ≤ B_pts (inSize f a) →
      (paPSpEvenCrossInvP f a pts col4 frobConjCol4).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨Kcr, hKcr⟩ := paCrossRatioInvP_cost hO hA hB_c hB_pts; obtain ⟨Kfam, hKfam⟩ := cost_multilinearSepFamilyP hO hA; obtain ⟨K₀, hK₀⟩ := hO.cost
  let G : ℕ → ℕ := fun X => Kcr * (X + 2) ^ Kcr + (B_c X * (B_c X + 1) + B_f X * X ^ 4 + X ^ 4 * 30 + B_pts X + 1) * (K₀ * 3 ^ K₀) +
    Kfam * (X + X ^ 4 + (25 + B_f X) + X ^ 4 + 4 + (B_f X + 26) + 2) ^ Kfam + ((25 + B_f X) * (X ^ 4 + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀)
  obtain ⟨K, hK⟩ : PolyB G := by dsimp only [G]; polyB_auto
  dsimp only [G] at hK; refine ⟨K, fun f a pts col4 frobConjCol4 hc hf hpts => ?_⟩
  set X := inSize f a with hX; have hdeg : f.natDegree ≤ X := (natDegree_le_polySize f).trans (by simp [X, inSize]); have hkb := hK X; unfold paPSpEvenCrossInvP
  by_cases hfe : frobConjCol4.isEmpty = true
  · simp only [hfe, ↓reduceIte]; have hcr := hKcr f a pts col4 hc hpts; rw [← hX] at hcr; omega
  · simp only [hfe, Bool.false_eq_true, ↓reduceIte, Prog.cost_bind]; set S := col4ToFinTuples f.natDegree col4; set Ts := frobConjCol4.map (col4ToFinTuples f.natDegree)
    have hS_le : S.length ≤ X ^ 4 := (colTuple_len_le S (nodup_dedupFirst _)).trans (Nat.pow_le_pow_left hdeg 4)
    have hTs_sum : (Ts.map List.length).sum ≤ B_f X * X ^ 4 := (by simpa [List.length_map] using List.sum_le_length_nsmul (Ts.map List.length) (X ^ 4) fun m hm => by obtain ⟨T, hT, rfl⟩ := List.mem_map.1 hm; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hT; exact (colTuple_len_le _ (nodup_dedupFirst _)).trans (Nat.pow_le_pow_left hdeg 4) : _ ≤ Ts.length * X ^ 4).trans (Nat.mul_le_mul_right _ (by simpa [Ts] using hf))
    have hc1 : (stepsLinP (col4.length * (col4.length + 1) + (Ts.map List.length).sum + S.length * 30 + (pts.map SLP.size).sum + 1)).cost O ≤ (B_c X * (B_c X + 1) + B_f X * X ^ 4 + X ^ 4 * 30 + B_pts X + 1) * (K₀ * 3 ^ K₀) :=
      (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by have h1 := Nat.mul_le_mul hc (show col4.length + 1 ≤ B_c X + 1 by omega); have h2 := Nat.mul_le_mul_right 30 hS_le; omega))
    split_ifs with hSE
    · simp only [Prog.cost_pure', add_zero]; omega
    · rw [Prog.cost_bind]; set pairs := crossRatioSepPairs S ++ Ts.filterMap fun T => if listSetNe S T then some (S, T) else none
      have hn24 : nonIdPerms4.length ≤ 24 := by decide
      have hplen : pairs.length ≤ 25 + B_f X := by
        have hcr_len : (crossRatioSepPairs S).length ≤ 1 + nonIdPerms4.length := by unfold crossRatioSepPairs; simp only [show S.isEmpty = false from Bool.eq_false_iff.2 hSE, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil, zero_add]; exact Nat.add_le_add_left (List.length_filterMap_le _ _) 1
        have hfr_len : (Ts.filterMap fun T => if listSetNe S T then some (S, T) else none).length ≤ B_f X := (List.length_filterMap_le _ Ts).trans (by simpa [Ts] using hf)
        have : pairs.length = (crossRatioSepPairs S).length + (Ts.filterMap fun T => if listSetNe S T then some (S, T) else none).length := List.length_append; omega
      have hmp : maxPairLen pairs ≤ X ^ 4 := maxPairLen_le_of pairs fun p hp => by
        rcases List.mem_append.1 hp with hcr | hfr
        · simp only [crossRatioSepPairs, show S.isEmpty = false from Bool.eq_false_iff.2 hSE, Bool.false_eq_true, ↓reduceIte, List.cons_append, List.nil_append, List.mem_cons, List.mem_filterMap] at hcr
          rcases hcr with rfl | ⟨σ, _, hif⟩; exact ⟨hS_le, by simp⟩; split_ifs at hif; cases hif; exact ⟨hS_le, by simpa using hS_le⟩
        · obtain ⟨T, hT, hif⟩ := List.mem_filterMap.1 hfr; split_ifs at hif; cases hif; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hT; exact ⟨hS_le, (colTuple_len_le _ (nodup_dedupFirst _)).trans (Nat.pow_le_pow_left hdeg 4)⟩
      have h4 : f.natDegree ^ 4 ≤ X ^ 4 := Nat.pow_le_pow_left hdeg 4; have hTs_le : Ts.length ≤ B_f X := by simpa [Ts] using hf
      have hBase : inSize f a + f.natDegree ^ 4 + pairs.length + maxPairLen pairs + 4 + (Ts.length + 26) + 2 ≤ X + X ^ 4 + (25 + B_f X) + X ^ 4 + 4 + (B_f X + 26) + 2 := by rw [← hX]; omega
      have hc2 : (multilinearSepFamilyP f a 4 (Ts.length + 26) pairs).cost O ≤ Kfam * (X + X ^ 4 + (25 + B_f X) + X ^ 4 + 4 + (B_f X + 26) + 2) ^ Kfam := (hKfam f a 4 (Ts.length + 26) pairs).trans (Nat.mul_le_mul_left Kfam (Nat.pow_le_pow_left hBase Kfam))
      cases hm : (multilinearSepFamilyP f a 4 (Ts.length + 26) pairs).run O with
      | none => simp only [Prog.cost_pure', add_zero]; omega
      | some ws => simp only [Prog.cost_bind, Prog.cost_pure', add_zero]; have hmul3 : (ws.take pairs.length).length * (S.length + 1) ≤ (25 + B_f X) * (X ^ 4 + 1) := Nat.mul_le_mul ((List.length_take_le _ _).trans hplen) (by omega); have hc3 : (stepsLinP ((ws.take pairs.length).length * (S.length + 1) + (pts.map SLP.size).sum + 1)).cost O ≤ ((25 + B_f X) * (X ^ 4 + 1) + B_pts X + 1) * (K₀ * 3 ^ K₀) := (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right (K₀ * 3 ^ K₀) (by omega)); omega
end EvenCrossSpecs
end Proofs
end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

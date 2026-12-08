import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductSetup
import GaloisGroups.E2E.Primitive.PhaseD_AS.F1

/-!
# Slice-Aligned `PA-F1` Recognition (`PhaseB_PA_Cameron_F1.F1CompRecog`)
Reuses `ProductSetup`, `CartProdCore`, `PolyTools.graphComponentsP`, `PhaseD_AS.F1`, and `F1Algebra`
to recognize `IsPAF1Comp` (`cand.m ^ 8 < |H₀|`, `3 ≤ a`, `2 ≤ b`, `8 ≤ d ≤ √(2m)`, `4^d < m^4`),
with `f1_b2_reducible_is_cameron` and `f1_a_eq_two_card_le_pow_eight` structural certificates.
-/

set_option autoImplicit false
namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open scoped Polynomial

section ComputableDefs

/-- Verified `PA-F1` partition-system data recovered globally across all `cand.l` slices. -/
structure F1CompData (n : ℕ) (cand : CartProdCand n) where
  st : SliceTowerData n cand
  a_p : ℕ
  b_p : ℕ
  ha : 3 ≤ a_p
  hb : 2 ≤ b_p
  O_at : Fin cand.l → List (Fin 3 ↪ Fin cand.m)
  parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))
  hd_eq : ∀ c, (parts_at c).length = a_p * b_p
  rel : Fin cand.l → Fin cand.m → Fin (a_p * b_p) → Fin (a_p * b_p) → Bool

def f1SliceFilter {n : ℕ} {cand : CartProdCand n} (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (c : Fin cand.l) : List (Fin 3 ↪ Fin cand.m) :=
  O_glob.filterMap fun cp => if cp.1 == c then some cp.2 else none
def f1PairEnum {n : ℕ} (cand : CartProdCand n) (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)) :=
  O_glob.flatMap fun cp₁ => O_glob.filterMap fun cp₂ => if cp₁.1 == cp₂.1 && decide (cp₁.2 ≠ cp₂.2) then some (cp₁.1, cp₁.2, cp₂.2) else none
def f1PairSLP {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam : ℕ) (p : Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)) : SLP n :=
  (SExpr.add (coordTupleE cand c₀ 3 lam (p.1, p.2.1)) (SExpr.mul (.const ((lam : ℤ) ^ 3)) (coordTupleE cand c₀ 3 lam (p.1, p.2.2)))).toSLP
def f1GraphOfPairOrb {n : ℕ} (cand : CartProdCand n) (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m))) : GraphData :=
  ⟨O_glob.length, fun i j => let u := O_glob.get i; let v := O_glob.get j; decide (u.1 = v.1 ∧ ((u.1, u.2, v.2) ∈ blk ∨ (u.1, v.2, u.2) ∈ blk))⟩
def f1BlockSymFiberE {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam₀ : ℕ) (c₁ : ℕ) (c : Fin cand.l) (B : List (Fin 3 ↪ Fin cand.m)) : SExpr n :=
  SExpr.prodE (B.map fun ω => SExpr.sub (.const (c₁ : ℤ)) (coordTupleE cand c₀ 3 lam₀ (c, ω)))
def f1TripSLP {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) (lam₀ : ℕ) (c₁ : ℕ) (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (d lam : ℕ) (hd_eq : ∀ c, (parts_at c).length = d) (q : Fin cand.l × Fin cand.m × Fin d × Fin d) : SLP n :=
  let b1 := (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.1); let b2 := (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.2)
  (SExpr.add (coordFiberE cand c₀ q.1 q.2.1) (SExpr.add (SExpr.mul (.const (lam : ℤ)) (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1)) (SExpr.mul (.const ((lam * lam : ℕ) : ℤ)) (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2)))).toSLP
def f1PartsAt {n : ℕ} {cand : CartProdCand n} (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (comps : List (List (Fin O_glob.length))) (c : Fin cand.l) : List (List (Fin 3 ↪ Fin cand.m)) :=
  comps.filterMap fun B => match B.head? with | none => none | some idx => if (O_glob.get idx).1 == c then some (B.map fun j => (O_glob.get j).2) else none
def f1CheckParams {n : ℕ} (cand : CartProdCand n) (st : SliceTowerData n cand) (O_at : Fin cand.l → List (Fin 3 ↪ Fin cand.m)) (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (d : ℕ) (hd_eq : ∀ c, (parts_at c).length = d) (O₁ : List (Fin cand.l × Fin cand.m × Fin d × Fin d)) : Option (F1CompData n cand) :=
  ((List.range (d + 1)).flatMap fun a => (List.range (d + 1)).map fun b => (a, b)).findSome? fun (p : ℕ × ℕ) =>
    if h : 3 ≤ p.1 ∧ 2 ≤ p.2 ∧ p.1 * p.2 = d ∧ d.factorial = cand.m * (p.1.factorial ^ p.2 * p.2.factorial) then
      let rel : Fin cand.l → Fin cand.m → Fin (p.1 * p.2) → Fin (p.1 * p.2) → Bool := fun c x j₁ j₂ => (j₁ == j₂) || decide ((c, x, Fin.cast h.2.2.1 j₁, Fin.cast h.2.2.1 j₂) ∈ O₁)
      if (List.finRange cand.l).all fun c => ((List.finRange cand.m).all fun x => isEquivPartitionAB (rel c x) p.1 p.2) && ((List.finRange cand.m).map fun x => canonClasses (rel c x)).Nodup
      then some ⟨st, p.1, p.2, h.1, h.2.1, O_at, parts_at, fun c => (hd_eq c).trans h.2.2.1.symm, rel⟩ else none
    else none

/-- Global `PA-F1` recognizer across all `cand.l` slices (`cand.m ^ 8 < |H₀|`). Uncharged local steps: enumeration/`canonClasses` check (`stepsLinP`). -/
def paF1CompRecogP (f : ℤ[X]) (a : List (ℚ × ℚ)) (cand : CartProdCand f.natDegree) : GProg (Option (F1CompData f.natDegree cand)) := do
  if ¬ 0 < f.natDegree then pure none else
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  match ← buildSliceTowerP f a cand with
  | none => pure none
  | some st =>
  match ← sliceLandauCompP f a cand st c₀ (cand.m ^ 8) with
  | some _ => pure none
  | none =>
  let Ω₃ := coordTupleEnum cand.l cand.m 3; let N₃ := Ω₃.length
  match ← firstSomeLabResP f a N₃ (N₃ * 4 * (f.natDegree + 1) + 1) ((List.range (N₃ ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx)) with
  | none => pure none
  | some (lam₀, R₃, b₃) =>
  let raw₃ ← resFactorOrbitsP R₃ b₃ N₃
  let cands₃ := (filterFinOrbs Ω₃.get (fun _ => true) id raw₃).filter fun O_glob => let d0 := (f1SliceFilter (cand := cand) O_glob c₀).length; 8 ≤ d0 && (List.finRange cand.l).all fun c => (f1SliceFilter (cand := cand) O_glob c).length == d0
  firstSomeM (fun O_glob => do
    let O_at := f1SliceFilter (cand := cand) O_glob; let P_glob := f1PairEnum cand O_glob; let N₂ := P_glob.length
    if N₂ == 0 then pure none else
    match ← firstSomeOrbitsFilterP f a N₂ (N₂ * 7 * (f.natDegree + 1) + 1) ((List.range (N₂ ^ 2 * 6 + 1)).map (· + 1)) (fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) P_glob.get (fun _ => true) id with
    | none => pure none
    | some pairOrbs =>
    firstSomeM (fun blk => do
      let comps : List (List (Fin O_glob.length)) ← graphComponentsP (f1GraphOfPairOrb cand O_glob blk); let parts_at := f1PartsAt O_glob comps; let d := (parts_at c₀).length
      if hd : !(8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧ (List.finRange cand.l).all (fun c => decide ((parts_at c).length = d) && validBlockPartsB (O_at c) (parts_at c))) then pure none else
      have hd' : 8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧ (List.finRange cand.l).all (fun c => decide ((parts_at c).length = d) && validBlockPartsB (O_at c) (parts_at c)) = true := (by simpa using hd)
      have hd_eq : ∀ c, (parts_at c).length = d := fun c => (by have h := List.all_eq_true.1 hd'.2.2 c (List.mem_finRange c); simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)
      let P_all := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun j => (c, j); let Np := P_all.length
      match ← firstSomeLabResP f a Np (Np * (O_glob.length * 4 + 1) * (f.natDegree + 1) + 1) ((List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1)) (fun c₁ idx => let cj := P_all.get idx; (f1BlockSymFiberE cand st.tower.c₀ lam₀ c₁ cj.1 ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2))).toSLP) with
      | none => pure none
      | some (c₁, _, _) =>
      let T_all := (List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂); let Nt := T_all.length
      match ← firstSomeOrbitsFilterP f a Nt (Nt * (O_glob.length * 4 + 2) * (f.natDegree + 1) + 1) ((List.range (Nt ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => f1TripSLP cand st.tower.c₀ lam₀ c₁ parts_at d lam hd_eq (T_all.get idx)) T_all.get (fun _ => true) id with
      | none => pure none
      | some tripOrbs => do stepsLinP (tripOrbs.length * (cand.l * cand.m * d * d + 1) + 1); pure (tripOrbs.findSome? fun O₁ => f1CheckParams cand st O_at parts_at d hd_eq O₁)) pairOrbs) cands₃

#assert_computable GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.paF1CompRecogP
end ComputableDefs

noncomputable section Proofs
local macro "polyB_auto" : tactic => `(tactic| repeat first | assumption | exact polyB_id | exact polyB_const _ | apply polyB_add | apply polyB_mul | apply polyB_pow | apply polyB_cbd)
section BridgeCerts

/-- Reducible `b = 2` Cameron bridge wrapping `F1Algebra.f1_b2_reducible_is_cameron`. -/
theorem paF1_b2_reducible_cameron_cert (hAut : AutAlternating) (hPrimLit : PrimitiveLiterature) {f : ℤ[X]} {ℓ : Labelling f} (hprim : IsPrimitiveGal f) {a l : ℕ} (ha : 3 ≤ a) (hl : 2 ≤ l) (x₀ : Fin (a * 2)) (ι : Fin f.natDegree ≃ (Fin l → Equipartition a 2 (a * 2)))
    (hTop : (GalLab f ℓ).map (permCongrHom ι).toMonoidHom ≤ productGroup ((MulAction.stabilizer (Perm (Fin (a * 2))) x₀).map (partActHom a 2 (a * 2))) l) (c₀ : Fin l) (hord : Nat.card (Equipartition a 2 (a * 2)) ^ 8 < Nat.card (prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀))
    (htransRest : IsPretransitive (((prodCompGroup ((GalLab f ℓ).map (permCongrHom ι).toMonoidHom) c₀).comap ((partActHom a 2 (a * 2)).comp (MulAction.stabilizer (Perm (Fin (a * 2))) x₀).subtype)).map (stabPtRestrict x₀)) (Fin (a * 2 - 1))) :
    IsCameron (GalLab f ℓ) (a * 2 - 1) (a - 1) l ∧ IsCameronGroup (GalLab f ℓ) := f1_b2_reducible_is_cameron hAut hPrimLit hprim ha hl x₀ ι hTop c₀ hord htransRest

/-- Small-parameter `a = 2` cutoff (`|S_{2b}| ≤ m^8`) wrapping `F1Algebra.f1_a_eq_two_card_le_pow_eight`. -/
theorem paF1_cutoff_a_eq_two {b : ℕ} (hb : 2 ≤ b) : let m := Nat.card (Equipartition 2 b (2 * b)); Nat.card (Perm (Fin (2 * b))) ≤ m ^ 8 := (f1_a_eq_two_card_le_pow_eight hb).1

theorem f1_mem_coordCompGroup {n : ℕ} (cand : CartProdCand n) (G : Subgroup (Perm (Fin n))) (c : Fin cand.l) (σ : Perm (Fin cand.m)) :
    σ ∈ PhaseA_TW_HC_CD.coordCompGroup cand G c ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ G ∧ w.right c = c ∧ w.left c = σ := mem_coordCompGroup cand G c σ

theorem paF1_glob_top_of_slice0 {n : ℕ} {cand : CartProdCand n} {G : Subgroup (Perm (Fin n))} (hprim : IsPreprimitive G (Fin n)) (hle : G ≤ cand.wrToPerm.range) (c₀ : Fin cand.l) :
    ∃ π_c : Fin cand.l → Perm (Fin cand.m), π_c c₀ = 1 ∧ let H₀ := PhaseA_TW_HC_CD.coordCompGroup cand G c₀; let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm)
      G.map (permCongrHom ι_glob).toMonoidHom ≤ productGroup H₀ cand.l ∧ (∀ c, prodCompGroup (G.map (permCongrHom ι_glob).toMonoidHom) c = H₀) ∧ ∀ i j : Fin cand.l, ∃ g ∈ G.map (permCongrHom ι_glob).toMonoidHom, ∃ τ : Perm (Fin cand.l), ∃ σ : Fin cand.l → Perm (Fin cand.m), (∀ z l, g z (τ l) = σ l (z l)) ∧ τ i = j := by
  classical
  let _instN : Nontrivial (Fin cand.m) := ⟨⟨⟨0, by have := cand.hm; omega⟩, ⟨1, by have := cand.hm; omega⟩, by simp [Fin.ext_iff]⟩⟩; let G'' := G.map (permCongrHom cand.coordVecEquiv).toMonoidHom
  have : IsPreprimitive G'' (Fin cand.l → Fin cand.m) := isPreprimitive_map_permCongr cand.coordVecEquiv hprim
  have hG''_wr : G'' ≤ wreathProd (Fin cand.m) cand.l := by rintro _ ⟨g, hgG, rfl⟩; obtain ⟨w, hw⟩ := hle hgG; rw [← hw]; exact mem_wreathProd.2 ⟨w.right, fun i => w.left (w.right i), fun z i => by simp [CartProdCand.wrToPerm, permCongrHom, Equiv.permCongr_apply, vecHom_apply, vecAct]⟩
  choose gC hgC τC σC hfC hτC using fun c : Fin cand.l => top_transitive_of_isPreprimitive (G := G'') (fun g hg => mem_wreathProd.1 (hG''_wr hg)) c₀ c
  let π_c : Fin cand.l → Perm (Fin cand.m) := fun c => if c = c₀ then 1 else σC c c₀; let gC' := fun c => if c = c₀ then 1 else gC c; let τC' := fun c => if c = c₀ then 1 else τC c; let σC' := fun c => if c = c₀ then 1 else σC c
  have hgC' : ∀ c, gC' c ∈ G'' := fun c => by dsimp [gC']; split_ifs; exact G''.one_mem; exact hgC c
  have hfC' : ∀ c z i, gC' c z (τC' c i) = σC' c i (z i) := fun c z i => by dsimp [gC', τC', σC']; split_ifs; rfl; exact hfC c z i
  have hτC' : ∀ c, τC' c c₀ = c := fun c => by dsimp [τC']; split_ifs with h; exact h.symm; exact hτC c
  have hπ_conj : ∀ (c₁ c₂ : Fin cand.l) {g : Perm (Fin cand.l → Fin cand.m)}, g ∈ G'' → ∀ {τ : Perm (Fin cand.l)} {ρ : Fin cand.l → Perm (Fin cand.m)}, (∀ z i, g z (τ i) = ρ i (z i)) → τ c₁ = c₂ → (π_c c₂)⁻¹ * ρ c₁ * π_c c₁ ∈ PhaseA_TW_HC_CD.coordCompGroup cand G c₀ := fun c₁ c₂ {g} hg {τ ρ} hf hτ => by
    rw [coordCompGroup_eq_prodCompGroup cand hle c₀]; refine ⟨(gC' c₂)⁻¹ * g * gC' c₁, G''.mul_mem (G''.mul_mem (G''.inv_mem (hgC' c₂)) hg) (hgC' c₁), (τC' c₂)⁻¹ * τ * τC' c₁, fun i => (σC' c₂ ((τC' c₂)⁻¹ (τ (τC' c₁ i))))⁻¹ * ρ (τC' c₁ i) * σC' c₁ i, fun z i => ?_, ?_, ?_⟩
    · have h1 := hfC' c₁ z i; have h2 := hf (gC' c₁ z) (τC' c₁ i); have h3 := hfC' c₂ ((gC' c₂)⁻¹ (g (gC' c₁ z))) ((τC' c₂)⁻¹ (τ (τC' c₁ i))); change (gC' c₂ ((gC' c₂).symm _)) (τC' c₂ ((τC' c₂).symm _)) = _ at h3; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h3; have h4 := congrArg (fun u => (σC' c₂ ((τC' c₂)⁻¹ (τ (τC' c₁ i))))⁻¹ u) h3; change _ = (σC' c₂ _).symm ((σC' c₂ _) _) at h4; rw [Equiv.symm_apply_apply] at h4; simpa [Perm.mul_apply, h1, h2] using h4.symm
    · change (τC' c₂)⁻¹ (τ (τC' c₁ c₀)) = c₀; rw [hτC', hτ, Perm.inv_eq_iff_eq]; exact (hτC' c₂).symm
    · have hc2 : (τC' c₂)⁻¹ c₂ = c₀ := (by rw [Perm.inv_eq_iff_eq]; exact (hτC' c₂).symm); dsimp only; rw [hτC', hτ, hc2]; simp only [π_c, σC']; split_ifs <;> simp
  let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm); refine ⟨π_c, by dsimp [π_c]; split_ifs <;> [rfl; contradiction], ?_, fun c => ?_, fun i j => ?_⟩
  · rintro _ ⟨g, hgG, rfl⟩; obtain ⟨τ', ρ', hf'⟩ := mem_wreathProd.1 (hG''_wr ⟨g, hgG, rfl⟩); refine ⟨τ', fun c => (π_c (τ' c))⁻¹ * ρ' c * π_c c, fun c => hπ_conj c (τ' c) ⟨g, hgG, rfl⟩ hf' rfl, fun z c => ?_⟩; have h1 := hf' (fun k => π_c k (z k)) c; change (π_c (τ' c))⁻¹ ((cand.coordVecEquiv.permCongrHom.toMonoidHom g) (fun k => π_c k (z k)) (τ' c)) = _; rw [h1]; rfl
  · apply le_antisymm
    · rintro _ ⟨_, ⟨g, hgG, rfl⟩, τ, ρ, hf, hτ, rfl⟩; have hres := hπ_conj c c ⟨g, hgG, rfl⟩ (fun z j => by have h1 := hf (fun k => (π_c k)⁻¹ (z k)) j; change (π_c (τ j))⁻¹ ((cand.coordVecEquiv.permCongrHom.toMonoidHom g) (fun k => (π_c k * (π_c k)⁻¹) (z k)) (τ j)) = ρ j ((π_c j)⁻¹ (z j)) at h1; simp only [mul_inv_cancel, Perm.one_apply] at h1; simpa [Perm.mul_apply] using congrArg (π_c (τ j)) h1) hτ (ρ := fun j => π_c (τ j) * ρ j * (π_c j)⁻¹); rw [hτ] at hres; simpa [mul_assoc] using hres
    · intro h hh; rw [coordCompGroup_eq_prodCompGroup cand hle c₀] at hh; obtain ⟨g, hgG, τ, ρ, hf, hτ, rfl⟩ := hh; refine ⟨permCongrHom (Equiv.piCongrRight fun k => (π_c k).symm) (gC' c * g * (gC' c)⁻¹), by obtain ⟨g0, hg0, hg0_eq⟩ := G''.mul_mem (G''.mul_mem (hgC' c) hgG) (G''.inv_mem (hgC' c)); exact ⟨g0, hg0, by rw [← hg0_eq]; ext z; simp [permCongrHom, Equiv.permCongr_apply]⟩, τC' c * τ * (τC' c)⁻¹, fun i => (π_c ((τC' c * τ * (τC' c)⁻¹) i))⁻¹ * (σC' c (τ ((τC' c)⁻¹ i)) * ρ ((τC' c)⁻¹ i) * (σC' c ((τC' c)⁻¹ i))⁻¹) * π_c i, fun z j => ?_, ?_, ?_⟩
      · have h1 := congrArg (fun u => (σC' c ((τC' c)⁻¹ j))⁻¹ u) (hfC' c ((gC' c)⁻¹ (fun k => π_c k (z k))) ((τC' c)⁻¹ j)); change (σC' c _).symm ((gC' c ((gC' c).symm _)) (τC' c ((τC' c).symm _))) = (σC' c _).symm ((σC' c _) _) at h1; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply] at h1; change (π_c ((τC' c) (τ ((τC' c)⁻¹ j))))⁻¹ ((gC' c) (g ((gC' c)⁻¹ (fun k => π_c k (z k)))) ((τC' c) (τ ((τC' c)⁻¹ j)))) = _; rw [hfC' c, hf _ _, ← h1]; rfl
      · change τC' c (τ ((τC' c)⁻¹ c)) = c; rw [show (τC' c)⁻¹ c = c₀ from by rw [Perm.inv_eq_iff_eq]; exact (hτC' c).symm, hτ, hτC']
      · have hi : (τC' c)⁻¹ c = c₀ := (by rw [Perm.inv_eq_iff_eq]; exact (hτC' c).symm); have hc_fix : (τC' c * τ * (τC' c)⁻¹) c = c := (by change τC' c (τ ((τC' c)⁻¹ c)) = c; rw [hi, hτ, hτC']); dsimp only; rw [hc_fix, hi, hτ]; by_cases hc : c = c₀ <;> simp [π_c, σC', hc]; group
  · obtain ⟨g, hgG, τ, ρ, hf, hτ⟩ := top_transitive_of_isPreprimitive (G := G'') (fun g hg => mem_wreathProd.1 (hG''_wr hg)) i j; obtain ⟨g0, hg0, rfl⟩ := hgG; refine ⟨permCongrHom (Equiv.piCongrRight fun k => (π_c k).symm) (permCongrHom cand.coordVecEquiv g0), ⟨g0, hg0, by ext z; simp [permCongrHom, Equiv.permCongr_apply]⟩, τ, fun k => (π_c (τ k))⁻¹ * ρ k * π_c k, fun z k => ?_, hτ⟩; have := hf (fun u => π_c u (z u)) k; change (π_c (τ k))⁻¹ ((cand.coordVecEquiv.permCongrHom.toMonoidHom g0) (fun u => π_c u (z u)) (τ k)) = _; rw [this]; rfl

theorem paF1_socle_in_base (hAut : AutAlternating) (hPrimLit : PrimitiveLiterature) {a b l : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hl : 2 ≤ l) (hd8 : 8 ≤ a * b)
    {G'' : Subgroup (Perm (Fin l → Equipartition a b (a * b)))} (hprim : IsPreprimitive G'' (Fin l → Equipartition a b (a * b))) {H_d : Subgroup (Perm (Fin (a * b)))} (hAlt : alternatingGroup (Fin (a * b)) ≤ H_d)
    (hTop : G'' ≤ productGroup (H_d.map (partActHom a b (a * b))) l) (hComp : ∀ c, prodCompGroup G'' c = H_d.map (partActHom a b (a * b))) : baseGroup ((alternatingGroup (Fin (a * b))).map (partActHom a b (a * b))) l ≤ G'' := by
  classical
  let d := a * b; have hcard2 : 2 ≤ Fintype.card (Equipartition a b d) := (by have := card_le_equipartition ha hb (rfl : d = a * b); dsimp [d] at this ⊢; nlinarith); have hntE : Nontrivial (Equipartition a b d) := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  have _ : Nontrivial (Fin l → Equipartition a b d) := by obtain ⟨e1, e2, he12⟩ := exists_pair_ne (Equipartition a b d); exact ⟨⟨fun _ => e1, fun _ => e2, fun h => he12 (congrFun h ⟨0, by omega⟩)⟩⟩
  have _ : Nontrivial G'' := by obtain ⟨u, v, huv⟩ := exists_pair_ne (Fin l → Equipartition a b d); obtain ⟨g, hg⟩ := hprim.1.exists_smul_eq u v; exact ⟨⟨1, g, fun h => huv (by simpa [← h] using hg)⟩⟩
  have hph_inj := partActHom_injective ha hb (rfl : d = a * b); let baseAlt := baseGroup ((alternatingGroup (Fin d)).map (partActHom a b d)) l; have hG''_top : G'' ≤ productGroup (partActHom a b d).range l := hTop.trans (productGroup_mono (Subgroup.map_le_range (partActHom a b d) H_d) l)
  obtain ⟨N₀, hN₀_min⟩ := exists_minimalNormal_of_nontrivial (G := G''); have hN₀_trans : MulAction.IsPretransitive (N₀.map G''.subtype) (Fin l → Equipartition a b d) := isPretransitive_of_minimalNormal hprim hN₀_min; have hN₀_baseTop := hPrimLit.bpsSocleInBase (Equipartition a b d) (partActHom a b d).range l G'' hcard2 hl hG''_top N₀ hN₀_min hN₀_trans
  let ePH : Perm (Fin d) ≃* (partActHom a b d).range := MulEquiv.ofBijective (partActHom a b d).rangeRestrict ⟨fun _ _ h => hph_inj (congrArg Subtype.val h), (partActHom a b d).rangeRestrict_surjective⟩
  let toPerm : N₀ →* (Fin l → Perm (Fin d)) := (MulEquiv.piCongrRight fun _ => ePH.symm).toMonoidHom.comp ((baseGroupEquivPi (partActHom a b d).range).toMonoidHom.comp (MonoidHom.codRestrict (G''.subtype.comp N₀.subtype) _ fun x => hN₀_baseTop ⟨x.1, x.2, rfl⟩))
  have htoPerm_eval : ∀ x : N₀, baseHom (Equipartition a b d) l (fun j => partActHom a b d (toPerm x j)) = x.1.1 := fun x => by have h1 := congrArg Subtype.val ((baseGroupEquivPi (partActHom a b d).range).symm_apply_apply ⟨x.1.1, hN₀_baseTop ⟨x.1, x.2, rfl⟩⟩); rw [← h1]; congr 1; funext j; exact congrArg Subtype.val (ePH.apply_symm_apply _)
  have hN₀_projA : ∀ c : Fin l, ∀ x ∈ alternatingGroup (Fin d), ∃ g : N₀, toPerm g c = x := fun c => by
    let πc : Subgroup (Perm (Fin d)) := ((Pi.evalMonoidHom (fun _ : Fin l => Perm (Fin d)) c).comp toPerm).range
    have hπc_norm : ∀ h ∈ alternatingGroup (Fin d), ∀ x₀ ∈ πc, h * x₀ * h⁻¹ ∈ πc := fun h hhA x₀ ⟨x, hx⟩ => by subst hx; obtain ⟨g, hgG, τ, ρ, hf, hτc, hρc⟩ := (hComp c).symm ▸ Subgroup.mem_map.2 ⟨h, hAlt hhA, rfl⟩; let gx : G'' := ⟨g, hgG⟩ * x.1 * ⟨g, hgG⟩⁻¹; have hconj : gx ∈ N₀ := hN₀_min.1.conj_mem x.1 x.2 ⟨g, hgG⟩; refine ⟨⟨gx, hconj⟩, hph_inj ?_⟩; have hinv : τ⁻¹ c = c := (by rw [Perm.inv_eq_iff_eq]; exact hτc.symm); have hbe : baseHom (Equipartition a b d) l (fun j => ρ (τ⁻¹ j) * partActHom a b d (toPerm x (τ⁻¹ j)) * (ρ (τ⁻¹ j))⁻¹) = gx.1 := (by rw [← baseHom_conj_productForm (σ := fun j => partActHom a b d (toPerm x j)) hf, htoPerm_eval x]; rfl); have heq := baseGroupEquivPi_eval (partActHom a b d).range ⟨gx.1, hN₀_baseTop ⟨gx, hconj, rfl⟩⟩ _ hbe c; have hlhs : partActHom a b d (((Pi.evalMonoidHom (fun _ : Fin l => Perm (Fin d)) c).comp toPerm) ⟨gx, hconj⟩) = ((baseGroupEquivPi (partActHom a b d).range ⟨gx.1, hN₀_baseTop ⟨gx, hconj, rfl⟩⟩ c) : Perm (Equipartition a b d)) := congrArg Subtype.val (ePH.apply_symm_apply _); rw [hlhs, heq, hinv, hρc]; dsimp only [d]; simp only [map_mul, map_inv, MonoidHom.comp_apply, Pi.evalMonoidHom_apply]
    have hπc_ne : πc ≠ ⊥ := fun hbot => by obtain ⟨u, v, huv⟩ := exists_pair_ne (Equipartition a b d); obtain ⟨⟨_, ⟨x, hx, rfl⟩⟩, hguv⟩ := hN₀_trans.exists_smul_eq (fun _ : Fin l => u) (fun _ : Fin l => v); have h1 : toPerm ⟨x, hx⟩ c = 1 := Subgroup.mem_bot.1 (hbot ▸ (⟨⟨x, hx⟩, rfl⟩ : _ ∈ πc)); have h2 := congrFun hguv c; change x.1 (fun _ => u) c = v at h2; rw [← htoPerm_eval ⟨x, hx⟩, baseHom_apply, h1, map_one, Perm.one_apply] at h2; exact huv h2
    exact fun x hx => alternating_le_of_normal (by rw [Fintype.card_fin]; dsimp [d]; omega) le_rfl hπc_norm hπc_ne hx
  have hN₀_baseA : N₀.map G''.subtype ≤ baseAlt := by
    let K₀ : Subgroup G'' := (N₀.map G''.subtype ⊓ baseAlt).subgroupOf G''
    have hK₀_norm : K₀.Normal := by
      constructor; intro n hn g
      obtain ⟨⟨n₀, hn₀, hneq⟩, hnA⟩ := hn
      have hn_eq : n₀ = n := Subtype.ext hneq
      rw [hn_eq] at hn₀
      refine ⟨⟨g * n * g⁻¹, hN₀_min.1.conj_mem n hn₀ g, rfl⟩, ?_⟩
      obtain ⟨σ, hσ, hσeq⟩ := mem_baseGroup.1 hnA
      obtain ⟨τ, ρ, hρ, hf⟩ := hG''_top g.2
      have hconj_eq := baseHom_conj_productForm (σ := σ) hf
      rw [hσeq] at hconj_eq
      refine mem_baseGroup.2 ⟨fun j => ρ (τ⁻¹ j) * σ (τ⁻¹ j) * (ρ (τ⁻¹ j))⁻¹, (fun j => by
        obtain ⟨π, hπ⟩ := hρ (τ⁻¹ j); obtain ⟨x, hxA, hx⟩ := hσ (τ⁻¹ j)
        exact ⟨π * x * π⁻¹, (inferInstance : (alternatingGroup _).Normal).conj_mem x hxA π, by rw [map_mul, map_mul, map_inv, hπ, hx]⟩), hconj_eq.symm⟩
    rcases hN₀_min.2.2 K₀ hK₀_norm (fun x hx => by obtain ⟨⟨y, hy, hyx⟩, _⟩ := hx; rwa [← Subtype.ext hyx]) with hbot | htop
    · exfalso; let sgnMap : N₀ →* (Fin l → ℤˣ) := ⟨⟨fun x j => Perm.sign (toPerm x j), funext fun _ => by simp⟩, fun _ _ => funext fun _ => by simp⟩; have hsgn_inj : Function.Injective sgnMap := (injective_iff_map_eq_one sgnMap).2 fun x hx => Subtype.ext (by have hxK : x.1 ∈ K₀ := ⟨⟨x.1, x.2, rfl⟩, mem_baseGroup.2 ⟨fun j => partActHom a b d (toPerm x j), fun j => ⟨toPerm x j, Perm.mem_alternatingGroup.2 (congrFun hx j), rfl⟩, htoPerm_eval x⟩⟩; rw [hbot, Subgroup.mem_bot] at hxK; exact hxK); obtain ⟨c1, c2, hc12⟩ := alternating_nonabelian (m := d) (by dsimp [d]; omega); let c₀ : Fin l := ⟨0, by omega⟩; obtain ⟨x₁, hx₁⟩ := hN₀_projA c₀ c1.1 c1.2; obtain ⟨x₂, hx₂⟩ := hN₀_projA c₀ c2.1 c2.2; exact hc12 (Subtype.ext (by simpa [hx₁, hx₂] using congrFun (congrArg toPerm (@hsgn_inj (x₁ * x₂) (x₂ * x₁) (by rw [map_mul, map_mul, mul_comm]))) c₀))
    · rintro _ ⟨x, hxN, rfl⟩; exact (htop.symm ▸ hxN).2
  let embA : (Fin l → alternatingGroup (Fin d)) →* Perm (Fin l → Equipartition a b d) := (baseHom (Equipartition a b d) l).comp ⟨⟨fun f j => partActHom a b d (f j).1, funext fun _ => map_one _⟩, fun _ _ => funext fun _ => map_mul _ _ _⟩
  let M : Subgroup (Fin l → alternatingGroup (Fin d)) := (N₀.map G''.subtype).comap embA
  have hM_surj : ∀ c : Fin l, ∀ x : alternatingGroup (Fin d), ∃ m ∈ M, m c = x := fun c x => by obtain ⟨g, hg⟩ := hN₀_projA c x.1 x.2; obtain ⟨ρ, hρ, hρeq⟩ := mem_baseGroup.1 (hN₀_baseA ⟨g.1, g.2, rfl⟩); choose y hyA hy using hρ; exact ⟨fun j => ⟨y j, hyA j⟩, by change embA _ ∈ N₀.map G''.subtype; rw [show (embA fun j => ⟨y j, hyA j⟩) = g.1.1 from (congrArg (baseHom (Equipartition a b d) l) (funext hy)).trans hρeq]; exact ⟨g.1, g.2, rfl⟩, Subtype.ext (hph_inj ((hy c).trans ((congrFun (baseHom_injective (hρeq.trans (htoPerm_eval g).symm)) c).trans (congrArg (partActHom a b d) hg))))⟩
  have : IsSimpleGroup (alternatingGroup (Fin d)) := alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; dsimp [d]; omega)
  have hM_nolink : ∀ c₁ c₂ : Fin l, c₁ ≠ c₂ → ¬ ∃ φ : alternatingGroup (Fin d) ≃* alternatingGroup (Fin d), ∀ m ∈ M, m c₂ = φ (m c₁) := by
    rintro c₁ c₂ hne ⟨φ, hφ⟩; obtain ⟨π, hπ⟩ := hAut d (by dsimp [d]; omega) (by dsimp [d]; omega) φ; let P₀ := baseEquipartitionAB a b (by omega) (by omega); let P₁ := partAct π P₀; obtain ⟨P₃, hP₃⟩ := exists_ne P₁; obtain ⟨⟨g, hgN⟩, hgz⟩ := hN₀_trans.exists_smul_eq (Function.update (fun _ : Fin l => P₀) c₂ P₁) (Function.update (fun _ : Fin l => P₀) c₂ P₃); obtain ⟨ρ, hρ, rfl⟩ := mem_baseGroup.1 (hN₀_baseA hgN); choose y hyA hy using hρ
    have hmM_eq : embA (fun j => ⟨y j, hyA j⟩) = baseHom (Equipartition a b d) l ρ := congrArg (baseHom (Equipartition a b d) l) (funext hy)
    have hmM : (fun j => ⟨y j, hyA j⟩) ∈ M := by change embA _ ∈ N₀.map G''.subtype; rw [hmM_eq]; exact hgN
    have hy2 : y c₂ = π * y c₁ * π⁻¹ := (congrArg Subtype.val (hφ _ hmM)).trans (hπ ⟨y c₁, hyA c₁⟩); have hc1 : partAct (y c₁) P₀ = P₀ := (by simpa [Function.update_of_ne hne, ← hy c₁, partActHom] using congrFun hgz c₁); have hc2 : partAct (y c₂) P₁ = P₃ := (by simpa [← hy c₂, partActHom] using congrFun hgz c₂)
    have hGoal : partAct (y c₂) P₁ = P₁ := by
      rw [hy2]; dsimp only [P₁]
      change (partActHom a b d (π * y c₁ * π⁻¹)) (partActHom a b d π P₀) = partActHom a b d π P₀
      simp only [map_mul, map_inv, Perm.mul_apply]
      rw [show (partActHom a b d π)⁻¹ (partActHom a b d π P₀) = P₀ from by rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]]
      change partActHom a b d π (partAct (y c₁) P₀) = partActHom a b d π P₀
      rw [hc1]
    exact hP₃ (hc2.symm.trans hGoal)
  have hM_top : M = ⊤ := subdirect_eq_top_of_not_linked (alternatingGroup_nonabelian (k := d) (by dsimp [d]; omega)) M hM_surj hM_nolink
  intro g hg; obtain ⟨ρ, hρ, rfl⟩ := mem_baseGroup.1 hg; choose y hyA hy using hρ; obtain ⟨x, -, hx⟩ := (show (fun j => ⟨y j, hyA j⟩) ∈ M by rw [hM_top]; exact by simp); have hbase : baseHom (Equipartition a b d) l ρ = embA (fun j => ⟨y j, hyA j⟩) := congrArg (baseHom (Equipartition a b d) l) (funext fun j => (hy j).symm); dsimp only [d] at hbase ⊢; rw [hbase, ← hx]; exact x.2

end BridgeCerts
section OrbitAndEquivHelpers

theorem f1_nodup_eraseDups {α : Type*} [BEq α] [LawfulBEq α] : ∀ n : ℕ, ∀ l : List α, l.length ≤ n → l.eraseDups.Nodup
  | 0, [], _ => List.nodup_nil | 0, _ :: _, h => by simp at h | _ + 1, [], _ => List.nodup_nil
  | n + 1, a :: as, h => by rw [List.eraseDups_cons, List.nodup_cons]; exact ⟨fun ha => by rw [List.mem_eraseDups, List.mem_filter] at ha; simp at ha, f1_nodup_eraseDups n _ (Nat.le_trans (List.length_filter_le _ _) (by simp at h; omega))⟩

theorem mem_filterFinOrbs_all {N : ℕ} {α : Type} [DecidableEq α] {elem : Fin N → α} {raw : List (List (Fin N))} {O : List α} (hO : O ∈ filterFinOrbs elem (fun _ => true) id raw) : ∃ B ∈ raw, O = B.map elem := by
  obtain ⟨hm, -⟩ := List.mem_filter.1 hO; obtain ⟨B, hB, rfl⟩ := List.mem_map.1 hm; exact ⟨B, hB, by induction B <;> simp⟩

theorem f1_wr_equivar_stable {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {γ : Type} [DecidableEq γ] (Ω : List γ) (hnd : Ω.Nodup) (actWr : Wr cand.m cand.l → γ → γ) (h1 : ∀ x ∈ Ω, actWr 1 x = x)
    (hmul : ∀ w₁ w₂, cand.wrToPerm w₁ ∈ GalLab f ℓ → cand.wrToPerm w₂ ∈ GalLab f ℓ → ∀ x ∈ Ω, actWr (w₁ * w₂) x = actWr w₁ (actWr w₂ x)) (hmem : ∀ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ → ∀ x ∈ Ω, actWr w x ∈ Ω) (E : Fin Ω.length → SLP f.natDegree)
    (hrel : ∀ w : Wr cand.m cand.l, ∀ hw : cand.wrToPerm w ∈ GalLab f ℓ, ∀ i : Fin Ω.length, slpVal ℓ ((E i).relabel (cand.wrToPerm w)) = slpVal ℓ (E ⟨Ω.idxOf (actWr w (Ω.get i)), List.idxOf_lt_length_of_mem (hmem w hw _ (List.get_mem _ _))⟩)) :
    ∃ act : Perm (Fin f.natDegree) → Fin Ω.length → Fin Ω.length, (∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((E j).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (E j)) ∧ Core.Equivariant ℓ act (fun j => (E j).toMvPolynomial) ∧ (∀ i j : Fin Ω.length, (∃ π ∈ GalLab f ℓ, act π i = j) ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ actWr w (Ω.get i) = Ω.get j) := by
  classical
  have hgood : ∀ w, cand.wrToPerm w ∈ GalLab f ℓ → ∀ x ∈ Ω, actWr w x ∈ Ω ∧ ∀ y ∈ Ω, actWr w x = actWr w y → x = y := fun w hw x hx => ⟨hmem w hw x hx, fun y hy hxy => by have hw' : cand.wrToPerm w⁻¹ ∈ GalLab f ℓ := (by rw [map_inv]; exact (GalLab f ℓ).inv_mem hw); have := congrArg (actWr w⁻¹) hxy; rw [← hmul w⁻¹ w hw' hw x hx, ← hmul w⁻¹ w hw' hw y hy, inv_mul_cancel, h1 x hx, h1 y hy] at this; exact this⟩
  let permWr : Wr cand.m cand.l → Perm (Fin Ω.length) := fun w => if hw : ∀ x ∈ Ω, actWr w x ∈ Ω ∧ ∀ y ∈ Ω, actWr w x = actWr w y → x = y then Equiv.ofBijective (fun i => ⟨Ω.idxOf (actWr w (Ω.get i)), List.idxOf_lt_length_of_mem (hw _ (List.get_mem _ _)).1⟩) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => hnd.get_inj_iff.1 ((hw _ (List.get_mem Ω i)).2 _ (List.get_mem Ω j) (by have hi_lt := List.idxOf_lt_length_of_mem (hw _ (List.get_mem Ω i)).1; have hj_lt := List.idxOf_lt_length_of_mem (hw _ (List.get_mem Ω j)).1; have h_idx : (⟨Ω.idxOf (actWr w (Ω.get i)), hi_lt⟩ : Fin Ω.length) = ⟨Ω.idxOf (actWr w (Ω.get j)), hj_lt⟩ := Fin.ext (congrArg Fin.val hij); have hget_eq := congrArg Ω.get h_idx; simp only [List.get_eq_getElem, List.getElem_idxOf] at hget_eq; exact hget_eq)), rfl⟩) else 1
  let act : Perm (Fin f.natDegree) → Fin Ω.length → Fin Ω.length := fun π i => if h : π ∈ GalLab f ℓ then permWr (hle h).choose i else i
  have hact_get : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) i, Ω.get (act (cand.wrToPerm w) i) = actWr w (Ω.get i) := fun w hw i => by
    have hweq : (hle hw).choose = w := cand.wrToPerm_injective (hle hw).choose_spec
    dsimp only [act]; rw [dite_eq_left hw]
    rw [show permWr (hle hw).choose i = permWr w i from congrArg (fun u => permWr u i) hweq]
    dsimp only [permWr]; rw [dite_eq_left (hgood w hw)]; exact List.getElem_idxOf _
  refine ⟨act, ?_, ?_, fun i j => ?_⟩
  · intro π hπ; obtain ⟨w, hw⟩ := hle hπ
    have hfun : (fun j => slpVal ℓ ((E j).relabel π)) = (fun j => slpVal ℓ (E j)) ∘ act π := funext fun j => by
      rw [← hw, hrel w (hw ▸ hπ) j]; congr 2
      exact hnd.get_inj_iff.1 ((List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem w (hw ▸ hπ) _ (List.get_mem Ω j)))).trans (hact_get w (hw ▸ hπ) j).symm)
    rw [hfun]
    have h1 : Finset.univ.val.map ((fun j => slpVal ℓ (E j)) ∘ act π) = (Finset.univ.val.map (permWr (hle hπ).choose)).map fun j => slpVal ℓ (E j) := by
      rw [Multiset.map_map]; exact congrArg (fun f => Finset.univ.val.map f) (funext fun j => by dsimp only [Function.comp_apply, act]; rw [dite_eq_left hπ])
    have h2 : Finset.univ.val.map (permWr (hle hπ).choose) = Finset.univ.val := congrArg Finset.val (Finset.map_univ_equiv (permWr (hle hπ).choose))
    rw [h1, h2]
  · intro π hπ j; obtain ⟨w, hw⟩ := hle hπ; have hrelj := hrel w (hw ▸ hπ) j
    rw [← slpVal_relabel_eq_exprVal_rename, ← slpVal_eq_exprVal, ← hw, hrelj]
    congr 2; exact hnd.get_inj_iff.1 ((List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem w (hw ▸ hπ) _ (List.get_mem Ω j)))).trans (hact_get w (hw ▸ hπ) j).symm)
  · exact ⟨by rintro ⟨π, hπ, rfl⟩; obtain ⟨w, hw⟩ := hle hπ; exact ⟨w, hw ▸ hπ, (hact_get w (hw ▸ hπ) i).symm.trans (by rw [hw])⟩, by rintro ⟨w, hw, heq⟩; exact ⟨cand.wrToPerm w, hw, hnd.get_inj_iff.1 ((hact_get w hw i).trans heq)⟩⟩

private theorem paF1_equiv_of_rel {m a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hcard : (a * b).factorial = m * (a.factorial ^ b * b.factorial)) (rel : Fin m → Fin (a * b) → Fin (a * b) → Bool) (heq : ∀ x, isEquivPartitionAB (rel x) a b = true) (hnd : ((List.finRange m).map fun x => canonClasses (rel x)).Nodup) :
    ∃ e : Fin m ≃ Equipartition a b (a * b), ∀ x j₁ j₂, (∃ B ∈ (e x).1, j₁ ∈ B ∧ j₂ ∈ B) ↔ rel x j₁ j₂ = true := by
  classical
  let d := a * b; have hP : ∀ x : Fin m, IsEquipartition a b ((canonClasses (rel x)).map List.toFinset).toFinset := fun x => by
    have hv := heq x; simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hv
    have hrefl : ∀ u, rel x u u = true := hv.1.1.1.1
    have hsymm : ∀ u v, rel x u v = true → rel x v u = true := fun u v h => (by have := hv.1.1.1.2 u v; simp_all)
    have htrans : ∀ u v w, rel x u v = true → rel x v w = true → rel x u w = true := fun u v w h1 h2 => (by have := hv.1.1.2 u v w; simp_all)
    have hnd_c : (canonClasses (rel x)).Nodup := List.nodup_mergeSort.2 (f1_nodup_eraseDups _ _ le_rfl)
    have hinj_set : ((canonClasses (rel x)).map List.toFinset).Nodup := List.nodup_map_iff_inj_on hnd_c |>.2 fun B₁ hB₁ B₂ hB₂ heqS => by obtain ⟨z, hz1⟩ := List.exists_mem_of_ne_nil B₁ (fun h => by have := hv.2 B₁ hB₁; rw [h] at this; simp at this; omega); have hz2 : z ∈ B₂ := List.mem_toFinset.1 (heqS ▸ List.mem_toFinset.2 hz1); rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hB₁ hB₂; obtain ⟨u₁, -, rfl⟩ := hB₁; obtain ⟨u₂, -, rfl⟩ := hB₂; simp only [List.mem_filter, List.mem_finRange, true_and] at hz1 hz2; exact List.filter_congr fun w _ => Bool.eq_iff_iff.2 ⟨fun hw => htrans u₂ z w hz2 (htrans z u₁ w (hsymm _ _ hz1) hw), fun hw => htrans u₁ z w hz1 (htrans z u₂ w (hsymm _ _ hz2) hw)⟩
    refine ⟨by rw [List.toFinset_card_of_nodup hinj_set, List.length_map, beq_iff_eq.1 hv.1.2], fun S hS => by obtain ⟨B, hB, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS); rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hB; obtain ⟨u, -, rfl⟩ := hB; rw [List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _)]; exact beq_iff_eq.1 (hv.2 _ (by rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map]; exact ⟨u, List.mem_finRange u, rfl⟩)), fun S₁ hS₁ S₂ hS₂ hne => Finset.disjoint_left.2 fun z hz1 hz2 => hne <| by obtain ⟨B₁, hB₁, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS₁); obtain ⟨B₂, hB₂, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS₂); ext w; simp only [List.mem_toFinset] at hz1 hz2 ⊢; rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hB₁ hB₂; obtain ⟨u₁, -, rfl⟩ := hB₁; obtain ⟨u₂, -, rfl⟩ := hB₂; simp only [List.mem_filter, List.mem_finRange, true_and] at hz1 hz2 ⊢; exact ⟨fun hw => htrans u₂ z w hz2 (htrans z u₁ w (hsymm _ _ hz1) hw), fun hw => htrans u₁ z w hz1 (htrans z u₂ w (hsymm _ _ hz2) hw)⟩, by ext j; simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_map]; obtain ⟨B, hB, hj, -⟩ := (mem_canonClasses_iff _ hrefl hsymm htrans j j).2 (hrefl j); exact ⟨B.toFinset, ⟨B, hB, rfl⟩, List.mem_toFinset.2 hj⟩⟩
  let f : Fin m → Equipartition a b d := fun x => ⟨((canonClasses (rel x)).map List.toFinset).toFinset, hP x⟩; have hrel_iff : ∀ x j₁ j₂, (∃ S ∈ (f x).1, j₁ ∈ S ∧ j₂ ∈ S) ↔ rel x j₁ j₂ = true := fun x j₁ j₂ => by have hv := heq x; simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hv; simpa [f, List.mem_toFinset, List.mem_map] using mem_canonClasses_iff (rel x) hv.1.1.1.1 (fun u v h => by have := hv.1.1.1.2 u v; simp_all) (fun u v w h1 h2 => by have := hv.1.1.2 u v w; simp_all) j₁ j₂
  have hinj : Function.Injective f := fun x₁ x₂ hfx => injective_of_nodup_map_finRange _ hnd <| canonClasses_eq_of_rel_eq fun j₁ j₂ => Bool.eq_iff_iff.2 (by rw [← hrel_iff x₁ j₁ j₂, ← hrel_iff x₂ j₁ j₂, hfx])
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by have hm0 : 0 < a.factorial ^ b * b.factorial := Nat.mul_pos (pow_pos (Nat.factorial_pos _) _) (Nat.factorial_pos _); have hc := card_equipartition_mul (by omega : 1 ≤ a) (by omega : 1 ≤ b); rw [Nat.card_eq_fintype_card] at hc; rw [Fintype.card_fin]; exact Nat.eq_of_mul_eq_mul_right hm0 (hc.trans hcard).symm⟩), hrel_iff⟩

theorem equivar_same_of_rel {a b : ℕ} (ha : 1 ≤ a) {P₁ P₂ : Equipartition a b (a * b)} (h : ∀ u v, (∃ B ∈ P₁.1, u ∈ B ∧ v ∈ B) ↔ (∃ B ∈ P₂.1, u ∈ B ∧ v ∈ B)) : P₁ = P₂ := by
  have hs : ∀ (P Q : Equipartition a b (a * b)), (∀ u v, (∃ B ∈ P.1, u ∈ B ∧ v ∈ B) ↔ (∃ B ∈ Q.1, u ∈ B ∧ v ∈ B)) → P.1 ⊆ Q.1 := fun P Q hpq B hB => by
    obtain ⟨u, hu⟩ := Finset.card_pos.1 (by rw [P.2.2.1 B hB]; omega); obtain ⟨B', hB', hu', -⟩ := (hpq u u).1 ⟨B, hB, hu, hu⟩
    rwa [show B = B' from by ext v; refine ⟨fun hv => ?_, fun hv => ?_⟩; { obtain ⟨B'', hB'', hu'', hv''⟩ := (hpq u v).1 ⟨B, hB, hu, hv⟩; rw [show B'' = B' from by by_contra hne; exact Finset.disjoint_left.1 (Q.2.2.2.1 _ hB'' _ hB' hne) hu'' hu'] at hv''; exact hv'' }; { obtain ⟨B'', hB'', hu'', hv''⟩ := (hpq u v).2 ⟨B', hB', hu', hv⟩; rw [show B'' = B from by by_contra hne; exact Finset.disjoint_left.1 (P.2.2.2.1 _ hB'' _ hB hne) hu'' hu] at hv''; exact hv'' }]
  exact Subtype.ext (Finset.Subset.antisymm (hs P₁ P₂ h) (hs P₂ P₁ fun u v => (h u v).symm))

theorem f1_slpVal_pairSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ) (lam : ℕ) (p : Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)) :
    slpVal ℓ (f1PairSLP cand c₀ lam p) = ∑ j : Fin 6, (lam : ℂ) ^ j.1 * slpVal ℓ (coordFiberSLP cand c₀ p.1 (if h : j.1 < 3 then p.2.1 ⟨j.1, h⟩ else p.2.2 ⟨j.1 - 3, by omega⟩)) := by
  unfold f1PairSLP slpVal; rw [SExpr.eval_toSLP]; simp only [SExpr.eval, Int.cast_pow, Int.cast_natCast]; have h1 := slpVal_coordTupleSLP ℓ cand c₀ 3 lam (p.1, p.2.1); have h2 := slpVal_coordTupleSLP ℓ cand c₀ 3 lam (p.1, p.2.2); unfold coordTupleSLP slpVal at h1 h2; rw [SExpr.eval_toSLP] at h1 h2; rw [h1, h2]; simp only [Fin.sum_univ_six, Fin.sum_univ_three]; norm_num [slpVal]; ring

private theorem f1_slpVal_relabel_pairSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ) (lam : ℕ) (w : Wr cand.m cand.l) (p : Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)) :
    slpVal ℓ ((f1PairSLP cand c₀ lam p).relabel (cand.wrToPerm w)) = slpVal ℓ (f1PairSLP cand c₀ lam (w.right p.1, p.2.1.trans (w.left (w.right p.1)).toEmbedding, p.2.2.trans (w.left (w.right p.1)).toEmbedding)) := by
  unfold f1PairSLP slpVal; rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP]; simp only [SExpr.eval, Int.cast_pow, Int.cast_natCast]; have h1 := slpVal_relabel_coordTupleSLP ℓ cand c₀ 3 lam w (p.1, p.2.1); have h2 := slpVal_relabel_coordTupleSLP ℓ cand c₀ 3 lam w (p.1, p.2.2); unfold coordTupleSLP slpVal at h1 h2; rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP] at h1 h2; rw [h1, h2]

theorem f1_slpVal_relabel_blockSym {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ) (lam₀ : ℕ) (c₁ : ℕ) (w : Wr cand.m cand.l) (c : Fin cand.l) {B B' : List (Fin 3 ↪ Fin cand.m)} (hnd : B.Nodup) (hnd' : B'.Nodup) (hbij : ∀ ω', ω' ∈ B' ↔ ∃ ω ∈ B, ω' = ω.trans (w.left (w.right c)).toEmbedding) :
    SExpr.eval (fun i => (ℓ (cand.wrToPerm w i) : ℂ)) (f1BlockSymFiberE cand c₀ lam₀ c₁ c B) = SExpr.eval (fun i => (ℓ i : ℂ)) (f1BlockSymFiberE cand c₀ lam₀ c₁ (w.right c) B') := by
  classical
  have hset : B'.toFinset = B.toFinset.map ⟨fun ω => ω.trans (w.left (w.right c)).toEmbedding, fun _ _ h => DFunLike.ext _ _ fun j => (w.left _).injective (congrFun (congrArg DFunLike.coe h) j)⟩ := (by ext ω'; simp only [List.mem_toFinset, Finset.mem_map]; exact ⟨fun h => by obtain ⟨ω, hω, rfl⟩ := (hbij ω').1 h; exact ⟨ω, hω, rfl⟩, fun ⟨ω, hω, he⟩ => (hbij ω').2 ⟨ω, hω, he.symm⟩⟩); simp only [f1BlockSymFiberE, SExpr.eval_prodE, List.map_map]; rw [← List.prod_toFinset _ hnd, ← List.prod_toFinset _ hnd', hset, Finset.prod_map]; refine Finset.prod_congr rfl fun ω _ => ?_; simp only [Function.comp_apply, SExpr.eval]; have h1 := slpVal_relabel_coordTupleSLP ℓ cand c₀ 3 lam₀ w (c, ω); unfold coordTupleSLP slpVal at h1; rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP] at h1; rw [h1]; rfl

private theorem f1_slpVal_relabel_tripSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (c₀ : ℤ) (lam₀ : ℕ) (c₁ : ℕ) (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (d lam : ℕ) (hd_eq : ∀ c, (parts_at c).length = d)
    (w : Wr cand.m cand.l) (q : Fin cand.l × Fin cand.m × Fin d × Fin d) (j₁ j₂ : Fin d)
    (hnd₁ : ((parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.1)).Nodup)
    (hnd₂ : ((parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.2)).Nodup)
    (hnd₁' : ((parts_at (w.right q.1)).get (Fin.cast (hd_eq (w.right q.1)).symm j₁)).Nodup)
    (hnd₂' : ((parts_at (w.right q.1)).get (Fin.cast (hd_eq (w.right q.1)).symm j₂)).Nodup)
    (hbij₁ : ∀ ω', ω' ∈ (parts_at (w.right q.1)).get (Fin.cast (hd_eq (w.right q.1)).symm j₁) ↔ ∃ ω ∈ (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.1), ω' = ω.trans (w.left (w.right q.1)).toEmbedding)
    (hbij₂ : ∀ ω', ω' ∈ (parts_at (w.right q.1)).get (Fin.cast (hd_eq (w.right q.1)).symm j₂) ↔ ∃ ω ∈ (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.2), ω' = ω.trans (w.left (w.right q.1)).toEmbedding) :
    slpVal ℓ ((f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq q).relabel (cand.wrToPerm w)) =
      slpVal ℓ (f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq (w.right q.1, w.left (w.right q.1) q.2.1, j₁, j₂)) := by
  unfold f1TripSLP slpVal
  rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP]
  simp only [SExpr.eval, Int.cast_natCast]
  have hf := slpVal_relabel_coordFiberSLP ℓ cand c₀ w q.1 q.2.1
  unfold coordFiberSLP slpVal at hf
  rw [eval_relabel_eq, SExpr.eval_toSLP, SExpr.eval_toSLP] at hf
  rw [hf]
  rw [f1_slpVal_relabel_blockSym (B := (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.1)) (B' := (parts_at (w.right q.1)).get (Fin.cast (hd_eq (w.right q.1)).symm j₁)) ℓ cand c₀ lam₀ c₁ w q.1 hnd₁ hnd₁' hbij₁]
  rw [f1_slpVal_relabel_blockSym (B := (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.2)) (B' := (parts_at (w.right q.1)).get (Fin.cast (hd_eq (w.right q.1)).symm j₂)) ℓ cand c₀ lam₀ c₁ w q.1 hnd₂ hnd₂' hbij₂]
theorem f1_slpVal_tripSLP {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ) (lam₀ : ℕ) (c₁ : ℕ) (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (d lam : ℕ) (hd_eq : ∀ c, (parts_at c).length = d) (q : Fin cand.l × Fin cand.m × Fin d × Fin d) :
    slpVal ℓ (f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq q) = ∑ j : Fin 3, (lam : ℂ) ^ j.1 * ![slpVal ℓ (coordFiberSLP cand c₀ q.1 q.2.1), slpVal ℓ (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 ((parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.1))).toSLP, slpVal ℓ (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 ((parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.2))).toSLP] j := by
  unfold f1TripSLP coordFiberSLP slpVal; rw [SExpr.eval_toSLP, SExpr.eval_toSLP, SExpr.eval_toSLP, SExpr.eval_toSLP]; simp only [SExpr.eval, Int.cast_natCast, Fin.sum_univ_three]; norm_num; ring

private theorem eval_map_X_sub {α : Type*} (v : α → ℂ) (r : ℂ) (L : List α) :
    (L.map fun x => Polynomial.X - Polynomial.C (v x)).prod.eval r = (L.map fun x => r - v x).prod := by
  induction L with | nil => simp | cons x L ih => simp [ih]

theorem f1_block_sym_sep {f : ℤ[X]} (ℓ : Labelling f) (cand : CartProdCand f.natDegree) (c₀ : ℤ) (lam₀ : ℕ) (hinjθ : Function.Injective fun p : Fin cand.l × (Fin 3 ↪ Fin cand.m) => slpVal ℓ (coordTupleSLP cand c₀ 3 lam₀ p)) {d : ℕ} (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (hd_eq : ∀ c, (parts_at c).length = d) (hne : ∀ c B, B ∈ parts_at c → B ≠ []) (hle_m3 : ∀ c B, B ∈ parts_at c → B.length ≤ cand.m ^ 3) (hdisj : ∀ c (j₁ j₂ : Fin d), j₁ ≠ j₂ → ∀ ω, ω ∈ (parts_at c).get (Fin.cast (hd_eq c).symm j₁) → ω ∈ (parts_at c).get (Fin.cast (hd_eq c).symm j₂) → False) :
    let P_all := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun j => (c, j); let Np := P_all.length
    ∃ c₁ ∈ (List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1), Function.Injective fun idx : Fin Np => let cj := P_all.get idx; slpVal ℓ (f1BlockSymFiberE cand c₀ lam₀ c₁ cj.1 ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2))).toSLP := by
  classical
  let P_all := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun j => (c, j); let Np := P_all.length; let v : Fin cand.l × (Fin 3 ↪ Fin cand.m) → ℂ := fun p => slpVal ℓ (coordTupleSLP cand c₀ 3 lam₀ p); let Pblock : Fin cand.l × Fin d → ℂ[X] := fun cj => (((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2)).map fun ω => Polynomial.X - Polynomial.C (v (cj.1, ω))).prod
  have hP_eval : ∀ cj (r : ℂ), (Pblock cj).eval r = (((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2)).map fun ω => r - v (cj.1, ω)).prod := fun cj r => eval_map_X_sub (fun ω => v (cj.1, ω)) r _
  have hP_deg : ∀ cj, (Pblock cj).natDegree ≤ cand.m ^ 3 := fun cj => by have hdeg_L : ∀ L : List (Fin 3 ↪ Fin cand.m), (L.map fun ω => Polynomial.X - Polynomial.C (v (cj.1, ω))).prod.natDegree ≤ L.length := (fun L => by induction L with | nil => simp | cons ω L ih => exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X_sub_C, Nat.add_comm 1]; exact Nat.add_le_add_right ih 1)); exact (hdeg_L _).trans (hle_m3 cj.1 _ (List.get_mem _ _))
  let pairs := (P_all.flatMap fun a => P_all.map fun b => (a, b)).filter fun p => decide (p.1 ≠ p.2); let polyDiff : (Fin cand.l × Fin d) × (Fin cand.l × Fin d) → ℂ[X] := fun ab => Pblock ab.1 - Pblock ab.2
  have hne0 : ∀ ab ∈ pairs, polyDiff ab ≠ 0 := fun ⟨⟨ac, aj⟩, ⟨bc, bj⟩⟩ hab h0 => by simp only [pairs, List.mem_filter, List.mem_flatMap, List.mem_map, decide_eq_true_eq] at hab; obtain ⟨⟨_, -, _, -, heq⟩, hne_ab⟩ := hab; cases heq; obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil _ (hne ac _ (List.get_mem _ _)); have hev := congrArg (fun q : ℂ[X] => q.eval (v (ac, ω₀))) h0; simp only [polyDiff, Polynomial.eval_sub, Polynomial.eval_zero, hP_eval] at hev; rw [List.prod_eq_zero (List.mem_map.2 ⟨ω₀, hω₀, sub_self _⟩), zero_sub, neg_eq_zero, List.prod_eq_zero_iff, List.mem_map] at hev; obtain ⟨ω₁, hω₁, hveq⟩ := hev; have hpair := hinjθ (sub_eq_zero.1 hveq); have hc_eq : ac = bc := congrArg Prod.fst hpair; have hω_eq : ω₀ = ω₁ := congrArg Prod.snd hpair; subst hc_eq; subst hω_eq; exact hne_ab (Prod.ext rfl (by by_contra hjj; exact hdisj ac aj bj hjj ω₀ hω₀ hω₁))
  let bad : Finset ℂ := pairs.toFinset.biUnion fun ab => (polyDiff ab).roots.toFinset
  have h1_bad : bad.card ≤ ∑ ab ∈ pairs.toFinset, ((polyDiff ab).roots.toFinset).card := Finset.card_biUnion_le
  have hcard_ab : ∀ ab, ((polyDiff ab).roots.toFinset).card ≤ cand.m ^ 3 := fun ab =>
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans ((Polynomial.natDegree_sub_le _ _).trans (max_le (hP_deg ab.1) (hP_deg ab.2))))
  have h2_bad : ∑ ab ∈ pairs.toFinset, ((polyDiff ab).roots.toFinset).card ≤ pairs.toFinset.card * cand.m ^ 3 := by
    calc ∑ ab ∈ pairs.toFinset, ((polyDiff ab).roots.toFinset).card ≤ ∑ _ab ∈ pairs.toFinset, cand.m ^ 3 := Finset.sum_le_sum fun ab _ => hcard_ab ab
      _ = pairs.toFinset.card * cand.m ^ 3 := by rw [Finset.sum_const, smul_eq_mul]
  have h3_bad : pairs.toFinset.card ≤ Np ^ 2 := by
    refine (List.toFinset_card_le _).trans ((List.length_filter_le _ _).trans ?_)
    rw [List.length_flatMap]
    have hs : ∀ L : List (Fin cand.l × Fin d), (L.map fun a => (P_all.map fun b => (a, b)).length).sum = L.length * P_all.length := fun L => by induction L with | nil => simp | cons _ _ ih => simp [List.length_map, Nat.succ_mul, Nat.add_comm]
    exact (hs P_all).le.trans_eq (sq Np).symm
  have hbad_card : bad.card < Np ^ 2 * (cand.m ^ 3 + 1) + 1 :=
    Nat.lt_succ_of_le (h1_bad.trans (h2_bad.trans ((Nat.mul_le_mul_right _ h3_bad).trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))))
  let cands := (List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1); let imgs := cands.toFinset.image fun r : ℕ => (r : ℂ)
  have himg_card : imgs.card = Np ^ 2 * (cand.m ^ 3 + 1) + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, List.toFinset_card_of_nodup (List.nodup_range.map fun _ _ h => by omega), List.length_map, List.length_range]
  obtain ⟨z, hz_img, hz_nbad⟩ := Finset.exists_mem_notMem_of_card_lt_card (hbad_card.trans_eq himg_card.symm); obtain ⟨c₁, hc1_mem, hcz⟩ := Finset.mem_image.1 hz_img; rw [← hcz] at hz_nbad
  refine ⟨c₁, List.mem_toFinset.1 hc1_mem, fun i j hij => ?_⟩; by_contra hne_ij
  have hP_nd : P_all.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => (List.nodup_finRange d).map fun _ _ h => congrArg Prod.snd h, (List.nodup_finRange cand.l).imp fun {a b} hne x h1 h2 => hne <| by simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2; obtain ⟨_, rfl⟩ := h1; obtain ⟨_, he⟩ := h2; exact (Prod.ext_iff.1 he).1.symm⟩
  have hij_ne : P_all.get i ≠ P_all.get j := fun h => hne_ij (hP_nd.get_inj_iff.1 h)
  have hmem_p : (P_all.get i, P_all.get j) ∈ pairs := List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨P_all.get i, List.get_mem _ _, List.mem_map.2 ⟨P_all.get j, List.get_mem _ _, rfl⟩⟩, decide_eq_true hij_ne⟩
  have h_ev : ∀ c B, slpVal ℓ (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).toSLP = (B.map fun ω => (c₁ : ℂ) - v (c, ω)).prod := fun c B => by
    simp only [slpVal, SExpr.eval_toSLP, f1BlockSymFiberE, SExpr.eval_prodE, List.map_map, Function.comp_def, SExpr.eval, Int.cast_natCast, v, coordTupleSLP]
  have hev_z : (polyDiff (P_all.get i, P_all.get j)).eval (c₁ : ℂ) = 0 := by
    simp only [polyDiff, Polynomial.eval_sub, hP_eval, sub_eq_zero]
    dsimp only at hij; rw [h_ev, h_ev] at hij; exact hij
  exact hz_nbad (Finset.mem_biUnion.2 ⟨_, List.mem_toFinset.2 hmem_p, Multiset.mem_toFinset.2 ((Polynomial.mem_roots (hne0 _ hmem_p)).2 hev_z)⟩)

theorem paF1_stab_x0_of_omega0 {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (σ : Perm (Fin (a * b))) :
    let P₀ := baseEquipartitionAB a b (by omega) (by omega); let x₀ : Fin (a * b) := ⟨0, by nlinarith⟩; let y₁ : Fin (a * b) := ⟨a, by nlinarith⟩; let y₂ : Fin (a * b) := ⟨a + 1, by nlinarith⟩
    partAct σ P₀ = P₀ → partAct σ (partAct (Equiv.swap x₀ y₁) P₀) = partAct (Equiv.swap x₀ y₁) P₀ → partAct σ (partAct (Equiv.swap x₀ y₂) P₀) = partAct (Equiv.swap x₀ y₂) P₀ → σ x₀ = x₀ := by
  intro P₀ x₀ y₁ y₂ h0 h1 h2
  have hs_act : ∀ (P : Equipartition a b (a * b)), partAct σ P = P → ∀ u v, (∃ B ∈ P.1, σ u ∈ B ∧ σ v ∈ B) ↔ (∃ B ∈ P.1, u ∈ B ∧ v ∈ B) := fun P hP u v => ⟨fun ⟨B, hB, hu, hv⟩ => by rw [← hP, partAct_swap_mem_iff] at hB; obtain ⟨B₀, hB₀, rfl⟩ := hB; simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hu hv; obtain ⟨u', hu', hu''⟩ := hu; obtain ⟨v', hv', hv''⟩ := hv; exact ⟨B₀, hB₀, σ.injective hu'' ▸ hu', σ.injective hv'' ▸ hv'⟩, fun ⟨B, hB, hu, hv⟩ => ⟨B.map σ.toEmbedding, hP ▸ (partAct_swap_mem_iff P σ _).2 ⟨B, hB, rfl⟩, Finset.mem_map_of_mem _ hu, Finset.mem_map_of_mem _ hv⟩⟩
  have hs0 : ∀ u v, (∃ B ∈ P₀.1, u ∈ B ∧ v ∈ B) ↔ u.1 / a = v.1 / a := fun u v => ⟨fun ⟨_, hB, hu, hv⟩ => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB; simp only [Finset.mem_filter] at hu hv; exact hu.2.trans hv.2.symm, fun huv => ⟨_, Finset.mem_image.2 ⟨⟨u.1 / a, Nat.div_lt_of_lt_mul u.2⟩, Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, huv.symm⟩⟩⟩
  have hsw : ∀ (y : Fin (a * b)), y.1 / a = 1 → ∀ x, (Finset.univ.filter fun z => (∃ B ∈ P₀.1, x ∈ B ∧ z ∈ B) ∧ ∃ B ∈ (partAct (Equiv.swap x₀ y) P₀).1, x ∈ B ∧ z ∈ B).card = 1 ↔ x = x₀ ∨ x = y := fun y hy x => by
    have hx0_div : x₀.1 / a = 0 := Nat.div_eq_of_lt (by dsimp [x₀]; omega); have hinv_mem : ∀ u v, (∃ B ∈ (partAct (Equiv.swap x₀ y) P₀).1, u ∈ B ∧ v ∈ B) ↔ (Equiv.swap x₀ y u).1 / a = (Equiv.swap x₀ y v).1 / a := fun u v => by simp only [partAct_swap_mem_iff]; refine ⟨fun ⟨B, hB, hu, hv⟩ => by obtain ⟨B₀, hB₀, rfl⟩ := hB; obtain ⟨w, hw, hw'⟩ := Finset.mem_map.1 hu; obtain ⟨w', hw'', hw'''⟩ := Finset.mem_map.1 hv; exact (hs0 _ _).1 ⟨B₀, hB₀, (by simpa [← hw'] using hw), (by simpa [← hw'''] using hw'')⟩, fun h => let ⟨B₀, hB₀, hu, hv⟩ := (hs0 _ _).2 h; ⟨B₀.map (Equiv.swap x₀ y).toEmbedding, ⟨B₀, hB₀, rfl⟩, Finset.mem_map.2 ⟨_, hu, by simp⟩, Finset.mem_map.2 ⟨_, hv, by simp⟩⟩⟩
    have hset : ∀ w, w = x₀ ∨ w = y → Finset.univ.filter (fun z => (∃ B ∈ P₀.1, w ∈ B ∧ z ∈ B) ∧ ∃ B ∈ (partAct (Equiv.swap x₀ y) P₀).1, w ∈ B ∧ z ∈ B) = {w} := fun w hw => by ext z; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hs0, hinv_mem]; constructor; { rintro ⟨hd0, hd1⟩; by_contra hzx; rcases hw with rfl | rfl; { by_cases hzy : z = y; { rw [hzy, hx0_div, hy] at hd0; omega }; { rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hzx hzy, hy] at hd1; rw [hx0_div] at hd0; omega } }; { by_cases hzx0 : z = x₀; { rw [hzx0, hx0_div, hy] at hd0; omega }; { rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hzx0 hzx, hx0_div] at hd1; rw [hy] at hd0; omega } } }; { rintro rfl; exact ⟨rfl, rfl⟩ }
    refine ⟨fun hc => ?_, fun h => by rw [hset x h, Finset.card_singleton]⟩
    by_contra hne; push Not at hne
    have hgt : ∃ z ≠ x, z ∈ Finset.univ.filter (fun z => (∃ B ∈ P₀.1, x ∈ B ∧ z ∈ B) ∧ ∃ B ∈ (partAct (Equiv.swap x₀ y) P₀).1, x ∈ B ∧ z ∈ B) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hs0, hinv_mem]
      by_cases h0d : x.1 / a = 0
      · have hx_lt : x.1 < a := (Nat.div_eq_zero_iff.1 h0d).resolve_left (by omega)
        have h2ab : 2 < a * b := by nlinarith
        have h1ab : 1 < a * b := by nlinarith
        let u : Fin (a * b) := if x.1 = 1 then ⟨2, h2ab⟩ else ⟨1, h1ab⟩
        have hu_lt : u.1 < a := by dsimp [u]; split_ifs <;> [exact (by change 2 < a; omega); exact (by change 1 < a; omega)]
        have hu_div : u.1 / a = 0 := Nat.div_eq_of_lt hu_lt
        have hux : u ≠ x := fun e => by
          have hve := congrArg Fin.val e; dsimp [u] at hve; split_ifs at hve with hx1
          · change 2 = x.1 at hve; omega
          · change 1 = x.1 at hve; omega
        have hux0 : u ≠ x₀ := fun e => by
          have hve := congrArg Fin.val e; dsimp [u, x₀] at hve; by_cases hx1 : x.1 = 1 <;> simp [hx1] at hve
        have huy : u ≠ y := fun e => by rw [e, hy] at hu_div; omega
        exact ⟨u, hux, h0d.trans hu_div.symm, by rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, Equiv.swap_apply_of_ne_of_ne hux0 huy]; exact h0d.trans hu_div.symm⟩
      · by_cases h1d : x.1 / a = 1
        · have ha2 : a + 2 < a * b := by nlinarith
          let z1 : Fin (a * b) := ⟨a, by omega⟩; let z2 : Fin (a * b) := ⟨a + 1, by omega⟩; let z3 : Fin (a * b) := ⟨a + 2, ha2⟩
          have hz12 : z1 ≠ z2 := fun e => by have := congrArg Fin.val e; simp [z1, z2] at this
          have hz13 : z1 ≠ z3 := fun e => by have := congrArg Fin.val e; simp [z1, z3] at this
          have hz23 : z2 ≠ z3 := fun e => by have := congrArg Fin.val e; simp [z2, z3] at this
          obtain ⟨u, hu, hux, huy⟩ : ∃ u ∈ ({z1, z2, z3} : Finset (Fin (a * b))), u ≠ x ∧ u ≠ y := by
            by_contra hm; push Not at hm
            have hsub : ({z1, z2, z3} : Finset (Fin (a * b))) ⊆ {x, y} := fun u hu => by simp only [Finset.mem_insert, Finset.mem_singleton]; exact em (u = x) |>.imp_right (hm u hu)
            have hcard := (Finset.card_le_card hsub).trans Finset.card_le_two
            rw [Finset.card_insert_of_notMem (by simp [hz12, hz13]), Finset.card_insert_of_notMem (by simp [hz23]), Finset.card_singleton] at hcard; omega
          have hu_div : u.1 / a = 1 := by
            rcases Finset.mem_insert.1 hu with rfl | hu
            · dsimp only [z1]; exact Nat.div_self (by omega)
            · rcases Finset.mem_insert.1 hu with rfl | hu
              · rw [show z2.1 = 1 + 1 * a by simp [z2]; omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
              · rw [Finset.mem_singleton.1 hu, show z3.1 = 2 + 1 * a by simp [z3]; omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          exact ⟨u, hux, by rw [h1d, hu_div], by rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e] at hu_div; omega) huy, h1d, hu_div]⟩
        · let k := x.1 / a
          have hkb : k + 1 ≤ b := Nat.div_lt_of_lt_mul x.2
          have hka1 : k * a + 1 < a * b := by nlinarith
          let z1 : Fin (a * b) := ⟨k * a, by omega⟩; let z2 : Fin (a * b) := ⟨k * a + 1, hka1⟩
          let u := if x = z1 then z2 else z1
          have hu_div : u.1 / a = k := by
            dsimp [u]; split_ifs
            · rw [show z2.1 = 1 + k * a by dsimp [z2]; omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
            · dsimp only [z1]; exact Nat.mul_div_left _ (by omega)
          refine ⟨u, ?_, hu_div.symm, by rw [Equiv.swap_apply_of_ne_of_ne hne.1 hne.2, Equiv.swap_apply_of_ne_of_ne (fun e => h0d (by change k = 0; rw [← hu_div, e, hx0_div])) (fun e => h1d (by change k = 1; rw [← hu_div, e, hy]))]; exact hu_div.symm⟩
          dsimp [u]; split_ifs with hxz
          · intro e; rw [hxz] at e; have := congrArg Fin.val e; simp [z1, z2] at this
          · intro e; exact hxz e.symm
    obtain ⟨z, hzx, hz⟩ := hgt; exact (Finset.one_lt_card.2 ⟨x, by simp [hs0, hinv_mem], z, hz, hzx.symm⟩).ne' hc
  have hbij : ∀ (P : Equipartition a b (a * b)), partAct σ P = P → (Finset.univ.filter fun z => (∃ B ∈ P₀.1, σ x₀ ∈ B ∧ z ∈ B) ∧ ∃ B ∈ P.1, σ x₀ ∈ B ∧ z ∈ B).card = (Finset.univ.filter fun z => (∃ B ∈ P₀.1, x₀ ∈ B ∧ z ∈ B) ∧ ∃ B ∈ P.1, x₀ ∈ B ∧ z ∈ B).card := fun P hP => (Finset.card_bij (fun z _ => σ z) (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢; exact ⟨(hs_act P₀ h0 _ _).2 hz.1, (hs_act P hP _ _).2 hz.2⟩) (fun _ _ _ _ h => σ.injective h) (fun z hz => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz; exact ⟨σ⁻¹ z, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨(hs_act P₀ h0 _ _).1 (by simpa using hz.1), (hs_act P hP _ _).1 (by simpa using hz.2)⟩, by simp⟩)).symm
  have hy1d : y₁.1 / a = 1 := by simp only [y₁]; exact Nat.div_self (by omega)
  have hy2d : y₂.1 / a = 1 := by simp only [y₂]; rw [show (a + 1 : ℕ) = 1 + 1 * a by omega, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
  rcases (hsw y₁ hy1d (σ x₀)).1 ((hbij _ h1).trans ((hsw y₁ hy1d x₀).2 (Or.inl rfl))) with h | h; exact h; rcases (hsw y₂ hy2d (σ x₀)).1 ((hbij _ h2).trans ((hsw y₂ hy2d x₀).2 (Or.inl rfl))) with h' | h'; exact h'; exact absurd (h.symm.trans h') (by simp [y₁, y₂, Fin.ext_iff])

private theorem f1_c3_eval {d : ℕ} (a b c w : Fin d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, b, c].formPerm w = if w = a then b else if w = b then c else if w = c then a else w := by
  rw [List.formPerm_cons_cons, List.formPerm_cons_cons, List.formPerm_singleton, mul_one, Equiv.Perm.mul_apply]
  rcases eq_or_ne w c with rfl | hwc; · simp [Equiv.swap_apply_right, hac.symm, hbc.symm]
  rcases eq_or_ne w b with rfl | hwb; · simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, hab.symm]
  rcases eq_or_ne w a with rfl | hwa; · simp [Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
  simp [Equiv.swap_apply_of_ne_of_ne hwb hwc, Equiv.swap_apply_of_ne_of_ne hwa hwb, hwa, hwb, hwc]

private theorem f1_c3_inv {d : ℕ} (a b c : Fin d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [a, c, b].formPerm = ([a, b, c].formPerm)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left; ext w
  rw [Perm.mul_apply, Perm.one_apply, f1_c3_eval a b c w hab hac hbc]
  rcases eq_or_ne w a with hwa | hwa
  · subst w
    rw [ite_eq_left rfl, f1_c3_eval a c b b hac hab hbc.symm,
        ite_eq_right (Ne.symm hab), ite_eq_right hbc, ite_eq_left rfl]
  · rcases eq_or_ne w b with hwb | hwb
    · subst w
      rw [ite_eq_right hwa, ite_eq_left rfl, f1_c3_eval a c b c hac hab hbc.symm,
          ite_eq_right hac.symm, ite_eq_left rfl]
    · rcases eq_or_ne w c with hwc | hwc
      · subst w
        rw [ite_eq_right hwa, ite_eq_right hwb, ite_eq_left rfl,
            f1_c3_eval a c b a hac hab hbc.symm, ite_eq_left rfl]
      · rw [ite_eq_right hwa, ite_eq_right hwb, ite_eq_right hwc,
            f1_c3_eval a c b w hac hab hbc.symm, ite_eq_right hwa, ite_eq_right hwc, ite_eq_right hwb]

private theorem f1_c3_rot {d : ℕ} (a b c : Fin d) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [b, c, a].formPerm = [a, b, c].formPerm := by
  ext w; rw [f1_c3_eval b c a w hbc hab.symm hac.symm, f1_c3_eval a b c w hab hac hbc]
  rcases eq_or_ne w a with rfl | hwa; · simp [hab, hac]
  · rcases eq_or_ne w b with rfl | hwb; · simp [hbc, hab.symm]
    · rcases eq_or_ne w c with rfl | hwc; · simp [hac.symm, hbc.symm]
      · simp [hwa, hwb, hwc]

private theorem f1_c3_mul {d : ℕ} (u a b c : Fin d) (hua : u ≠ a) (hub : u ≠ b) (huc : u ≠ c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    [u, c, a].formPerm * [u, a, b].formPerm = [a, b, c].formPerm := by
  ext w; rw [Perm.mul_apply, f1_c3_eval u a b w hua hub hab, f1_c3_eval a b c w hab hac hbc]
  rcases eq_or_ne w u with hwu | hwu
  · subst w
    rw [ite_eq_left rfl, f1_c3_eval u c a a huc hua hac.symm,
        ite_eq_right (Ne.symm hua), ite_eq_right hac, ite_eq_left rfl,
        ite_eq_right hua, ite_eq_right hub, ite_eq_right huc]
  · rcases eq_or_ne w a with hwa | hwa
    · subst w
      rw [ite_eq_right hwu, ite_eq_left rfl, ite_eq_left rfl,
          f1_c3_eval u c a b huc hua hac.symm,
          ite_eq_right (Ne.symm hub), ite_eq_right hbc, ite_eq_right (Ne.symm hab)]
    · rcases eq_or_ne w b with hwb | hwb
      · subst w
        rw [ite_eq_right hwu, ite_eq_right hwa, ite_eq_left rfl,
            ite_eq_right (Ne.symm hab), ite_eq_left rfl,
            f1_c3_eval u c a u huc hua hac.symm, ite_eq_left rfl]
      · rcases eq_or_ne w c with hwc | hwc
        · subst w
          rw [ite_eq_right hwu, ite_eq_right hwa, ite_eq_right hwb,
              ite_eq_right hac.symm, ite_eq_right hbc.symm, ite_eq_left rfl,
              f1_c3_eval u c a c huc hua hac.symm, ite_eq_right hwu, ite_eq_left rfl]
        · rw [ite_eq_right hwu, ite_eq_right hwa, ite_eq_right hwb, ite_eq_right hwc,
              f1_c3_eval u c a w huc hua hac.symm,
              ite_eq_right hwu, ite_eq_right hwc, ite_eq_right hwa, ite_eq_right hwa, ite_eq_right hwb]

theorem paF1_star_alt {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) (hd8 : 8 ≤ a * b) :
    let d := a * b; let P₀ := baseEquipartitionAB a b (by omega) (by omega); let x₀ : Fin d := ⟨0, by dsimp [d]; omega⟩; let P₁ := partAct (Equiv.swap x₀ ⟨a, by dsimp [d]; nlinarith⟩) P₀; let P₂ := partAct (Equiv.swap x₀ ⟨a + 1, by dsimp [d]; nlinarith⟩) P₀
    ∃ (σ₀ h_m : Perm (Fin d)) (u₀ u₁ : Fin d), u₀ ≠ u₁ ∧ u₀.1 / a = u₁.1 / a ∧ u₀ ≠ x₀ ∧ u₁ ≠ x₀ ∧ u₀ ≠ ⟨a, by dsimp [d]; nlinarith⟩ ∧ u₁ ≠ ⟨a, by dsimp [d]; nlinarith⟩ ∧ u₀ ≠ ⟨a + 1, by dsimp [d]; nlinarith⟩ ∧ u₁ ≠ ⟨a + 1, by dsimp [d]; nlinarith⟩ ∧
      σ₀ ∈ alternatingGroup (Fin d) ∧ h_m ∈ alternatingGroup (Fin d) ∧ h_m x₀ = x₀ ∧ (¬ (∀ i : Fin 3, partAct h_m (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i)) ∧ (∀ i : Fin 3, partAct σ₀ (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i) ∧
      ∀ g ∈ alternatingGroup (Fin d), g x₀ = x₀ → g ∈ Subgroup.closure ({σ₀, h_m} : Set (Perm (Fin d))) := by
  classical
  let d := a * b; have hd8' : 8 ≤ d := hd8; let P₀ := baseEquipartitionAB a b (by omega) (by omega); let x₀ : Fin d := ⟨0, by omega⟩; let y₁ : Fin d := ⟨a, by dsimp [d]; nlinarith⟩; let y₂ : Fin d := ⟨a + 1, by dsimp [d]; nlinarith⟩; let P₁ := partAct (Equiv.swap x₀ y₁) P₀; let P₂ := partAct (Equiv.swap x₀ y₂) P₀
  have hform_alt : ∀ (L : List (Fin d)), L.Nodup → Odd L.length → L.formPerm ∈ alternatingGroup (Fin d) := by
    suffices h : ∀ n (L : List (Fin d)), L.length = n → L.Nodup → Odd L.length → L.formPerm ∈ alternatingGroup (Fin d) from fun L => h L.length L rfl
    intro n; induction n using Nat.strong_induction_on with | ind n ih =>
    intro L hlen hnd hodd; rcases L with _ | ⟨u, _ | ⟨v, _ | ⟨w, r⟩⟩⟩
    · simp at hodd
    · simp [List.formPerm_singleton, Subgroup.one_mem]
    · cases hodd with | intro k hk => simp at hk
    · rw [List.formPerm_cons_cons, List.formPerm_cons_cons, Perm.mem_alternatingGroup, map_mul, map_mul]
      have hodd_wr : Odd (w :: r).length := Nat.odd_iff.2 (by rw [Nat.odd_iff] at hodd; simp only [List.length_cons] at hodd ⊢; omega)
      have ih' := ih (w :: r).length (by simp [← hlen]) (w :: r) rfl (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).2 hodd_wr
      rw [Perm.mem_alternatingGroup] at ih'; rw [Perm.sign_swap (fun h => by simp [h] at hnd), Perm.sign_swap (fun h => by simp [h] at hnd), ih']; rfl
  let c3 : Fin d → Fin d → Fin d → Perm (Fin d) := fun u v w => List.formPerm [u, v, w]; have hc3_swap : ∀ u v w : Fin d, c3 u v w = Equiv.swap u v * Equiv.swap v w := fun u v w => by simp [c3, List.formPerm_cons_cons, List.formPerm_singleton]
  have hsw_conj : ∀ (σ : Perm (Fin d)) (u v : Fin d), σ * Equiv.swap u v * σ⁻¹ = Equiv.swap (σ u) (σ v) := fun σ u v => Perm.ext fun z => by by_cases h1 : z = σ u <;> by_cases h2 : z = σ v <;> simp [Perm.mul_apply, Equiv.swap_apply_def, h1, h2, σ.injective.eq_iff, σ.symm_apply_eq]
  have hc3_conj : ∀ (σ : Perm (Fin d)) (u v w : Fin d), σ * c3 u v w * σ⁻¹ = c3 (σ u) (σ v) (σ w) := fun σ u v w => by simp only [hc3_swap]; rw [show σ * (Equiv.swap u v * Equiv.swap v w) * σ⁻¹ = (σ * Equiv.swap u v * σ⁻¹) * (σ * Equiv.swap v w * σ⁻¹) by group, hsw_conj, hsw_conj]
  have ha3 : 4 ≤ a ∨ (a = 3 ∧ 3 ≤ b) := by by_cases h : 4 ≤ a; exact Or.inl h; exact Or.inr ⟨by omega, by nlinarith⟩
  have h9 : ¬ 4 ≤ a → 9 ≤ d := fun hn4 => by rcases ha3 with h4 | ⟨rfl, hb3⟩; exact absurd h4 hn4; dsimp [d]; omega
  have hval0 : x₀.1 = 0 := rfl; have hval1 : y₁.1 = a := rfl; have hval2 : y₂.1 = a + 1 := rfl
  let u₀ : Fin d := if h4 : 4 ≤ a then ⟨1, by omega⟩ else ⟨6, by omega⟩; let u₁ : Fin d := if h4 : 4 ≤ a then ⟨2, by omega⟩ else ⟨7, by omega⟩; let u₂ : Fin d := if h4 : 4 ≤ a then ⟨3, by omega⟩ else ⟨8, by have := h9 h4; omega⟩
  have hdu : u₀ ≠ u₁ ∧ u₀ ≠ u₂ ∧ u₁ ≠ u₂ ∧ u₀ ≠ x₀ ∧ u₁ ≠ x₀ ∧ u₂ ≠ x₀ ∧ u₀ ≠ y₁ ∧ u₁ ≠ y₁ ∧ u₂ ≠ y₁ ∧ u₀ ≠ y₂ ∧ u₁ ≠ y₂ ∧ u₂ ≠ y₂ ∧ u₀.1 / a = u₁.1 / a ∧ u₁.1 / a = u₂.1 / a := by
    rcases ha3 with h4 | ⟨rfl, hb3⟩
    · have hv0 : u₀.1 = 1 := congrArg Fin.val (dite_eq_left h4)
      have hv1 : u₁.1 = 2 := congrArg Fin.val (dite_eq_left h4)
      have hv2 : u₂.1 = 3 := congrArg Fin.val (dite_eq_left h4)
      refine ⟨fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, ?_, ?_⟩
      · rw [hv0, hv1, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
      · rw [hv1, hv2, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
    · have hn4 : ¬ (4 ≤ 3) := by omega
      have hv0 : u₀.1 = 6 := congrArg Fin.val (dite_eq_right hn4)
      have hv1 : u₁.1 = 7 := congrArg Fin.val (dite_eq_right hn4)
      have hv2 : u₂.1 = 8 := congrArg Fin.val (dite_eq_right hn4)
      refine ⟨fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, ?_, ?_⟩
      · rw [hv0, hv1]
      · rw [hv1, hv2]
  let σ₀ := c3 u₀ u₁ u₂
  have hσ0_fix : ∀ i : Fin 3, partAct σ₀ (![P₀, P₁, P₂] i) = ![P₀, P₁, P₂] i := fun i => by
    have hdiv : ∀ z, (σ₀ z).1 / a = z.1 / a := fun z => by
      by_cases hz : z ∈ ([u₀, u₁, u₂] : List (Fin d))
      · rcases List.mem_cons.1 hz with rfl | hz
        · rw [show σ₀ u₀ = u₁ by simp [σ₀, hc3_swap, Equiv.swap_apply_def, hdu.1, hdu.1.symm, hdu.2.1, hdu.2.1.symm, hdu.2.2.1, hdu.2.2.1.symm], hdu.2.2.2.2.2.2.2.2.2.2.2.2.1]
        · rcases List.mem_cons.1 hz with rfl | hz
          · rw [show σ₀ u₁ = u₂ by simp [σ₀, hc3_swap, Equiv.swap_apply_def, hdu.1, hdu.1.symm, hdu.2.1, hdu.2.1.symm, hdu.2.2.1, hdu.2.2.1.symm], hdu.2.2.2.2.2.2.2.2.2.2.2.2.2]
          · rw [List.mem_singleton.1 hz, show σ₀ u₂ = u₀ by simp [σ₀, hc3_swap, Equiv.swap_apply_def, hdu.1, hdu.1.symm, hdu.2.1, hdu.2.1.symm, hdu.2.2.1, hdu.2.2.1.symm], hdu.2.2.2.2.2.2.2.2.2.2.2.2.1, hdu.2.2.2.2.2.2.2.2.2.2.2.2.2]
      · exact congrArg (fun t : Fin d => t.1 / a) (List.formPerm_apply_of_notMem hz)
    have hP0 : partAct σ₀ P₀ = P₀ := Subtype.ext <| by
      ext B; rw [partAct_swap_mem_iff]; simp only [P₀, baseEquipartitionAB, Finset.mem_image, Finset.mem_univ, true_and]
      have hBfix : ∀ j : Fin b, ((Finset.univ : Finset (Fin d)).filter fun z => z.1 / a = j.1).map σ₀.toEmbedding = Finset.univ.filter fun z => z.1 / a = j.1 := fun j => by
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ (hdiv w).trans hw, fun hz => ⟨σ₀⁻¹ z, by have h := hdiv (σ₀⁻¹ z); rw [show σ₀ (σ₀⁻¹ z) = z from by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]] at h; exact h.symm.trans hz, by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩⟩
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, hB⟩; exact ⟨j, by rw [hBfix j] at hB; exact hB.symm⟩
      · rintro ⟨j, hj⟩; exact ⟨_, ⟨j, rfl⟩, by rw [hBfix j]; exact hj.symm⟩
    have hfix_pt : σ₀ x₀ = x₀ ∧ σ₀ y₁ = y₁ ∧ σ₀ y₂ = y₂ := ⟨List.formPerm_apply_of_notMem (by simp [hdu.2.2.2.1.symm, hdu.2.2.2.2.1.symm, hdu.2.2.2.2.2.1.symm]), List.formPerm_apply_of_notMem (by simp [hdu.2.2.2.2.2.2.1.symm, hdu.2.2.2.2.2.2.2.1.symm, hdu.2.2.2.2.2.2.2.2.1.symm]), List.formPerm_apply_of_notMem (by simp [hdu.2.2.2.2.2.2.2.2.2.1.symm, hdu.2.2.2.2.2.2.2.2.2.2.1.symm, hdu.2.2.2.2.2.2.2.2.2.2.2.1.symm])⟩
    have hcomm : ∀ y, σ₀ y = y → σ₀ * Equiv.swap x₀ y = Equiv.swap x₀ y * σ₀ := fun y hy => Perm.ext fun z => by
      by_cases hzx : z = x₀; { simp [hzx, hfix_pt.1, hy] }
      by_cases hzy : z = y; { simp [hzy, hfix_pt.1, hy] }
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (fun e => hzx (σ₀.injective (e.trans hfix_pt.1.symm))) (fun e => hzy (σ₀.injective (e.trans hy.symm)))]
    fin_cases i <;> dsimp
    · exact hP0
    · dsimp only [P₁]; change partActHom a b d σ₀ (partActHom a b d (Equiv.swap x₀ y₁) P₀) = _; rw [← Perm.mul_apply, ← map_mul, hcomm y₁ hfix_pt.2.1, map_mul, Perm.mul_apply]; change partAct (Equiv.swap x₀ y₁) (partAct σ₀ P₀) = _; rw [hP0]
    · dsimp only [P₂]; change partActHom a b d σ₀ (partActHom a b d (Equiv.swap x₀ y₂) P₀) = _; rw [← Perm.mul_apply, ← map_mul, hcomm y₂ hfix_pt.2.2, map_mul, Perm.mul_apply]; change partAct (Equiv.swap x₀ y₂) (partAct σ₀ P₀) = _; rw [hP0]
  let v_end : Fin d := if 4 ≤ a then y₁ else ⟨1, by omega⟩
  have hve : v_end ≠ x₀ ∧ v_end ≠ u₀ ∧ v_end ≠ u₁ ∧ v_end ≠ u₂ ∧ v_end.1 / a ≠ u₀.1 / a := by
    rcases ha3 with h4 | ⟨rfl, hb3⟩
    · have hvv : v_end.1 = a := (congrArg Fin.val (ite_eq_left h4)).trans hval1
      have hv0 : u₀.1 = 1 := congrArg Fin.val (dite_eq_left h4)
      have hv1 : u₁.1 = 2 := congrArg Fin.val (dite_eq_left h4)
      have hv2 : u₂.1 = 3 := congrArg Fin.val (dite_eq_left h4)
      refine ⟨fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, ?_⟩
      rw [hvv, hv0, Nat.div_self (by omega), Nat.div_eq_of_lt (by omega)]; omega
    · have hn4 : ¬ (4 ≤ 3) := by omega
      have hvv : v_end.1 = 1 := congrArg Fin.val (ite_eq_right hn4)
      have hv0 : u₀.1 = 6 := congrArg Fin.val (dite_eq_right hn4)
      have hv1 : u₁.1 = 7 := congrArg Fin.val (dite_eq_right hn4)
      have hv2 : u₂.1 = 8 := congrArg Fin.val (dite_eq_right hn4)
      refine ⟨fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, fun e => by have := congrArg Fin.val e; omega, ?_⟩
      rw [hvv, hv0]; decide
  let rest := (List.finRange d).filter fun z => z ≠ x₀ ∧ z ≠ u₀ ∧ z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ v_end; let L : List (Fin d) := (if Even d then [u₀, u₁, u₂] else [u₀, u₂]) ++ rest ++ [v_end]
  have hL_nd : L.Nodup := by
    have hr_nd : rest.Nodup := (List.nodup_finRange d).filter _
    have hmem_r : ∀ z ∈ rest, z ≠ x₀ ∧ z ≠ u₀ ∧ z ≠ u₁ ∧ z ≠ u₂ ∧ z ≠ v_end := fun z hz => by simpa [rest] using (List.mem_filter.1 hz).2
    have hfront : (if Even d then [u₀, u₁, u₂] else [u₀, u₂]).Nodup := by split_ifs <;> simp [hdu.1, hdu.2.1, hdu.2.2.1]
    have h1 : ((if Even d then [u₀, u₁, u₂] else [u₀, u₂]) ++ rest).Nodup := List.nodup_append.2 ⟨hfront, hr_nd, fun a ha b hb e => by
      subst e; split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      · rcases ha with h | h | h; exact (hmem_r _ hb).2.1 h; exact (hmem_r _ hb).2.2.1 h; exact (hmem_r _ hb).2.2.2.1 h
      · rcases ha with h | h; exact (hmem_r _ hb).2.1 h; exact (hmem_r _ hb).2.2.2.1 h⟩
    refine List.nodup_append.2 ⟨h1, List.nodup_singleton v_end, fun a ha b hb e => ?_⟩
    rw [List.mem_singleton.1 hb] at e; subst e
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with ha | hv
    · split_ifs at ha <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      · rcases ha with h | h | h; exact hve.2.1 h; exact hve.2.2.1 h; exact hve.2.2.2.1 h
      · rcases ha with h | h; exact hve.2.1 h; exact hve.2.2.2.1 h
    · exact (hmem_r _ hv).2.2.2.2 rfl
  have hL_mem : ∀ z : Fin d, z ≠ x₀ → (Even d → z ∈ L) ∧ (¬ Even d → z = u₁ ∨ z ∈ L) := fun z hzx => by
    by_cases h1 : z = u₀; { subst h1; constructor <;> intro he <;> simp [L, he] }
    by_cases h2 : z = u₁; { subst h2; exact ⟨fun he => by simp [L, he], fun _ => Or.inl rfl⟩ }
    by_cases h3 : z = u₂; { subst h3; constructor <;> intro he <;> simp [L, he] }
    by_cases h4 : z = v_end; { subst h4; constructor <;> intro he <;> simp [L, he] }
    exact ⟨fun he => by simp [L, he, rest, hzx, h1, h2, h3, h4], fun he => Or.inr (by simp [L, he, rest, hzx, h1, h2, h3, h4])⟩
  have hL_len : (Even d → L.length = d - 1) ∧ (¬ Even d → L.length = d - 2) := by
    have hsub : L.toFinset = (Finset.univ : Finset (Fin d)).filter (fun z => z ≠ x₀ ∧ (¬ Even d → z ≠ u₁)) := by
      ext z; simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]; refine ⟨fun hz => ⟨?_, fun hodd he => ?_⟩, fun ⟨hzx, hu1⟩ => by by_cases he : Even d; exact (hL_mem z hzx).1 he; exact ((hL_mem z hzx).2 he).resolve_left (hu1 he)⟩
      · simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton, rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hz
        split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;> rcases hz with (hz | hz) | hv
        · rcases hz with h | h | h; exact h ▸ hdu.2.2.2.1; exact h ▸ hdu.2.2.2.2.1; exact h ▸ hdu.2.2.2.2.2.1
        · exact hz.1
        · exact hv ▸ hve.1
        · rcases hz with h | h; exact h ▸ hdu.2.2.2.1; exact h ▸ hdu.2.2.2.2.2.1
        · exact hz.1
        · exact hv ▸ hve.1
      · simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton, rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, ite_eq_right hodd] at hz
        subst he; rcases hz with ((h | h) | hz) | h
        · exact hdu.1 h.symm
        · exact hdu.2.2.1 h
        · exact hz.2.2.1 rfl
        · exact hve.2.2.1.symm h
    have hc1 := List.toFinset_card_of_nodup hL_nd; rw [hsub] at hc1; by_cases he : Even d
    · rw [show ((Finset.univ : Finset (Fin d)).filter fun z => z ≠ x₀ ∧ (¬ Even d → z ≠ u₁)) = Finset.univ.erase x₀ from by ext z; simp [he], Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc1; exact ⟨fun _ => hc1.symm, fun h => absurd he h⟩
    · rw [show ((Finset.univ : Finset (Fin d)).filter fun z => z ≠ x₀ ∧ (¬ Even d → z ≠ u₁)) = (Finset.univ.erase x₀).erase u₁ from by ext z; simp [he, and_comm], Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hdu.2.2.2.2.1, Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin] at hc1; exact ⟨fun h => absurd h he, fun _ => hc1.symm⟩
  have hL_odd : Odd L.length := (by by_cases he : Even d; rw [hL_len.1 he]; exact Nat.Even.sub_odd (by omega) he (by decide); rw [hL_len.2 he]; exact Nat.Odd.sub_even (by omega) (Nat.not_even_iff_odd.1 he) (by decide))
  let h_m := L.formPerm; refine ⟨σ₀, h_m, u₀, u₁, hdu.1, hdu.2.2.2.2.2.2.2.2.2.2.2.2.1, hdu.2.2.2.1, hdu.2.2.2.2.1, hdu.2.2.2.2.2.2.1, hdu.2.2.2.2.2.2.2.1, hdu.2.2.2.2.2.2.2.2.2.1, hdu.2.2.2.2.2.2.2.2.2.2.1, (isThreeCycle_formPerm hdu.1 hdu.2.1 hdu.2.2.1).mem_alternatingGroup, hform_alt L hL_nd hL_odd, List.formPerm_apply_of_notMem ?_, ?_, hσ0_fix, ?_⟩
  · intro hx; simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton, rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
    split_ifs at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;> rcases hx with ((hx | hx) | h)
    · rcases hx with h | h | h; exact hdu.2.2.2.1 h.symm; exact hdu.2.2.2.2.1 h.symm; exact hdu.2.2.2.2.2.1 h.symm
    · exact hx.1 rfl
    · exact hve.1 h.symm
    · rcases hx with h | h; exact hdu.2.2.2.1 h.symm; exact hdu.2.2.2.2.2.1 h.symm
    · exact hx.1 rfl
    · exact hve.1 h.symm
  · intro hfix; have hp0 : partAct h_m P₀ = P₀ := hfix 0
    have hL_len3 : 3 ≤ L.length := by by_cases he : Even d <;> [have := hL_len.1 he; have := hL_len.2 he] <;> omega
    have hget_last : L[L.length - 1] = v_end := by dsimp [L]; split_ifs <;> simp [List.getElem_append_right]
    have hget_0 : L[0] = u₀ := by dsimp [L]; split_ifs <;> rfl
    have hget_1 : L[1] = if Even d then u₁ else u₂ := by dsimp [L]; split_ifs <;> rfl
    have hm0 : (L.length - 1 + 1) % L.length = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hl1 : h_m v_end = u₀ := by
      rw [← hget_last, List.formPerm_apply_getElem _ hL_nd (L.length - 1) (by omega)]; simp only [hm0, hget_0]
    have hm1 : (0 + 1) % L.length = 1 := Nat.mod_eq_of_lt (by omega)
    have hl2 : h_m u₀ = if Even d then u₁ else u₂ := by
      rw [← hget_0, List.formPerm_apply_getElem _ hL_nd 0 (by omega)]; simp only [hm1, hget_1]
    have hsame : (∃ B ∈ (partAct h_m P₀).1, h_m v_end ∈ B ∧ h_m u₀ ∈ B) ↔ ∃ B ∈ P₀.1, v_end ∈ B ∧ u₀ ∈ B := (by simp only [partAct_swap_mem_iff]; exact ⟨fun ⟨_, ⟨B₀, hB₀, rfl⟩, hv, hu⟩ => by obtain ⟨w1, hw1, he1⟩ := Finset.mem_map.1 hv; obtain ⟨w2, hw2, he2⟩ := Finset.mem_map.1 hu; exact ⟨B₀, hB₀, h_m.injective he1 ▸ hw1, h_m.injective he2 ▸ hw2⟩, fun ⟨B₀, hB₀, hv, hu⟩ => ⟨_, ⟨B₀, hB₀, rfl⟩, Finset.mem_map_of_mem _ hv, Finset.mem_map_of_mem _ hu⟩⟩); rw [hp0, hl1, hl2] at hsame; have hdiv_eq : u₀.1 / a = (if Even d then u₁ else u₂).1 / a := (by split_ifs; exact hdu.2.2.2.2.2.2.2.2.2.2.2.2.1; exact hdu.2.2.2.2.2.2.2.2.2.2.2.2.1.trans hdu.2.2.2.2.2.2.2.2.2.2.2.2.2); obtain ⟨_, hB, hvB, huB⟩ := hsame.1 ⟨_, Finset.mem_image.2 ⟨⟨u₀.1 / a, Nat.div_lt_of_lt_mul u₀.2⟩, Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdiv_eq.symm⟩⟩; obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hB; simp only [Finset.mem_filter] at hvB huB; exact hve.2.2.2.2 (hvB.2.trans huB.2.symm)
  · intro g hg hgx; let H := Subgroup.closure ({σ₀, h_m} : Set (Perm (Fin d))); have hσ0H : σ₀ ∈ H := Subgroup.subset_closure (Or.inl rfl); have hhmH : h_m ∈ H := Subgroup.subset_closure (Or.inr rfl)
    have hmul_c3_1 : ∀ p q r : Fin d, p ≠ q → p ≠ r → q ≠ r → u₀ ≠ p → u₀ ≠ q → u₀ ≠ r → (c3 u₀ p q)⁻¹ * c3 p q r = c3 u₀ q r := fun p q r hpq hpr hqr hup huq hur => Perm.ext fun z => by simp only [Perm.mul_apply, hc3_swap, mul_inv_rev, Equiv.swap_inv]; by_cases h1 : z = u₀ <;> by_cases h2 : z = p <;> by_cases h3 : z = q <;> by_cases h4 : z = r <;> simp [Equiv.swap_apply_def, hpq, hpr, hqr, hup, huq, hur, hpq.symm, hpr.symm, hqr.symm, hup.symm, huq.symm, hur.symm, h1, h2, h3, h4]
    have hmul_c3_2 : ∀ p q : Fin d, u₀ ≠ u₁ → u₀ ≠ p → u₀ ≠ q → u₁ ≠ p → u₁ ≠ q → p ≠ q → c3 u₀ p q * c3 u₀ u₁ p = c3 u₀ u₁ q := fun p q h01 h0p h0q h1p h1q hpq => Perm.ext fun z => by simp only [Perm.mul_apply, hc3_swap]; by_cases h1 : z = u₀ <;> by_cases h2 : z = u₁ <;> by_cases h3 : z = p <;> by_cases h4 : z = q <;> simp [Equiv.swap_apply_def, h01, h0p, h0q, h1p, h1q, hpq, h01.symm, h0p.symm, h0q.symm, h1p.symm, h1q.symm, hpq.symm, h1, h2, h3, h4]
    have hne_idx : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i] ≠ L[j] := fun i j hi hj hij e => hij (congrArg Fin.val (hL_nd.get_inj_iff.1 e))
    have h_star : ∀ z : Fin d, z ≠ x₀ → z ≠ u₀ → z ≠ u₁ → c3 u₀ u₁ z ∈ H := by
      have hu1_not : ¬ Even d → u₁ ∉ L := fun hodd hm => by
        simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_singleton, rest, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, ite_eq_right hodd] at hm
        rcases hm with ((h | h) | hm) | h; exact hdu.1 h.symm; exact hdu.2.2.1 h; exact hm.2.2.1 rfl; exact hve.2.2.1.symm h
      have hfm_lt : ∀ k (hk : k + 1 < L.length), h_m (L[k]'(by omega)) = L[k + 1] := fun k hk => (List.formPerm_apply_getElem _ hL_nd k (by omega)).trans (by simp only [Nat.mod_eq_of_lt hk])
      have hc3_star_odd : ¬ Even d → ∀ k : ℕ, 1 ≤ k → ∀ hkl : k < L.length, c3 u₀ u₁ L[k] ∈ H := fun hodd => by
        have hL_pos : 0 < L.length := by rw [hL_len.2 hodd]; dsimp [d] at hd8'; omega
        have hstep : ∀ k (hk : k + 1 < L.length), c3 (L[k]'(by omega)) u₁ L[k + 1] ∈ H := fun k hk => by
          induction k with
          | zero => rw [show L[0] = u₀ from by dsimp [L]; simp [hodd], show L[1] = u₂ from by dsimp [L]; simp [hodd]]; exact hσ0H
          | succ k ih =>
            have hk0 : k + 1 < L.length := by omega
            have hconj := H.mul_mem (H.mul_mem hhmH (ih hk0)) (H.inv_mem hhmH)
            rwa [hc3_conj, hfm_lt k hk0, hfm_lt (k + 1) hk, List.formPerm_apply_of_notMem (hu1_not hodd)] at hconj
        intro k hk1 hkl; induction k with
        | zero => omega
        | succ k ih =>
          rcases Nat.eq_or_lt_of_le hk1 with h1 | hk2
          · obtain rfl : k = 0 := by omega
            rw [show L[1] = u₂ from by dsimp [L]; simp [hodd]]; exact hσ0H
          · have hk1' : k < L.length := by omega
            have h_ih := ih (by omega) hk1'
            have hs := hstep k hkl
            have hL0 : L[0] = u₀ := by dsimp [L]; simp [hodd]
            have hne1 : u₀ ≠ L[k] := by rw [← hL0]; exact hne_idx 0 k hL_pos hk1' (by omega)
            have hne2 : u₀ ≠ L[k + 1] := by rw [← hL0]; exact hne_idx 0 (k + 1) hL_pos hkl (by omega)
            have hne3 : L[k] ≠ L[k + 1] := hne_idx k (k + 1) hk1' hkl (by omega)
            have hne4 : u₁ ≠ L[k] := fun hu => hu1_not hodd (hu ▸ List.getElem_mem hk1')
            have hne5 : u₁ ≠ L[k + 1] := fun hu => hu1_not hodd (hu ▸ List.getElem_mem hkl)
            have hrel : (c3 u₀ u₁ L[k])⁻¹ * (c3 L[k] u₁ L[k + 1])⁻¹ = c3 u₀ L[k] L[k + 1] := Perm.ext fun z => by
              simp only [Perm.mul_apply, hc3_swap, mul_inv_rev, Equiv.swap_inv]
              by_cases h1 : z = u₀ <;> by_cases h2 : z = u₁ <;> by_cases h3 : z = L[k] <;> by_cases h4 : z = L[k + 1] <;>
                simp [Equiv.swap_apply_def, hdu.1, hdu.1.symm, hne1, hne1.symm, hne2, hne2.symm, hne3, hne3.symm, hne4, hne4.symm, hne5, hne5.symm, h1, h2, h3, h4]
            rw [← hmul_c3_2 _ _ hdu.1 hne1 hne2 hne4 hne5 hne3]
            exact H.mul_mem (hrel ▸ H.mul_mem (H.inv_mem h_ih) (H.inv_mem hs)) h_ih
      have hc3_star_even : Even d → ∀ k : ℕ, 2 ≤ k → ∀ hkl : k < L.length, c3 u₀ u₁ L[k] ∈ H := fun heven => by
        have hL_ge2 : 2 ≤ L.length := by rw [hL_len.1 heven]; dsimp [d] at hd8'; omega
        have hstep : ∀ k (hk : k + 2 < L.length), c3 (L[k]'(by omega)) (L[k + 1]'(by omega)) L[k + 2] ∈ H := fun k hk => by
          induction k with
          | zero => rw [show L[0] = u₀ from by dsimp [L]; simp [heven], show L[1] = u₁ from by dsimp [L]; simp [heven], show L[2] = u₂ from by dsimp [L]; simp [heven]]; exact hσ0H
          | succ k ih =>
            have hk0 : k + 2 < L.length := by omega
            have hconj := H.mul_mem (H.mul_mem hhmH (ih hk0)) (H.inv_mem hhmH)
            rwa [hc3_conj, hfm_lt k (by omega), hfm_lt (k + 1) hk0, hfm_lt (k + 2) hk] at hconj
        have hL0 : L[0] = u₀ := by dsimp [L]; simp [heven]
        have hL1 : L[1] = u₁ := by dsimp [L]; simp [heven]
        have h0p : ∀ k (hk1 : 1 ≤ k) (hkl : k + 1 < L.length), c3 u₀ (L[k]'(Nat.lt_of_succ_lt hkl)) L[k + 1] ∈ H := fun k hk1 hkl => by
          induction k with
          | zero => cases hk1
          | succ k ih =>
            rcases Nat.eq_or_lt_of_le hk1 with h1 | hk2
            · obtain rfl : k = 0 := Nat.succ.inj h1.symm
              rw [show L[1] = u₁ from hL1, show L[2] = u₂ from by dsimp [L]; simp [heven]]; exact hσ0H
            · have hk1' : k + 1 < L.length := Nat.lt_of_succ_lt hkl
              have hk0 : k < L.length := Nat.lt_of_succ_lt hk1'
              have h0lt : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le k) hk0
              have h_ih := ih (Nat.le_of_lt_succ hk2) hk1'
              have hs := hstep k hkl
              have h12 := hne_idx k (k + 1) hk0 hk1' (Nat.ne_of_lt (Nat.lt_succ_self k))
              have h13 := hne_idx k (k + 2) hk0 hkl (Nat.ne_of_lt (Nat.lt_trans (Nat.lt_succ_self k) (Nat.lt_succ_self (k + 1))))
              have h23 := hne_idx (k + 1) (k + 2) hk1' hkl (Nat.ne_of_lt (Nat.lt_succ_self (k + 1)))
              have h01 : u₀ ≠ L[k] := hL0 ▸ hne_idx 0 k h0lt hk0 (Nat.ne_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_succ_lt_succ hk2)))
              have h02 : u₀ ≠ L[k + 1] := hL0 ▸ hne_idx 0 (k + 1) h0lt hk1' (Nat.succ_ne_zero k).symm
              have h03 : u₀ ≠ L[k + 2] := hL0 ▸ hne_idx 0 (k + 2) h0lt hkl (Nat.succ_ne_zero (k + 1)).symm
              rw [← hmul_c3_1 _ _ _ h12 h13 h23 h01 h02 h03]; exact H.mul_mem (H.inv_mem h_ih) hs
        intro k hk2 hkl; induction k with
        | zero => cases hk2
        | succ k ih =>
          rcases Nat.eq_or_lt_of_le hk2 with h2 | hk3
          · obtain rfl : k = 1 := Nat.succ.inj h2.symm
            rw [show L[2] = u₂ from by dsimp [L]; simp [heven]]; exact hσ0H
          · have hk2' : 2 ≤ k := Nat.le_of_lt_succ hk3
            have hk1' : k < L.length := Nat.lt_of_succ_lt hkl
            have h0lt : 0 < L.length := Nat.lt_of_le_of_lt (Nat.zero_le k) hk1'
            have h1lt : 1 < L.length := Nat.lt_trans (by decide : 1 < 2) (Nat.lt_of_le_of_lt hk2' hk1')
            have h_ih := ih hk2' hk1'
            have hm := h0p k (Nat.le_trans (by decide) hk2') hkl
            have h01 : u₀ ≠ L[k] := hL0 ▸ hne_idx 0 k h0lt hk1' (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 0 < 2) hk2'))
            have h02 : u₀ ≠ L[k + 1] := hL0 ▸ hne_idx 0 (k + 1) h0lt hkl (Nat.succ_ne_zero k).symm
            have h11 : u₁ ≠ L[k] := hL1 ▸ hne_idx 1 k h1lt hk1' (Nat.ne_of_lt (Nat.lt_of_lt_of_le (by decide : 1 < 2) hk2'))
            have h12 : u₁ ≠ L[k + 1] := hL1 ▸ hne_idx 1 (k + 1) h1lt hkl (Nat.ne_of_lt (Nat.succ_lt_succ (Nat.lt_of_lt_of_le (by decide) hk2')))
            have h23 : L[k] ≠ L[k + 1] := hne_idx k (k + 1) hk1' hkl (Nat.ne_of_lt (Nat.lt_succ_self k))
            rw [← hmul_c3_2 _ _ hdu.1 h01 h02 h11 h12 h23]; exact H.mul_mem hm h_ih
      intro z hzx hzu0 hzu1; by_cases he : Even d
      · obtain ⟨k, hkl, rfl⟩ := List.mem_iff_getElem.1 ((hL_mem z hzx).1 he)
        have hlen_ge : 2 ≤ L.length := by rw [hL_len.1 he]; dsimp [d] at hd8'; omega
        have hk2 : 2 ≤ k := by
          by_contra hlt
          have h0 : L[0] = u₀ := by dsimp [L]; simp [he]
          have h1 : L[1] = u₁ := by dsimp [L]; simp [he]
          by_cases hk0 : k = 0
          · subst hk0; exact hzu0 h0
          · have hk1 : k = 1 := by omega
            subst hk1; exact hzu1 h1
        exact hc3_star_even he k hk2 hkl
      · obtain ⟨k, hkl, rfl⟩ := List.mem_iff_getElem.1 (((hL_mem z hzx).2 he).resolve_left hzu1)
        have hlen_ge : 1 ≤ L.length := by rw [hL_len.2 he]; dsimp [d] at hd8'; omega
        have hk1 : 1 ≤ k := by
          by_contra hlt
          have h0 : L[0] = u₀ := by dsimp [L]; simp [he]
          have hk0 : k = 0 := by omega
          subst hk0; exact hzu0 h0
        exact hc3_star_odd he k hk1 hkl
    have hc3_all : ∀ x y z : Fin d, x ≠ x₀ → y ≠ x₀ → z ≠ x₀ → x ≠ y → x ≠ z → y ≠ z → c3 x y z ∈ H := fun x y z hx hy hz hxy hxz hyz => by
      have hc0 : ∀ p q : Fin d, p ≠ x₀ → q ≠ x₀ → p ≠ u₀ → q ≠ u₀ → p ≠ q → c3 u₀ p q ∈ H := fun p q hp hq hpu hqu hpq => by
        by_cases hpu1 : p = u₁; { subst hpu1; exact h_star q hq hqu hpq.symm }
        by_cases hqu1 : q = u₁
        · subst hqu1
          rw [show c3 u₀ p u₁ = (c3 u₀ u₁ p)⁻¹ from f1_c3_inv u₀ u₁ p hdu.1 hpu.symm (Ne.symm hpu1)]
          exact H.inv_mem (h_star p hp hpu hpu1)
        have hc := H.mul_mem (H.mul_mem (H.inv_mem (h_star q hq hqu hqu1)) (h_star p hp hpu hpu1)) (h_star q hq hqu hqu1)
        rw [show (c3 u₀ u₁ q)⁻¹ * c3 u₀ u₁ p * c3 u₀ u₁ q = (c3 u₀ u₁ q)⁻¹ * c3 u₀ u₁ p * ((c3 u₀ u₁ q)⁻¹)⁻¹ by simp] at hc
        have hqu1' : u₁ ≠ q := Ne.symm hqu1
        have h1 : (c3 u₀ u₁ q)⁻¹ u₀ = q := by rw [Perm.inv_eq_iff_eq, f1_c3_eval u₀ u₁ q q hdu.1 hqu.symm hqu1', ite_eq_right hqu, ite_eq_right hqu1, ite_eq_left rfl]
        have h2 : (c3 u₀ u₁ q)⁻¹ u₁ = u₀ := by rw [Perm.inv_eq_iff_eq, f1_c3_eval u₀ u₁ q u₀ hdu.1 hqu.symm hqu1', ite_eq_left rfl]
        have h3 : (c3 u₀ u₁ q)⁻¹ p = p := by rw [Perm.inv_eq_iff_eq, f1_c3_eval u₀ u₁ q p hdu.1 hqu.symm hqu1', ite_eq_right hpu, ite_eq_right hpu1, ite_eq_right hpq]
        have h4 : c3 q u₀ p = c3 u₀ p q := (f1_c3_rot q u₀ p hqu hpq.symm hpu.symm).symm
        rwa [hc3_conj, h1, h2, h3, h4] at hc
      by_cases hxu : x = u₀; { subst hxu; exact hc0 y z hy hz hxy.symm hxz.symm hyz }
      by_cases hyu : y = u₀; { subst hyu; rw [show c3 x u₀ z = c3 u₀ z x from (f1_c3_rot x u₀ z hxy hxz hyz).symm]; exact hc0 z x hz hx hyz.symm hxy hxz.symm }
      by_cases hzu : z = u₀; { subst hzu; rw [show c3 x y u₀ = c3 u₀ x y from f1_c3_rot u₀ x y hxz.symm hyz.symm hxy]; exact hc0 x y hx hy hxz hyz hxy }
      dsimp only [c3]; rw [← f1_c3_mul u₀ x y z (Ne.symm hxu) (Ne.symm hyu) (Ne.symm hzu) hxy hxz hyz]
      exact H.mul_mem (hc0 z x hz hx hzu hxu hxz.symm) (hc0 x y hx hy hxu hyu hxy)
    have hgx0 : g x₀ = x₀ := hgx
    let S := {z : Fin d // z ≠ x₀}; let toD : Perm S →* Perm (Fin d) := Equiv.Perm.ofSubtype (p := (· ≠ x₀))
    let gS : Perm S := g.subtypePerm fun z => ⟨fun hz e => hz (by rw [e, hgx0]), fun hz e => hz (g.injective (e.trans hgx0.symm))⟩
    have hgS_eq : toD gS = g := Perm.ext fun z => by
      by_cases h : z = x₀
      · subst h; rw [Equiv.Perm.ofSubtype_apply_of_not_mem gS (not_not.2 rfl), hgx0]
      · exact Equiv.Perm.ofSubtype_apply_of_mem gS h
    have hgS_alt : gS ∈ alternatingGroup S := by rw [Perm.mem_alternatingGroup, ← Equiv.Perm.sign_ofSubtype gS, hgS_eq]; exact Perm.mem_alternatingGroup.1 hg
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating] at hgS_alt
    have hmap : toD gS ∈ H := by
      rw [← Subgroup.mem_comap (f := toD)]
      refine (Subgroup.closure_le (Subgroup.comap toD H)).2 ?_ hgS_alt
      intro τ hτ; change toD τ ∈ H; obtain ⟨s, hs⟩ := Finset.card_pos.1 (by rw [hτ.card_support]; omega); have hxs := Perm.mem_support.1 hs; have hco : τ.cycleOf s = τ := hτ.isCycle.cycleOf_eq hxs; have hlen : (τ.toList s).length = 3 := by rw [Perm.length_toList, hco, hτ.card_support]
      have hnd := Perm.nodup_toList τ s; have hform : (τ.toList s).formPerm = τ := by rw [Perm.formPerm_toList, hco]
      match hl : τ.toList s, hlen with
      | [a', b', c'], _ =>
        rw [hl] at hnd hform; simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true] at hnd
        rw [← hform, show toD (List.formPerm [a', b', c']) = c3 a'.1 b'.1 c'.1 by
          rw [show List.formPerm [a', b', c'] = Equiv.swap a' b' * Equiv.swap b' c' from rfl]
          change Equiv.Perm.ofSubtype (Equiv.swap a' b' * Equiv.swap b' c') = c3 a'.1 b'.1 c'.1
          rw [map_mul, Equiv.Perm.ofSubtype_swap_eq, Equiv.Perm.ofSubtype_swap_eq]
          ext z
          by_cases hz : z = x₀
          · subst z; simp [c3, List.formPerm_cons_cons, List.formPerm_singleton, Equiv.swap_apply_def, a'.2, b'.2, c'.2]
          · simp [c3, List.formPerm_cons_cons, List.formPerm_singleton, Equiv.swap_apply_def, hz, a'.2, b'.2, c'.2]]
        exact hc3_all a'.1 b'.1 c'.1 a'.2 b'.2 c'.2 (Subtype.coe_ne_coe.2 hnd.1.1) (Subtype.coe_ne_coe.2 hnd.1.2) (Subtype.coe_ne_coe.2 hnd.2)
    simpa [hgS_eq] using hmap

theorem paF1_alt_stab_P0_pair {a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b) {u₁ u₂ v₁ v₂ : Fin (a * b)} (hu : u₁ ≠ u₂) (hud : u₁.1 / a = u₂.1 / a) (hv : v₁ ≠ v₂) (hvd : v₁.1 / a = v₂.1 / a) :
    let P₀ := baseEquipartitionAB a b (by omega) (by omega); ∃ g ∈ alternatingGroup (Fin (a * b)), partAct g P₀ = P₀ ∧ g u₁ = v₁ ∧ g u₂ = v₂ := by
  classical
  let d := a * b; let P₀ := baseEquipartitionAB a b (by omega) (by omega)
  let eBA : Fin b × Fin a ≃ Fin d := ⟨fun p => ⟨p.1.1 * a + p.2.1, by dsimp [d]; nlinarith [p.1.isLt, p.2.isLt]⟩, fun z => (⟨z.1 / a, Nat.div_lt_of_lt_mul (by dsimp [d] at z; exact z.isLt)⟩, ⟨z.1 % a, Nat.mod_lt _ (by omega)⟩), fun ⟨q, r⟩ => Prod.ext (Fin.ext (by simp [Nat.mul_comm q.1 a, Nat.mul_add_div (by omega : 0 < a), Nat.div_eq_of_lt r.2])) (Fin.ext (by simp [Nat.mul_comm q.1 a, Nat.mod_eq_of_lt r.2])), fun z => Fin.ext (Nat.div_add_mod' z.1 a)⟩
  let wrBA : Perm (Fin b) → (Fin b → Perm (Fin a)) → Perm (Fin d) := fun σb σa => Equiv.permCongr eBA ⟨fun p => (σb p.1, σa p.1 p.2), fun p => (σb⁻¹ p.1, (σa (σb⁻¹ p.1))⁻¹ p.2), fun p => by simp, fun p => by simp⟩
  have hwr_P0 : ∀ σb σa, partAct (wrBA σb σa) P₀ = P₀ := fun σb σa => Subtype.ext <| by
    have hdiv : ∀ z : Fin d, (wrBA σb σa z).1 / a = (σb ⟨z.1 / a, Nat.div_lt_of_lt_mul (by dsimp [d] at z; exact z.isLt)⟩).1 := fun z => by simpa [wrBA, eBA] using congrArg (fun p : Fin b × Fin a => p.1.1) (eBA.left_inv (σb ⟨z.1 / a, _⟩, σa _ ⟨z.1 % a, _⟩))
    ext B; rw [partAct_swap_mem_iff]; simp only [P₀, baseEquipartitionAB, Finset.mem_image, Finset.mem_univ, true_and]
    have hB : ∀ j : Fin b, ((Finset.univ : Finset (Fin d)).filter fun z => z.1 / a = j.1).map (wrBA σb σa).toEmbedding = Finset.univ.filter fun z => z.1 / a = (σb j).1 := fun j => by
      ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨w, hw, hwz⟩ => hwz ▸ by rw [hdiv w]; exact congrArg (fun q : Fin b => (σb q).1) (Fin.ext hw), fun hz => ⟨(wrBA σb σa)⁻¹ z, by have h := hdiv ((wrBA σb σa)⁻¹ z); rw [show (wrBA σb σa) ((wrBA σb σa)⁻¹ z) = z from by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply], hz] at h; exact congrArg Fin.val (σb.injective (Fin.ext h.symm)), by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩⟩
    exact ⟨fun ⟨_, ⟨j, rfl⟩, hBeq⟩ => ⟨σb j, by rw [← hB j, hBeq]⟩, fun ⟨j, hj⟩ => ⟨_, ⟨σb⁻¹ j, rfl⟩, by rw [hB (σb⁻¹ j), show σb (σb⁻¹ j) = j from by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply], ← hj]⟩⟩
  let qu := (eBA.symm u₁).1; let ru₁ := (eBA.symm u₁).2; let ru₂ := (eBA.symm u₂).2; let qv := (eBA.symm v₁).1; let rv₁ := (eBA.symm v₁).2; let rv₂ := (eBA.symm v₂).2
  have hqu2 : (eBA.symm u₂).1 = qu := Fin.ext hud.symm; have hqv2 : (eBA.symm v₂).1 = qv := Fin.ext hvd.symm; have hru : ru₁ ≠ ru₂ := fun h => hu (eBA.symm.injective (Prod.ext hqu2.symm h)); have hrv : rv₁ ≠ rv₂ := fun h => hv (eBA.symm.injective (Prod.ext hqv2.symm h))
  let s₁ := Equiv.swap ru₁ rv₁; let πa := Equiv.swap (s₁ ru₂) rv₂ * s₁
  have hπa1 : πa ru₁ = rv₁ := by change (Equiv.swap (s₁ ru₂) rv₂) (s₁ ru₁) = rv₁; rw [show s₁ ru₁ = rv₁ by simp [s₁], Equiv.swap_apply_of_ne_of_ne (fun h => hru (s₁.injective (by simp [s₁, h.symm]))) hrv]
  have hπa2 : πa ru₂ = rv₂ := by change (Equiv.swap (s₁ ru₂) rv₂) (s₁ ru₂) = rv₂; simp
  let τ₀ := wrBA (Equiv.swap qu qv) (fun q => if q = qu then πa else 1)
  have hτ_eval : ∀ (σb : Perm (Fin b)) (σa : Fin b → Perm (Fin a)) (q : Fin b) (r : Fin a), wrBA σb σa (eBA (q, r)) = eBA (σb q, σa q r) := fun σb σa q r => by dsimp [wrBA]; simp
  have hτ1 : τ₀ u₁ = v₁ := by
    rw [← eBA.apply_symm_apply u₁, ← eBA.apply_symm_apply v₁]
    have h1 := hτ_eval (Equiv.swap qu qv) (fun q => if q = qu then πa else 1) qu ru₁
    change τ₀ (eBA (qu, ru₁)) = eBA (qv, rv₁); rw [h1]; simp [hπa1]
  have hτ2 : τ₀ u₂ = v₂ := by
    have he : eBA (qu, ru₂) = u₂ := by simp [ru₂, ← hqu2]
    have hv' : eBA (qv, rv₂) = v₂ := by simp [rv₂, ← hqv2]
    have h2 := hτ_eval (Equiv.swap qu qv) (fun q => if q = qu then πa else 1) qu ru₂
    rw [← he, ← hv']; change τ₀ (eBA (qu, ru₂)) = _; rw [h2]; simp [hπa2]
  by_cases hs : τ₀ ∈ alternatingGroup (Fin d); · exact ⟨τ₀, hs, hwr_P0 (Equiv.swap qu qv) (fun q => if q = qu then πa else 1), hτ1, hτ2⟩
  · let q' : Fin b := if qv.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hq' : q' ≠ qv := by dsimp [q']; split_ifs with hq0 <;> intro e <;> have h1 := congrArg Fin.val e <;> simp only at h1 <;> omega
    let sfix := Equiv.swap (eBA (q', ⟨0, by omega⟩)) (eBA (q', ⟨1, by omega⟩))
    have hsfix_ne : eBA (q', ⟨0, by omega⟩) ≠ eBA (q', ⟨1, by omega⟩) := fun h => by
      have h0 := congrArg (fun x => (eBA.symm x).2.1) h
      simp only [Equiv.symm_apply_apply] at h0; omega
    have hsfix_wr : sfix = wrBA (1 : Perm (Fin b)) (fun q => if q = q' then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else (1 : Perm (Fin a))) := by
      ext z; obtain ⟨⟨q, r⟩, rfl⟩ := eBA.surjective z
      have hwr_ev := hτ_eval (1 : Perm (Fin b)) (fun q => if q = q' then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else (1 : Perm (Fin a))) q r
      rw [hwr_ev]
      by_cases hq : q = q' <;> by_cases hr0 : r = ⟨0, by omega⟩ <;> by_cases hr1 : r = ⟨1, by omega⟩ <;> simp [sfix, hq, hr0, hr1, Equiv.swap_apply_def, Fin.ext_iff]
    have hP0_τ : partAct τ₀ P₀ = P₀ := hwr_P0 (Equiv.swap qu qv) (fun q => if q = qu then πa else 1)
    have hP0_sfix : partAct sfix P₀ = P₀ := by rw [hsfix_wr]; exact hwr_P0 (1 : Perm (Fin b)) (fun q => if q = q' then Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ else (1 : Perm (Fin a)))
    have hsτ : Equiv.Perm.sign τ₀ = -1 := (Int.units_eq_one_or (Equiv.Perm.sign τ₀)).resolve_left fun h => hs (Perm.mem_alternatingGroup.2 h)
    refine ⟨sfix * τ₀, by rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hsfix_ne, hsτ]; rfl, ?_, ?_, ?_⟩
    · change partActHom a b d (sfix * τ₀) P₀ = P₀
      rw [map_mul, Perm.mul_apply]; change partActHom a b d sfix (partAct τ₀ P₀) = P₀; rw [hP0_τ]
      exact hP0_sfix
    · rw [Perm.mul_apply, hτ1]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hq' (by have hh := congrArg (fun x => (eBA.symm x).1) h; rw [eBA.symm_apply_apply] at hh; exact hh.symm)) (fun h => hq' (by have hh := congrArg (fun x => (eBA.symm x).1) h; rw [eBA.symm_apply_apply] at hh; exact hh.symm))
    · rw [Perm.mul_apply, hτ2]
      exact Equiv.swap_apply_of_ne_of_ne (fun h => hq' (by have hh := congrArg (fun x => (eBA.symm x).1) h; rw [eBA.symm_apply_apply] at hh; exact hh.symm.trans hqv2)) (fun h => hq' (by have hh := congrArg (fun x => (eBA.symm x).1) h; rw [eBA.symm_apply_apply] at hh; exact hh.symm.trans hqv2))

theorem f1_graph_aut_of_wr {n : ℕ} (cand : CartProdCand n) (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (hO_nd : O_glob.Nodup) (blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m))) (w : Wr cand.m cand.l)
    (hO_w : ∀ cp ∈ O_glob, (w.right cp.1, cp.2.trans (w.left (w.right cp.1)).toEmbedding) ∈ O_glob) (hblk_w : ∀ p ∈ f1PairEnum cand O_glob, (p ∈ blk ↔ (w.right p.1, p.2.1.trans (w.left (w.right p.1)).toEmbedding, p.2.2.trans (w.left (w.right p.1)).toEmbedding) ∈ blk)) :
    ∃ g_V : Perm (Fin O_glob.length), (∀ u, O_glob.get (g_V u) = (w.right (O_glob.get u).1, (O_glob.get u).2.trans (w.left (w.right (O_glob.get u).1)).toEmbedding)) ∧ ∀ i j, (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj (g_V i) (g_V j) ↔ (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj i j := by
  let g_V : Perm (Fin O_glob.length) := Equiv.ofBijective (fun i => ⟨O_glob.idxOf (w.right (O_glob.get i).1, (O_glob.get i).2.trans (w.left (w.right (O_glob.get i).1)).toEmbedding), List.idxOf_lt_length_of_mem (hO_w _ (List.get_mem _ _))⟩) ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun i j hij => hO_nd.get_inj_iff.1 <| by
    have h := congrArg Fin.val hij
    have hi : O_glob.idxOf (w.right (O_glob.get i).1, (O_glob.get i).2.trans (w.left (w.right (O_glob.get i).1)).toEmbedding) < O_glob.length := List.idxOf_lt_length_of_mem (hO_w _ (List.get_mem _ _))
    have hj : O_glob.idxOf (w.right (O_glob.get j).1, (O_glob.get j).2.trans (w.left (w.right (O_glob.get j).1)).toEmbedding) < O_glob.length := List.idxOf_lt_length_of_mem (hO_w _ (List.get_mem _ _))
    have h' : O_glob[O_glob.idxOf (w.right (O_glob.get i).1, (O_glob.get i).2.trans (w.left (w.right (O_glob.get i).1)).toEmbedding)]'hi = O_glob[O_glob.idxOf (w.right (O_glob.get j).1, (O_glob.get j).2.trans (w.left (w.right (O_glob.get j).1)).toEmbedding)]'hj :=
      congrArg (fun idx : Fin O_glob.length => O_glob[idx.1]'idx.2) (Fin.ext h)
    rw [List.getElem_idxOf, List.getElem_idxOf] at h'
    exact Prod.ext ((w.right).injective (Prod.ext_iff.1 h').1) (DFunLike.ext _ _ fun k => (w.left _).injective (by have hk := congrFun (congrArg DFunLike.coe (Prod.ext_iff.1 h').2) k; rw [show w.right (O_glob.get i).1 = w.right (O_glob.get j).1 from congrArg Prod.fst h'] at hk; exact hk)), rfl⟩)
  have hgV_get : ∀ u, O_glob.get (g_V u) = (w.right (O_glob.get u).1, (O_glob.get u).2.trans (w.left (w.right (O_glob.get u).1)).toEmbedding) := fun u => List.getElem_idxOf _
  refine ⟨g_V, hgV_get, fun i j => ?_⟩
  simp only [f1GraphOfPairOrb, GraphData.toGraph, ne_eq, decide_eq_true_eq, EmbeddingLike.apply_eq_iff_eq, hgV_get]
  refine and_congr_right fun hij => ?_
  by_cases h1c : (O_glob.get i).1 = (O_glob.get j).1
  · by_cases hω : (O_glob.get i).2 = (O_glob.get j).2; · exfalso; exact hij (hO_nd.get_inj_iff.1 (Prod.ext h1c hω))
    have h1c' : O_glob[i.1].1 = O_glob[j.1].1 := h1c; have hω' : O_glob[i.1].2 ≠ O_glob[j.1].2 := hω
    have hp1i : ((O_glob.get i).1, (O_glob.get i).2, (O_glob.get j).2) ∈ f1PairEnum cand O_glob := List.mem_flatMap.2 ⟨O_glob.get i, List.get_mem _ i, List.mem_filterMap.2 ⟨O_glob.get j, List.get_mem _ j, by simp [h1c', hω']⟩⟩
    have hp1 : ((O_glob.get j).1, (O_glob.get i).2, (O_glob.get j).2) ∈ f1PairEnum cand O_glob := by simpa only [List.get_eq_getElem, h1c'] using hp1i
    have hp2 : ((O_glob.get j).1, (O_glob.get j).2, (O_glob.get i).2) ∈ f1PairEnum cand O_glob := List.mem_flatMap.2 ⟨O_glob.get j, List.get_mem _ j, List.mem_filterMap.2 ⟨O_glob.get i, List.get_mem _ i, by simp [h1c'.symm, hω'.symm]⟩⟩
    simp only [h1c]
    refine ⟨?_, ?_⟩
    · rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
      · exact Or.inl ⟨trivial, Or.inl (by simpa [h1c] using (hblk_w _ hp1).2 h)⟩
      · exact Or.inl ⟨trivial, Or.inr (by simpa [h1c] using (hblk_w _ hp2).2 h)⟩
      · exact Or.inl ⟨trivial, Or.inr (by simpa [h1c] using (hblk_w _ hp2).2 h)⟩
      · exact Or.inl ⟨trivial, Or.inl (by simpa [h1c] using (hblk_w _ hp1).2 h)⟩
    · rintro (⟨_, h | h⟩ | ⟨_, h | h⟩)
      · exact Or.inl ⟨trivial, Or.inl (by simpa [h1c] using (hblk_w _ hp1).1 h)⟩
      · exact Or.inl ⟨trivial, Or.inr (by simpa [h1c] using (hblk_w _ hp2).1 h)⟩
      · exact Or.inl ⟨trivial, Or.inr (by simpa [h1c] using (hblk_w _ hp2).1 h)⟩
      · exact Or.inl ⟨trivial, Or.inl (by simpa [h1c] using (hblk_w _ hp1).1 h)⟩
  · have h1c' : O_glob[i.1].1 ≠ O_glob[j.1].1 := h1c
    simp [(w.right).injective.ne h1c', (w.right).injective.ne h1c'.symm, h1c', h1c'.symm]

theorem f1_slpMeasure_bounds {n : ℕ} (cand : CartProdCand n) (c₀ : ℤ) :
    (∀ lam cp, slpMeasure (coordTupleSLP cand c₀ 3 lam cp) ≤ 3 * (n * 4 + 4 + (bitLen ((lam : ℤ) ^ 2) + n * bitLen c₀ + 3)) + 4 + (3 * (n * 2 + 2) + 1)) ∧
    (∀ lam p, slpMeasure (f1PairSLP cand c₀ lam p) ≤ 2 * (3 * (n * 4 + 4) + 1) + 4 + (2 * (3 * (bitLen ((lam : ℤ) ^ 2) + n * bitLen c₀ + 3) + 2) + bitLen ((lam : ℤ) ^ 3)) + 2 + 2 * (3 * (n * 2 + 2)) + 3) ∧
    (∀ lam₀ c₁ c B, slpMeasure (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).toSLP ≤ B.length * (3 * (n * 4 + 4) + 4 + (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + (3 * (n * 2 + 2) + 1)) + 4) ∧
    (∀ lam₀ c₁ parts_at d lam hd_eq q, slpMeasure (f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq q) ≤ let M := ((parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.1)).length + ((parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.2)).length; M * (3 * (n * 4 + 4) + 4 + (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + (3 * (n * 2 + 2) + 1)) + n * 4 + 2 * bitLen (lam : ℤ) + bitLen ((lam * lam : ℕ) : ℤ) + n * bitLen c₀ + n * 2 + 24) := by
  have hbl_sq : ∀ (lam : ℕ) (k : ℕ), k ≤ 2 → bitLen ((lam : ℤ) ^ k) ≤ bitLen ((lam : ℤ) ^ 2) + 1 := fun lam k hk => by
    by_cases hl : lam = 0
    · subst hl; unfold bitLen; rcases Nat.eq_zero_or_pos k with rfl | hk0; simp; simp [zero_pow hk0.ne']
    · have hl1 : 1 ≤ lam := Nat.pos_of_ne_zero hl
      have hpow : ((lam : ℤ) ^ k).natAbs ≤ ((lam : ℤ) ^ 2).natAbs := by rw [Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_natCast]; exact Nat.pow_le_pow_right hl1 hk
      unfold bitLen; have := Nat.size_le_size hpow; omega
  have hTup : ∀ lam cp, (coordTupleE cand c₀ 3 lam cp).nodes ≤ 3 * (n * 4 + 4) + 1 ∧ (coordTupleE cand c₀ 3 lam cp).cbits ≤ 3 * (bitLen ((lam : ℤ) ^ 2) + n * bitLen c₀ + 3) + 2 ∧ (coordTupleE cand c₀ 3 lam cp).tdeg ≤ 3 * (n * 2 + 2) := fun lam cp => by
    unfold coordTupleE; set L := (List.finRange 3).map fun j => SExpr.mul (.const ((lam : ℤ) ^ j.1)) (coordFiberE cand c₀ cp.1 (cp.2 j))
    have h1 := SExpr.sum_map_le L (fun e => e.nodes + 1) (n * 4 + 4) fun e he => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 he; have := (coordFiberE_bounds cand c₀ cp.1 (cp.2 j)).1; simp [SExpr.nodes]; omega
    have h2 := SExpr.sum_map_le L SExpr.cbits (bitLen ((lam : ℤ) ^ 2) + n * bitLen c₀ + 3) fun e he => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 he; have := (coordFiberE_bounds cand c₀ cp.1 (cp.2 j)).2.1; simp [SExpr.cbits]; have hbl := hbl_sq lam j.1 (by omega); omega
    have h3 := SExpr.tdeg_sumE_le L (n * 2 + 2) fun e he => by obtain ⟨j, -, rfl⟩ := List.mem_map.1 he; have := (coordFiberE_bounds cand c₀ cp.1 (cp.2 j)).2.2; simp [SExpr.tdeg]; omega
    rw [List.length_map, List.length_finRange] at h1 h2 h3; rw [SExpr.nodes_sumE, SExpr.cbits_sumE]; exact ⟨by omega, by omega, by omega⟩
  have hBlk : ∀ lam₀ c₁ c B, (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).nodes ≤ B.length * (3 * (n * 4 + 4) + 4) + 1 ∧ (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).cbits ≤ B.length * (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + 2 ∧ (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).tdeg ≤ B.length * (3 * (n * 2 + 2) + 1) + 1 := fun lam₀ c₁ c B => by
    unfold f1BlockSymFiberE; set L := B.map fun ω => SExpr.sub (.const (c₁ : ℤ)) (coordTupleE cand c₀ 3 lam₀ (c, ω))
    have h1 := SExpr.sum_map_le L (fun e => e.nodes + 1) (3 * (n * 4 + 4) + 4) fun e he => by obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he; have := (hTup lam₀ (c, ω)).1; simp [SExpr.nodes]; omega
    have h2 := SExpr.sum_map_le L SExpr.cbits (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) fun e he => by obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he; have := (hTup lam₀ (c, ω)).2.1; simp [SExpr.cbits]; omega
    have h3 := SExpr.sum_map_le L SExpr.tdeg (3 * (n * 2 + 2) + 1) fun e he => by obtain ⟨ω, -, rfl⟩ := List.mem_map.1 he; have := (hTup lam₀ (c, ω)).2.2; simp [SExpr.tdeg]; omega
    rw [List.length_map] at h1 h2 h3; rw [SExpr.nodes_prodE, SExpr.cbits_prodE, SExpr.tdeg_prodE]; exact ⟨by omega, by omega, by omega⟩
  refine ⟨fun lam cp => by unfold slpMeasure coordTupleSLP; have := SExpr.size_toSLP (coordTupleE cand c₀ 3 lam cp); have := SExpr.deg_toSLP_le (coordTupleE cand c₀ 3 lam cp); obtain ⟨hn, hc, hd⟩ := hTup lam cp; omega,
    fun lam p => by unfold slpMeasure f1PairSLP; have := SExpr.size_toSLP (SExpr.add (coordTupleE cand c₀ 3 lam (p.1, p.2.1)) (SExpr.mul (.const ((lam : ℤ) ^ 3)) (coordTupleE cand c₀ 3 lam (p.1, p.2.2)))); have := SExpr.deg_toSLP_le (SExpr.add (coordTupleE cand c₀ 3 lam (p.1, p.2.1)) (SExpr.mul (.const ((lam : ℤ) ^ 3)) (coordTupleE cand c₀ 3 lam (p.1, p.2.2)))); obtain ⟨hn1, hc1, hd1⟩ := hTup lam (p.1, p.2.1); obtain ⟨hn2, hc2, hd2⟩ := hTup lam (p.1, p.2.2); simp [SExpr.nodes, SExpr.cbits, SExpr.tdeg] at *; omega,
    fun lam₀ c₁ c B => by
      unfold slpMeasure
      have hs := SExpr.size_toSLP (f1BlockSymFiberE cand c₀ lam₀ c₁ c B)
      have hd := SExpr.deg_toSLP_le (f1BlockSymFiberE cand c₀ lam₀ c₁ c B)
      obtain ⟨hn, hc, htd⟩ := hBlk lam₀ c₁ c B
      calc (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).toSLP.size + (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).toSLP.deg
          ≤ (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).nodes + (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).cbits + (f1BlockSymFiberE cand c₀ lam₀ c₁ c B).tdeg := by omega
        _ ≤ (B.length * (3 * (n * 4 + 4) + 4) + 1) + (B.length * (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + 2) + (B.length * (3 * (n * 2 + 2) + 1) + 1) := by omega
        _ = B.length * (3 * (n * 4 + 4) + 4 + (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + (3 * (n * 2 + 2) + 1)) + 4 := by ring,
    fun lam₀ c₁ parts_at d lam hd_eq q => by
      unfold slpMeasure f1TripSLP
      set b1 := (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.1)
      set b2 := (parts_at q.1).get (Fin.cast (hd_eq q.1).symm q.2.2.2)
      set e := (coordFiberE cand c₀ q.1 q.2.1).add (((SExpr.const (lam : ℤ)).mul (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1)).add ((SExpr.const ((lam * lam : ℕ) : ℤ)).mul (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2)))
      have hs := SExpr.size_toSLP e; have hd := SExpr.deg_toSLP_le e
      obtain ⟨hn1, hc1, htd1⟩ := hBlk lam₀ c₁ q.1 b1
      obtain ⟨hn2, hc2, htd2⟩ := hBlk lam₀ c₁ q.1 b2
      obtain ⟨fn, fc, fd⟩ := coordFiberE_bounds cand c₀ q.1 q.2.1
      have hnds : e.nodes = (coordFiberE cand c₀ q.1 q.2.1).nodes + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).nodes + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).nodes + 6 := by simp [e, SExpr.nodes]; omega
      have hcb : e.cbits = (coordFiberE cand c₀ q.1 q.2.1).cbits + bitLen (lam : ℤ) + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).cbits + bitLen ((lam * lam : ℕ) : ℤ) + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).cbits := by simp [e, SExpr.cbits]; omega
      have htd : e.tdeg ≤ (coordFiberE cand c₀ q.1 q.2.1).tdeg + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).tdeg + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).tdeg + 4 := by simp [e, SExpr.tdeg]; omega
      have hbl : bitLen (lam : ℤ) ≤ bitLen ((lam * lam : ℕ) : ℤ) := by unfold bitLen; exact Nat.add_le_add_right (Nat.size_le_size (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact Nat.le_mul_self lam)) 1
      have hsub_t := Nat.add_le_add (Nat.le_of_eq hs) hd
      calc e.toSLP.size + e.toSLP.deg
          ≤ e.nodes + e.cbits + e.tdeg := hsub_t
        _ ≤ ((coordFiberE cand c₀ q.1 q.2.1).nodes + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).nodes + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).nodes + 6) +
            ((coordFiberE cand c₀ q.1 q.2.1).cbits + bitLen (lam : ℤ) + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).cbits + bitLen ((lam * lam : ℕ) : ℤ) + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).cbits) +
            ((coordFiberE cand c₀ q.1 q.2.1).tdeg + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).tdeg + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).tdeg + 4) := by omega
        _ = ((f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).nodes + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).cbits + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b1).tdeg) +
            ((f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).nodes + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).cbits + (f1BlockSymFiberE cand c₀ lam₀ c₁ q.1 b2).tdeg) +
            ((coordFiberE cand c₀ q.1 q.2.1).nodes + (coordFiberE cand c₀ q.1 q.2.1).cbits + (coordFiberE cand c₀ q.1 q.2.1).tdeg) +
            bitLen (lam : ℤ) + bitLen ((lam * lam : ℕ) : ℤ) + 10 := by ring
        _ ≤ (b1.length * (3 * (n * 4 + 4) + 4) + 1 + (b1.length * (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + 2) + (b1.length * (3 * (n * 2 + 2) + 1) + 1)) +
            (b2.length * (3 * (n * 4 + 4) + 4) + 1 + (b2.length * (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + 2) + (b2.length * (3 * (n * 2 + 2) + 1) + 1)) +
            ((n * 4 + 2) + (n * bitLen c₀ + 1) + (n * 2 + 2)) + bitLen (lam : ℤ) + bitLen ((lam * lam : ℕ) : ℤ) + 10 := by omega
        _ = (b1.length + b2.length) * (3 * (n * 4 + 4) + 4 + (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + (3 * (n * 2 + 2) + 1)) + n * 4 + bitLen (lam : ℤ) + bitLen ((lam * lam : ℕ) : ℤ) + n * bitLen c₀ + n * 2 + 23 := by ring
        _ ≤ (b1.length + b2.length) * (3 * (n * 4 + 4) + 4 + (bitLen (c₁ : ℤ) + 3 * (bitLen ((lam₀ : ℤ) ^ 2) + n * bitLen c₀ + 3) + 4) + (3 * (n * 2 + 2) + 1)) + n * 4 + 2 * bitLen (lam : ℤ) + bitLen ((lam * lam : ℕ) : ℤ) + n * bitLen c₀ + n * 2 + 24 := by omega⟩

theorem f1_pair_setup {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (hO_nd : O_glob.Nodup) (hO_w : ∀ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ → ∀ cp ∈ O_glob, (w.right cp.1, cp.2.trans (w.left (w.right cp.1)).toEmbedding) ∈ O_glob) (c₀ : ℤ) :
    let P_glob := f1PairEnum cand O_glob
    P_glob.Nodup ∧ (∀ w p, cand.wrToPerm w ∈ GalLab f ℓ → p ∈ P_glob → (w.right p.1, p.2.1.trans (w.left (w.right p.1)).toEmbedding, p.2.2.trans (w.left (w.right p.1)).toEmbedding) ∈ P_glob) ∧
    ∀ lam, ∃ act : Perm (Fin f.natDegree) → Fin P_glob.length → Fin P_glob.length, (∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((f1PairSLP cand c₀ lam (P_glob.get j)).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (f1PairSLP cand c₀ lam (P_glob.get j))) ∧ Core.Equivariant ℓ act (fun j => (f1PairSLP cand c₀ lam (P_glob.get j)).toMvPolynomial) ∧ (∀ i j : Fin P_glob.length, (∃ π ∈ GalLab f ℓ, act π i = j) ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ (w.right (P_glob.get i).1, (P_glob.get i).2.1.trans (w.left (w.right (P_glob.get i).1)).toEmbedding, (P_glob.get i).2.2.trans (w.left (w.right (P_glob.get i).1)).toEmbedding) = P_glob.get j) := by
  intro P_glob
  have hP_nd : P_glob.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun cp₁ _ => hO_nd.filterMap fun x y b hx hy => ?_, hO_nd.imp fun {a b} hne x h1 h2 => hne <| ?_⟩
    · split_ifs at hx with h1; swap; cases hx
      split_ifs at hy with h2; swap; cases hy
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
      have h12 := (Option.some.inj hx).trans (Option.some.inj hy).symm
      exact Prod.ext (h1.1.symm.trans h2.1) (Prod.mk.inj (Prod.mk.inj h12).2).2
    · simp only [List.mem_filterMap] at h1 h2
      obtain ⟨a₂, -, ha'⟩ := h1; obtain ⟨b₂, -, hb'⟩ := h2
      split_ifs at ha'
      split_ifs at hb'
      have ha1 := Option.some.inj ha'; have hb1 := Option.some.inj hb'
      exact Prod.ext ((Prod.mk.inj ha1).1.trans (Prod.mk.inj hb1).1.symm) ((Prod.mk.inj (Prod.mk.inj ha1).2).1.trans (Prod.mk.inj (Prod.mk.inj hb1).2).1.symm)
  have hP_mem : ∀ w p, cand.wrToPerm w ∈ GalLab f ℓ → p ∈ P_glob → (w.right p.1, p.2.1.trans (w.left (w.right p.1)).toEmbedding, p.2.2.trans (w.left (w.right p.1)).toEmbedding) ∈ P_glob := fun w ⟨c, ω₁, ω₂⟩ hw hp => by
    simp only [P_glob, f1PairEnum, List.mem_flatMap, List.mem_filterMap] at hp ⊢
    obtain ⟨cp₁, hcp1, cp₂, hcp2, heq⟩ := hp; split_ifs at heq with hif
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hif
    obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj heq
    refine ⟨_, hO_w w hw _ hcp1, _, hO_w w hw _ hcp2, ?_⟩
    have hcond : ((w.right cp₁.1 == w.right cp₂.1) && decide (cp₁.2.trans (w.left (w.right cp₁.1)).toEmbedding ≠ cp₂.2.trans (w.left (w.right cp₂.1)).toEmbedding)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨congrArg w.right hif.1, fun h => hif.2 (DFunLike.ext cp₁.2 cp₂.2 fun j => (w.left (w.right cp₁.1)).injective ?_)⟩
      have hj := congrFun (congrArg DFunLike.coe h) j; dsimp at hj; rw [hif.1] at hj ⊢; exact hj
    rw [ite_eq_left hcond]; simp [hif.1]
  exact ⟨hP_nd, hP_mem, fun lam => f1_wr_equivar_stable hle P_glob hP_nd (fun w p => (w.right p.1, p.2.1.trans (w.left (w.right p.1)).toEmbedding, p.2.2.trans (w.left (w.right p.1)).toEmbedding)) (fun _ _ => Prod.ext rfl (Prod.ext (by ext; rfl) (by ext; rfl))) (fun _ _ _ _ _ _ => Prod.ext rfl (Prod.ext (by ext; simp [Wr.mul_left_apply]) (by ext; simp [Wr.mul_left_apply]))) (fun w hw p hp => hP_mem w p hw hp) (fun idx => f1PairSLP cand c₀ lam (P_glob.get idx)) (fun w hw i => by simp [f1_slpVal_relabel_pairSLP, List.getElem_idxOf])⟩

theorem f1_trip_wr_stable {f : ℤ[X]} {ℓ : Labelling f} {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    (O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))) (hO_nd : O_glob.Nodup) (blk : List (Fin cand.l × (Fin 3 ↪ Fin cand.m) × (Fin 3 ↪ Fin cand.m)))
    {d : ℕ} (parts_at : Fin cand.l → List (List (Fin 3 ↪ Fin cand.m))) (hp_def : parts_at = f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk))) (hd_eq : ∀ c, (parts_at c).length = d) (hsys : ∀ c, IsTupleBlockSystem (f1SliceFilter O_glob c) (parts_at c) (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c))
    (actB : Wr cand.m cand.l → Fin cand.l × Fin d → Fin cand.l × Fin d) (hactB_spec : ∀ w, cand.wrToPerm w ∈ GalLab f ℓ → ∀ cj, (actB w cj).1 = w.right cj.1 ∧ ∀ ω', ω' ∈ (parts_at (actB w cj).1).get (Fin.cast (hd_eq _).symm (actB w cj).2) ↔ ∃ ω₀ ∈ (parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2), ω' = ω₀.trans (w.left (w.right cj.1)).toEmbedding)
    (hactB_uniq : ∀ w, cand.wrToPerm w ∈ GalLab f ℓ → ∀ c j j', (∀ ω', ω' ∈ (parts_at (w.right c)).get (Fin.cast (hd_eq _).symm j') ↔ ∃ ω₀ ∈ (parts_at c).get (Fin.cast (hd_eq c).symm j), ω' = ω₀.trans (w.left (w.right c)).toEmbedding) → (actB w (c, j)).2 = j')
    (c₀ : ℤ) (lam₀ : ℕ) (c₁ : ℕ) (lam : ℕ) :
    let T_all := (List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂)
    let actT := fun (w : Wr cand.m cand.l) (q : Fin cand.l × Fin cand.m × Fin d × Fin d) => (w.right q.1, w.left (w.right q.1) q.2.1, (actB w (q.1, q.2.2.1)).2, (actB w (q.1, q.2.2.2)).2)
    T_all.Nodup ∧ ∃ act : Perm (Fin f.natDegree) → Fin T_all.length → Fin T_all.length, (∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j => slpVal ℓ ((f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq (T_all.get j)).relabel π)) = Finset.univ.val.map fun j => slpVal ℓ (f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq (T_all.get j))) ∧ Core.Equivariant ℓ act (fun j => (f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq (T_all.get j)).toMvPolynomial) ∧ (∀ i j : Fin T_all.length, (∃ π ∈ GalLab f ℓ, act π i = j) ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ actT w (T_all.get i) = T_all.get j) := by
  intro T_all actT
  have hT_nd : T_all.Nodup := List.nodup_flatMap.2 ⟨fun _ _ => List.nodup_flatMap.2 ⟨fun _ _ => List.nodup_flatMap.2 ⟨fun _ _ => (List.nodup_finRange d).map (fun _ _ h => by cases h; rfl), (List.nodup_finRange d).imp fun {a b} hne x h1 h2 => hne <| by simp only [List.mem_map, List.mem_finRange, true_and] at h1 h2; obtain ⟨_, rfl⟩ := h1; obtain ⟨_, h⟩ := h2; cases h; rfl⟩, (List.nodup_finRange cand.m).imp fun {a b} hne x h1 h2 => hne <| by simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h1 h2; obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2; cases h; rfl⟩, (List.nodup_finRange cand.l).imp fun {a b} hne x h1 h2 => hne <| by simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h1 h2; obtain ⟨_, _, _, rfl⟩ := h1; obtain ⟨_, _, _, h⟩ := h2; cases h; rfl⟩
  have hnd_get : ∀ c j, ((parts_at c).get (Fin.cast (hd_eq c).symm j)).Nodup := fun c j => by
    have hm : (parts_at c).get (Fin.cast (hd_eq c).symm j) ∈ f1PartsAt O_glob (graphComponents (f1GraphOfPairOrb cand O_glob blk)) c := by rw [← hp_def]; exact List.get_mem _ _
    obtain ⟨C, hC, hCeq⟩ := List.mem_filterMap.1 hm
    cases hhd : C.head? with
    | none => simp [hhd] at hCeq
    | some u₀ =>
      simp only [hhd] at hCeq; split_ifs at hCeq with hi; rw [← Option.some.inj hCeq]
      have hcs : ∀ u ∈ C, (O_glob.get u).1 = c := fun u hu => by
        have hC_eq := (List.head?_eq_some_iff.1 hhd).choose_spec
        have hu0C : u₀ ∈ C := hC_eq.symm ▸ List.mem_cons_self
        have hwalk : ∀ {v w : Fin O_glob.length}, (f1GraphOfPairOrb cand O_glob blk).toGraph.Walk v w →
            (O_glob.get v).1 = c → (O_glob.get w).1 = c := by
          intro v w wk
          induction wk with
          | nil => exact id
          | cons hadj wk ih =>
            intro hv
            simp only [f1GraphOfPairOrb, GraphData.toGraph, decide_eq_true_eq] at hadj
            rcases hadj.2 with ⟨h12, _⟩ | ⟨h12, _⟩
            · exact ih (h12.symm.trans hv)
            · exact ih (h12.trans hv)
        obtain ⟨wk⟩ := (graphComponents_same_iff (f1GraphOfPairOrb cand O_glob blk) u₀ u).1 ⟨C, hC, hu0C, hu⟩
        exact hwalk wk (beq_iff_eq.1 hi)
      exact (graphComponents_nodup (f1GraphOfPairOrb cand O_glob blk) C hC).map_on fun u hu v hv he => hO_nd.get_inj_iff.1 (Prod.ext ((hcs u hu).trans (hcs v hv).symm) he)
  have hwr_mul : ∀ w₁ w₂ : Wr cand.m cand.l, cand.wrToPerm w₁ ∈ GalLab f ℓ → cand.wrToPerm w₂ ∈ GalLab f ℓ → cand.wrToPerm (w₁ * w₂) ∈ GalLab f ℓ := fun w₁ w₂ h₁ h₂ => by rw [map_mul]; exact (GalLab f ℓ).mul_mem h₁ h₂
  refine ⟨hT_nd, f1_wr_equivar_stable hle T_all hT_nd actT (fun ⟨c, x, j₁, j₂⟩ _ => Prod.ext rfl (Prod.ext rfl (Prod.ext (hactB_uniq 1 (by rw [map_one]; exact (GalLab f ℓ).one_mem) c j₁ j₁ (by
                      intro ω'
                      constructor
                      · intro h; exact ⟨_, h, rfl⟩
                      · rintro ⟨ω₀, hω₀, rfl⟩; exact hω₀)) (hactB_uniq 1 (by rw [map_one]; exact (GalLab f ℓ).one_mem) c j₂ j₂ (by
                      intro ω'
                      constructor
                      · intro h; exact ⟨_, h, rfl⟩
                      · rintro ⟨ω₀, hω₀, rfl⟩; exact hω₀))))) (fun w₁ w₂ hw₁ hw₂ ⟨c, x, j₁, j₂⟩ _ => by dsimp only [actT]; exact Prod.ext rfl (Prod.ext (by simp [Wr.mul_left_apply, Wr.mul_right', Perm.mul_apply]) (Prod.ext (hactB_uniq (w₁ * w₂) (hwr_mul w₁ w₂ hw₁ hw₂) c j₁ ((actB w₁ (w₂.right c, (actB w₂ (c, j₁)).2)).2) fun ω' => by
    show ω' ∈ (parts_at ((w₁ * w₂).right c)).get (Fin.cast (hd_eq ((w₁ * w₂).right c)).symm ((actB w₁ (w₂.right c, (actB w₂ (c, j₁)).2)).2)) ↔ ∃ ω₀ ∈ (parts_at c).get (Fin.cast (hd_eq c).symm j₁), ω' = ω₀.trans (((w₁ * w₂).left ((w₁ * w₂).right c)).toEmbedding)
    have hpre : parts_at ((w₁ * w₂).right c) = parts_at (actB w₁ (w₂.right c, (actB w₂ (c, j₁)).2)).1 := by
      rw [Wr.mul_right', Perm.mul_apply, ← (hactB_spec w₁ hw₁ (w₂.right c, (actB w₂ (c, j₁)).2)).1]
    have hget1 : (parts_at ((w₁ * w₂).right c)).get (Fin.cast (hd_eq ((w₁ * w₂).right c)).symm ((actB w₁ (w₂.right c, (actB w₂ (c, j₁)).2)).2)) =
        (parts_at (actB w₁ (w₂.right c, (actB w₂ (c, j₁)).2)).1).get (Fin.cast (hd_eq (actB w₁ (w₂.right c, (actB w₂ (c, j₁)).2)).1).symm ((actB w₁ (w₂.right c, (actB w₂ (c, j₁)).2)).2)) := by
      rw [List.get_of_eq hpre]
      congr 1
    have hpre2 : parts_at (w₂.right c, (actB w₂ (c, j₁)).2).1 = parts_at (actB w₂ (c, j₁)).1 := by
      rw [← (hactB_spec w₂ hw₂ (c, j₁)).1]
    have hget2 : (parts_at (w₂.right c, (actB w₂ (c, j₁)).2).1).get (Fin.cast (hd_eq (w₂.right c, (actB w₂ (c, j₁)).2).1).symm ((actB w₂ (c, j₁)).2)) =
        (parts_at (actB w₂ (c, j₁)).1).get (Fin.cast (hd_eq (actB w₂ (c, j₁)).1).symm ((actB w₂ (c, j₁)).2)) := by
      rw [List.get_of_eq hpre2]
      congr 1
    rw [hget1, (hactB_spec w₁ hw₁ (w₂.right c, (actB w₂ (c, j₁)).2)).2, hget2]
    constructor
    · rintro ⟨ω₁, hω₁, hω⟩
      rw [(hactB_spec w₂ hw₂ (c, j₁)).2] at hω₁
      obtain ⟨ω₀, hω₀, rfl⟩ := hω₁
      exact ⟨ω₀, hω₀, by rw [hω]; ext i; simp [Wr.mul_left_apply, Wr.mul_right', Perm.mul_apply]⟩
    · rintro ⟨ω₀, hω₀, hω⟩
      refine ⟨ω₀.trans (w₂.left (w₂.right c)).toEmbedding, ((hactB_spec w₂ hw₂ (c, j₁)).2 _).2 ⟨ω₀, hω₀, rfl⟩, ?_⟩
      rw [hω]; ext i; simp [Wr.mul_left_apply, Wr.mul_right', Perm.mul_apply]) (hactB_uniq (w₁ * w₂) (hwr_mul w₁ w₂ hw₁ hw₂) c j₂ ((actB w₁ (w₂.right c, (actB w₂ (c, j₂)).2)).2) fun ω' => by
    show ω' ∈ (parts_at ((w₁ * w₂).right c)).get (Fin.cast (hd_eq ((w₁ * w₂).right c)).symm ((actB w₁ (w₂.right c, (actB w₂ (c, j₂)).2)).2)) ↔ ∃ ω₀ ∈ (parts_at c).get (Fin.cast (hd_eq c).symm j₂), ω' = ω₀.trans (((w₁ * w₂).left ((w₁ * w₂).right c)).toEmbedding)
    have hpre : parts_at ((w₁ * w₂).right c) = parts_at (actB w₁ (w₂.right c, (actB w₂ (c, j₂)).2)).1 := by
      rw [Wr.mul_right', Perm.mul_apply, ← (hactB_spec w₁ hw₁ (w₂.right c, (actB w₂ (c, j₂)).2)).1]
    have hget1 : (parts_at ((w₁ * w₂).right c)).get (Fin.cast (hd_eq ((w₁ * w₂).right c)).symm ((actB w₁ (w₂.right c, (actB w₂ (c, j₂)).2)).2)) =
        (parts_at (actB w₁ (w₂.right c, (actB w₂ (c, j₂)).2)).1).get (Fin.cast (hd_eq (actB w₁ (w₂.right c, (actB w₂ (c, j₂)).2)).1).symm ((actB w₁ (w₂.right c, (actB w₂ (c, j₂)).2)).2)) := by
      rw [List.get_of_eq hpre]
      congr 1
    have hpre2' : parts_at (w₂.right c, (actB w₂ (c, j₂)).2).1 = parts_at (actB w₂ (c, j₂)).1 := by
      rw [← (hactB_spec w₂ hw₂ (c, j₂)).1]
    have hget2' : (parts_at (w₂.right c, (actB w₂ (c, j₂)).2).1).get (Fin.cast (hd_eq (w₂.right c, (actB w₂ (c, j₂)).2).1).symm ((actB w₂ (c, j₂)).2)) =
        (parts_at (actB w₂ (c, j₂)).1).get (Fin.cast (hd_eq (actB w₂ (c, j₂)).1).symm ((actB w₂ (c, j₂)).2)) := by
      rw [List.get_of_eq hpre2']
      congr 1
    rw [hget1, (hactB_spec w₁ hw₁ (w₂.right c, (actB w₂ (c, j₂)).2)).2, hget2']
    constructor
    · rintro ⟨ω₁, hω₁, hω⟩
      rw [(hactB_spec w₂ hw₂ (c, j₂)).2] at hω₁
      obtain ⟨ω₀, hω₀, rfl⟩ := hω₁
      exact ⟨ω₀, hω₀, by rw [hω]; ext i; simp [Wr.mul_left_apply, Wr.mul_right', Perm.mul_apply]⟩
    · rintro ⟨ω₀, hω₀, hω⟩
      refine ⟨ω₀.trans (w₂.left (w₂.right c)).toEmbedding, ((hactB_spec w₂ hw₂ (c, j₂)).2 _).2 ⟨ω₀, hω₀, rfl⟩, ?_⟩
      rw [hω]; ext i; simp [Wr.mul_left_apply, Wr.mul_right', Perm.mul_apply])))) (fun _ _ _ _ => List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩⟩⟩) (fun idx => f1TripSLP cand c₀ lam₀ c₁ parts_at d lam hd_eq (T_all.get idx)) (fun w hw i => by
      have hidx : T_all.get ⟨T_all.idxOf (actT w (T_all.get i)), List.idxOf_lt_length_of_mem (List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩⟩⟩)⟩ = actT w (T_all.get i) := by
        rw [List.get_eq_getElem]
        exact List.getElem_idxOf _
      rw [hidx]
      have hbij₁ : ∀ ω', ω' ∈ (parts_at (w.right (T_all.get i).1)).get (Fin.cast (hd_eq (w.right (T_all.get i).1)).symm (actB w ((T_all.get i).1, (T_all.get i).2.2.1)).2) ↔ ∃ ω ∈ (parts_at (T_all.get i).1).get (Fin.cast (hd_eq (T_all.get i).1).symm (T_all.get i).2.2.1), ω' = ω.trans (w.left (w.right (T_all.get i).1)).toEmbedding := by
        intro ω'
        have hpre : parts_at (w.right (T_all.get i).1) = parts_at (actB w ((T_all.get i).1, (T_all.get i).2.2.1)).1 := by
          rw [← (hactB_spec w hw ((T_all.get i).1, (T_all.get i).2.2.1)).1]
        have hget : (parts_at (w.right (T_all.get i).1)).get (Fin.cast (hd_eq (w.right (T_all.get i).1)).symm (actB w ((T_all.get i).1, (T_all.get i).2.2.1)).2) =
            (parts_at (actB w ((T_all.get i).1, (T_all.get i).2.2.1)).1).get (Fin.cast (hd_eq (actB w ((T_all.get i).1, (T_all.get i).2.2.1)).1).symm (actB w ((T_all.get i).1, (T_all.get i).2.2.1)).2) := by
          rw [List.get_of_eq hpre]
          congr 1
        rw [hget]
        exact (hactB_spec w hw ((T_all.get i).1, (T_all.get i).2.2.1)).2 ω'
      have hbij₂ : ∀ ω', ω' ∈ (parts_at (w.right (T_all.get i).1)).get (Fin.cast (hd_eq (w.right (T_all.get i).1)).symm (actB w ((T_all.get i).1, (T_all.get i).2.2.2)).2) ↔ ∃ ω ∈ (parts_at (T_all.get i).1).get (Fin.cast (hd_eq (T_all.get i).1).symm (T_all.get i).2.2.2), ω' = ω.trans (w.left (w.right (T_all.get i).1)).toEmbedding := by
        intro ω'
        have hpre : parts_at (w.right (T_all.get i).1) = parts_at (actB w ((T_all.get i).1, (T_all.get i).2.2.2)).1 := by
          rw [← (hactB_spec w hw ((T_all.get i).1, (T_all.get i).2.2.2)).1]
        have hget : (parts_at (w.right (T_all.get i).1)).get (Fin.cast (hd_eq (w.right (T_all.get i).1)).symm (actB w ((T_all.get i).1, (T_all.get i).2.2.2)).2) =
            (parts_at (actB w ((T_all.get i).1, (T_all.get i).2.2.2)).1).get (Fin.cast (hd_eq (actB w ((T_all.get i).1, (T_all.get i).2.2.2)).1).symm (actB w ((T_all.get i).1, (T_all.get i).2.2.2)).2) := by
          rw [List.get_of_eq hpre]
          congr 1
        rw [hget]
        exact (hactB_spec w hw ((T_all.get i).1, (T_all.get i).2.2.2)).2 ω'
      exact f1_slpVal_relabel_tripSLP ℓ cand c₀ lam₀ c₁ parts_at d lam hd_eq w (T_all.get i) (actB w ((T_all.get i).1, (T_all.get i).2.2.1)).2 (actB w ((T_all.get i).1, (T_all.get i).2.2.2)).2 (hnd_get _ _) (hnd_get _ _) (hnd_get _ _) (hnd_get _ _) hbij₁ hbij₂)⟩

end OrbitAndEquivHelpers
section MainTheorems

set_option maxHeartbeats 1000000 in
/-- **Soundness of `paF1CompRecogP`**. -/
theorem paF1CompRecogP_sound {O : GOracle} (hO : Level0Spec O) (hAut : AutAlternating) (hPrimLit : PrimitiveLiterature) {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f) {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range) {fc : F1CompData f.natDegree cand} (hrun : (paF1CompRecogP f a cand).run O = some fc) :
    SliceTowerSpec ℓ fc.st ∧ (let d := fc.a_p * fc.b_p; 8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧ 4 ^ d < cand.m ^ 4) ∧ cand.m ^ 8 < Nat.card (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩) ∧ IsPAF1Comp f ℓ := by
  classical
  have hdeg : 0 < f.natDegree := (by have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos; rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this)
  unfold paF1CompRecogP at hrun; rw [ite_eq_right (by simp [hdeg]), Prog.run_bind] at hrun; cases hst_r : (buildSliceTowerP f a cand).run O with | none => rw [hst_r] at hrun; cases hrun | some st =>
    rw [hst_r] at hrun; simp only [Prog.run_bind] at hrun; set c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
    cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ 8)).run O with | some _ => rw [hcut] at hrun; cases hrun | none =>
      rw [hcut] at hrun; simp only [Prog.run_bind] at hrun; set Ω₃ := coordTupleEnum cand.l cand.m 3; set N₃ := Ω₃.length
      cases hres3 : (firstSomeLabResP f a N₃ (N₃ * 4 * (f.natDegree + 1) + 1) ((List.range (N₃ ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx))).run O with | none => rw [hres3] at hrun; cases hrun | some triple3 =>
        rcases triple3 with ⟨lam₀, R₃, b₃⟩; rw [hres3] at hrun; simp only [Prog.run_bind] at hrun; obtain ⟨O_glob, hO_cand, hO_run⟩ := firstSomeM_eq_some hrun
        set O_at := f1SliceFilter (cand := cand) O_glob; set P_glob := f1PairEnum cand O_glob; set N₂ := P_glob.length; by_cases hN2 : (N₂ == 0) = true; · rw [ite_eq_left hN2] at hO_run; cases hO_run
        rw [ite_eq_right hN2, Prog.run_bind] at hO_run
        cases hpair : (firstSomeOrbitsFilterP f a N₂ (N₂ * 7 * (f.natDegree + 1) + 1) ((List.range (N₂ ^ 2 * 6 + 1)).map (· + 1)) (fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) P_glob.get (fun _ => true) id).run O with | none => rw [hpair] at hO_run; cases hO_run | some pairOrbs =>
          rw [hpair] at hO_run; dsimp only at hO_run; obtain ⟨blk, hblk_mem, hblk_run⟩ := firstSomeM_eq_some hO_run; erw [Prog.run_bind, run_graphComponentsP] at hblk_run
          set comps : List (List (Fin O_glob.length)) := graphComponents (f1GraphOfPairOrb cand O_glob blk); set parts_at := f1PartsAt O_glob comps; set d := (parts_at c₀).length; split_ifs at hblk_run with hd; · cases hblk_run
          have hd' : 8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧ (List.finRange cand.l).all (fun c => decide ((parts_at c).length = d) && validBlockPartsB (O_at c) (parts_at c)) = true := (by simpa using hd)
          have hd_eq : ∀ c, (parts_at c).length = d := fun c => by have h := List.all_eq_true.1 hd'.2.2 c (List.mem_finRange c); simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1
          set P_all := (List.finRange cand.l).flatMap fun c => (List.finRange d).map fun j => (c, j); set Np := P_all.length
          rw [Prog.run_bind] at hblk_run
          cases hblkRes : (firstSomeLabResP f a Np (Np * (O_glob.length * 4 + 1) * (f.natDegree + 1) + 1) ((List.range (Np ^ 2 * (cand.m ^ 3 + 1) + 1)).map (· + 1)) (fun c₁ idx => let cj := P_all.get idx; (f1BlockSymFiberE cand st.tower.c₀ lam₀ c₁ cj.1 ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2))).toSLP)).run O with | none => erw [hblkRes] at hblk_run; cases hblk_run | some tripleB =>
            rcases tripleB with ⟨c₁, R_b, b_b⟩; erw [hblkRes] at hblk_run; simp only [Prog.run_bind] at hblk_run
            set T_all := (List.finRange cand.l).flatMap fun c => (List.finRange cand.m).flatMap fun x => (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂); set Nt := T_all.length
            cases htrip : (firstSomeOrbitsFilterP f a Nt (Nt * (O_glob.length * 4 + 2) * (f.natDegree + 1) + 1) ((List.range (Nt ^ 2 * 3 + 1)).map (· + 1)) (fun lam idx => f1TripSLP cand st.tower.c₀ lam₀ c₁ parts_at d lam hd_eq (T_all.get idx)) T_all.get (fun _ => true) id).run O with | none => erw [htrip] at hblk_run; cases hblk_run | some tripOrbs =>
              erw [htrip] at hblk_run; simp only [Prog.run_bind, Prog.run_pure'] at hblk_run
              obtain ⟨l₁, O₁, l₂, hO1_list, hO1_chk, -⟩ := List.findSome?_eq_some_iff.1 hblk_run
              have hO1_mem : O₁ ∈ tripOrbs := by rw [hO1_list]; simp
              unfold f1CheckParams at hO1_chk
              obtain ⟨m₁, p, m₂, hp_list, hp_eq, hp_none⟩ := List.findSome?_eq_some_iff.1 hO1_chk
              rcases p with ⟨a_p, b_p⟩
              split_ifs at hp_eq with hpar
              dsimp only at hp_eq
              split_ifs at hp_eq with hchk
              cases Option.some.inj hp_eq
              have hst_sp := buildSliceTowerP_sound hO hg hle hst_r; have hord : cand.m ^ 8 < Nat.card (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀) := (sliceLandauCompP_sound hO hst_sp c₀ (Nat.one_le_pow 8 _ (by have := cand.hm; omega))).2 hcut
              have hwr3 := fun lam => f1_wr_equivar_stable hle Ω₃ (nodup_coordTupleEnum cand.l cand.m 3) (fun w cp => (w.right cp.1, cp.2.trans (w.left (w.right cp.1)).toEmbedding)) (fun _ _ => Prod.ext rfl (by ext; rfl)) (fun _ _ _ _ _ _ => Prod.ext rfl (by ext; simp [Wr.mul_left_apply])) (fun _ _ _ _ => mem_coordTupleEnum _) (fun idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx)) (fun w _ i => by simp [slpVal_relabel_coordTupleSLP, List.getElem_idxOf])
              have hglob3 := firstSomeLabResP_sound hO hg (fun lam _ => (hwr3 lam).choose_spec.1) hres3; obtain ⟨act3, -, heq3, hact3_iff⟩ := hwr3 lam₀; have hspec3 := resFactorOrbitsP_spec hO (fun idx => coordTupleSLP cand st.tower.c₀ 3 lam₀ (Ω₃.get idx)) act3 heq3 hglob3.2.1 hglob3.2.2.1 hglob3.2.2.2; obtain ⟨B₃, hB3, hO_map⟩ := mem_filterFinOrbs_all (List.mem_filter.1 hO_cand).1; have hO_nd : O_glob.Nodup := hO_map ▸ (hspec3.1 B₃ hB3).map (List.nodup_iff_injective_get.mp (nodup_coordTupleEnum cand.l cand.m 3))
              have hO_iff : ∀ p ∈ O_glob, ∀ q, q ∈ O_glob ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ (w.right p.1, p.2.trans (w.left (w.right p.1)).toEmbedding) = q := fun p hp q => by rw [hO_map, List.mem_map] at hp ⊢; obtain ⟨i, hi, rfl⟩ := hp; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum q); exact ⟨fun ⟨j', hj', he⟩ => (hact3_iff i ⟨j, hj⟩).1 ((hspec3.2.2 B₃ hB3 i hi ⟨j, hj⟩).1 (((List.nodup_iff_injective_get.mp (nodup_coordTupleEnum _ _ _)).eq_iff.1 he) ▸ hj')), fun hw => ⟨⟨j, hj⟩, (hspec3.2.2 B₃ hB3 i hi ⟨j, hj⟩).2 ((hact3_iff i ⟨j, hj⟩).2 hw), rfl⟩⟩
              have hO_trans : ∀ p ∈ O_at c₀, ∀ q ∈ O_at c₀, ∃ σ ∈ PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀, p.trans σ.toEmbedding = q := fun p hp q hq => by
                have hmemO : ∀ r, r ∈ O_at c₀ → (c₀, r) ∈ O_glob := fun r hr => by
                  obtain ⟨⟨c, r'⟩, hmem, heq⟩ := List.mem_filterMap.1 hr
                  by_cases hc : ((c, r').1 == c₀) = true
                  · rw [ite_eq_left hc] at heq
                    have hc' : c = c₀ := by simpa using eq_of_beq hc
                    have hr' : r' = r := by simpa using Option.some.inj heq
                    rw [hc', hr'] at hmem
                    exact hmem
                  · rw [ite_eq_right hc] at heq
                    cases heq
                obtain ⟨w, hw, hweq⟩ := (hO_iff (c₀, p) (hmemO p hp) (c₀, q)).1 (hmemO q hq); exact ⟨w.left c₀, (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ _).2 ⟨w, hw, (Prod.ext_iff.1 hweq).1, rfl⟩, by
                  have h1 : w.right c₀ = c₀ := by simpa using (Prod.ext_iff.1 hweq).1
                  have h2 := (Prod.ext_iff.1 hweq).2
                  rw [h1] at h2
                  simpa using h2⟩
              obtain ⟨hP_nd, hP_mem, hwr2⟩ := f1_pair_setup hle O_glob hO_nd (fun w hw cp hcp => (hO_iff cp hcp _).2 ⟨w, hw, rfl⟩) st.tower.c₀
              unfold firstSomeOrbitsFilterP at hpair; rw [Prog.run_bind] at hpair; cases hres2 : (firstSomeLabResP f a N₂ _ _ _).run O with | none => rw [hres2] at hpair; cases hpair | some t2 =>
                rcases t2 with ⟨lam2, R2, b2⟩
                rw [hres2] at hpair
                simp only [Prog.run_bind, run_stepsLinP, Prog.run_pure', Option.some.injEq] at hpair
                subst hpair
                have hglob2 := firstSomeLabResP_sound hO hg (fun lam _ => (hwr2 lam).choose_spec.1) hres2; obtain ⟨act2, -, heq2, hact2_iff⟩ := hwr2 lam2; have hspec2 := resFactorOrbitsP_spec hO (fun idx => f1PairSLP cand st.tower.c₀ lam2 (P_glob.get idx)) act2 heq2 hglob2.2.1 hglob2.2.2.1 hglob2.2.2.2; obtain ⟨B₂, hB2, hblk_map⟩ := mem_filterFinOrbs_all hblk_mem
                have hcomp_inv : ∀ (w : Wr cand.m cand.l), cand.wrToPerm w ∈ GalLab f ℓ → ∀ c B, B ∈ parts_at c → ∃ B' ∈ parts_at (w.right c), B'.Nodup ∧ B.Nodup ∧ ∀ ω', ω' ∈ B' ↔ ∃ ω₀ ∈ B, ω' = ω₀.trans (w.left (w.right c)).toEmbedding := fun w hw c B hB => by
                  have hblk_w : ∀ p ∈ f1PairEnum cand O_glob, (p ∈ blk ↔ (w.right p.1, p.2.1.trans (w.left (w.right p.1)).toEmbedding, p.2.2.trans (w.left (w.right p.1)).toEmbedding) ∈ blk) := by
                    intro p hp
                    rw [hblk_map, List.mem_map, List.mem_map]
                    constructor
                    · rintro ⟨i0, hi0, he0⟩
                      have hp' : P_glob.get i0 ∈ f1PairEnum cand O_glob := he0.symm ▸ hp
                      obtain ⟨j0, hj0, heq0⟩ := List.mem_iff_getElem.1 (hP_mem w (P_glob.get i0) hw hp')
                      refine ⟨⟨j0, hj0⟩, ?_, ?_⟩
                      · refine (hspec2.2.2 B₂ hB2 i0 hi0 ⟨j0, hj0⟩).2 ?_
                        refine (hact2_iff i0 ⟨j0, hj0⟩).2 ⟨w, hw, ?_⟩
                        simpa only [List.get_eq_getElem] using heq0.symm
                      · rw [← he0]
                        simpa only [P_glob, List.get_eq_getElem] using heq0
                    · rintro ⟨i0, hi0, he0⟩
                      obtain ⟨j0, hj0, heq0⟩ := List.mem_iff_getElem.1 hp
                      have hw' : cand.wrToPerm w⁻¹ ∈ GalLab f ℓ := by rw [map_inv]; exact (GalLab f ℓ).inv_mem hw
                      refine ⟨⟨j0, hj0⟩, ?_, ?_⟩
                      · refine (hspec2.2.2 B₂ hB2 i0 hi0 ⟨j0, hj0⟩).2 ?_
                        have hact : (w⁻¹.right (P_glob.get i0).1, (P_glob.get i0).2.1.trans (w⁻¹.left (w⁻¹.right (P_glob.get i0).1)).toEmbedding, (P_glob.get i0).2.2.trans (w⁻¹.left (w⁻¹.right (P_glob.get i0).1)).toEmbedding) = P_glob.get ⟨j0, hj0⟩ := by
                          rw [show P_glob.get ⟨j0, hj0⟩ = p from by simpa only [P_glob, List.get_eq_getElem] using heq0, he0]
                          exact Prod.ext (by simp [Wr.inv_right']) (Prod.ext (by ext k; simp [Wr.inv_left_apply, Wr.inv_right']) (by ext k; simp [Wr.inv_left_apply, Wr.inv_right']))
                        exact (hact2_iff i0 ⟨j0, hj0⟩).2 ⟨w⁻¹, hw', hact⟩
                      · simpa only [P_glob, List.get_eq_getElem] using heq0
                  obtain ⟨g_V, hgV_get, hgV_adj⟩ := f1_graph_aut_of_wr cand O_glob hO_nd blk w (fun cp hcp => (hO_iff cp hcp _).2 ⟨w, hw, rfl⟩) hblk_w
                  obtain ⟨C, hC, hC_eq⟩ := List.mem_filterMap.1 hB; cases hhd : C.head? with | none => rw [hhd] at hC_eq; cases hC_eq | some idx =>
                    rw [hhd] at hC_eq; dsimp only at hC_eq; split_ifs at hC_eq with hidx; cases Option.some.inj hC_eq; have hcidx : (O_glob.get idx).1 = c := beq_iff_eq.1 hidx; have hidx_mem : idx ∈ C := List.mem_of_head? hhd; have hCsame : ∀ u ∈ C, (O_glob.get u).1 = c := fun u hu => by
                      have hreach := (graphComponents_same_iff (f1GraphOfPairOrb cand O_glob blk) idx u).1 ⟨C, hC, hidx_mem, hu⟩
                      have hwalk : ∀ {v w : Fin O_glob.length}, (f1GraphOfPairOrb cand O_glob blk).toGraph.Walk v w → (O_glob.get v).1 = c → (O_glob.get w).1 = c := by
                        intro v w wk
                        induction wk with
                        | nil => exact id
                        | cons hadj wk ih =>
                          intro hv
                          simp only [f1GraphOfPairOrb, GraphData.toGraph, decide_eq_true_eq] at hadj
                          rcases hadj.2 with ⟨h12, _⟩ | ⟨h12, _⟩
                          · exact ih (h12.symm.trans hv)
                          · exact ih (h12.trans hv)
                      obtain ⟨wk⟩ := hreach
                      exact hwalk wk hcidx
                    have hgraph_inv : ∀ g ∈ Subgroup.closure ({g_V} : Set (Perm (Fin O_glob.length))), ∀ u v : Fin O_glob.length, (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj (g u) (g v) ↔ (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj u v := by
                      intro g hg
                      induction hg using Subgroup.closure_induction with
                      | mem s hs => rw [Set.mem_singleton_iff] at hs; subst hs; intro u v; exact hgV_adj u v
                      | one => intro u v; simp
                      | mul a b ha hb iha ihb => intro u v; simpa only [Perm.mul_apply] using (iha (b u) (b v)).trans (ihb u v)
                      | inv a ha iha => intro u v; simpa using (iha (a⁻¹ u) (a⁻¹ v)).symm
                    obtain ⟨C', hC', hC'_inv⟩ := graphComponents_invariant (Γ := f1GraphOfPairOrb cand O_glob blk) (G := Subgroup.closure ({g_V} : Set (Perm (Fin O_glob.length)))) hgraph_inv g_V (Subgroup.subset_closure rfl) C hC
                    have hC'same : ∀ v ∈ C', (O_glob.get v).1 = w.right c := fun v hv => by
                      have hv2 : (O_glob.get v).1 = (O_glob.get (g_V (g_V⁻¹ v))).1 := by rw [show g_V (g_V⁻¹ v) = v from (g_V).apply_symm_apply v]
                      rw [hv2, hgV_get]
                      show w.right (O_glob.get (g_V⁻¹ v)).1 = w.right c
                      exact congrArg w.right (hCsame _ ((hC'_inv v).1 hv))
                    have hN : (f1GraphOfPairOrb cand O_glob blk).N = O_glob.length := rfl
                    let C'' : List (Fin O_glob.length) := C'.map (Fin.cast hN)
                    have hmapid : C'.map (Fin.cast hN) = C' := by
                      rw [show (Fin.cast hN : Fin (f1GraphOfPairOrb cand O_glob blk).N → Fin O_glob.length) = id from funext fun x => Fin.ext rfl]
                      exact List.map_id _
                    have hC'' : C'' ∈ comps := by rw [show C'' = C' from hmapid]; exact hC'
                    have hC''_inv : ∀ v : Fin O_glob.length, v ∈ C'' ↔ g_V⁻¹ v ∈ C := by
                      intro v
                      rw [show C'' = C' from hmapid]
                      exact hC'_inv v
                    have hC''_same : ∀ v ∈ C'', (O_glob.get v).1 = w.right c := by
                      intro v hv
                      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
                      exact hC'same u hu
                    obtain ⟨idx', l', hC'cons⟩ := List.ne_nil_iff_exists_cons.1 (graphComponents_nonempty (f1GraphOfPairOrb cand O_glob blk) C' hC')
                    have hidx' : C'.head? = some idx' := List.head?_eq_some_iff.2 ⟨l', hC'cons⟩
                    have hC''cons : C'' = Fin.cast hN idx' :: l'.map (Fin.cast hN) := by
                      rw [show C'' = C'.map (Fin.cast hN) from rfl, hC'cons]
                      rfl
                    have hidx'' : C''.head? = some (Fin.cast hN idx') := List.head?_eq_some_iff.2 ⟨l'.map (Fin.cast hN), hC''cons⟩
                    refine ⟨List.map (fun u => (O_glob.get u).2) C'', List.mem_filterMap.2 ⟨C'', hC'', by
                      rw [hidx'']
                      dsimp only
                      rw [if_pos (beq_iff_eq.2 (hC''_same _ (List.mem_of_head? hidx'')))]⟩, (graphComponents_nodup (f1GraphOfPairOrb cand O_glob blk) C'' hC'').map_on (fun u hu v hv he => hO_nd.get_inj_iff.1 (Prod.ext ((hC''_same u hu).trans (hC''_same v hv).symm) he)), (graphComponents_nodup (f1GraphOfPairOrb cand O_glob blk) C hC).map_on (fun u hu v hv he => hO_nd.get_inj_iff.1 (Prod.ext ((hCsame u hu).trans (hCsame v hv).symm) he)), fun ω' => ⟨fun hω' => ?_, ?_⟩⟩
                    · obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hω'
                      refine ⟨(O_glob.get (g_V⁻¹ v)).2, List.mem_map.2 ⟨_, (hC''_inv v).1 hv, rfl⟩, ?_⟩
                      have hgv := hgV_get (g_V⁻¹ v)
                      rw [show g_V (g_V⁻¹ v) = v from (g_V).apply_symm_apply v] at hgv
                      have hX : (O_glob.get (g_V⁻¹ v)).1 = c := hCsame _ ((hC''_inv v).1 hv)
                      rw [hgv]
                      exact congrArg (fun u => (O_glob.get (g_V⁻¹ v)).2.trans (Equiv.toEmbedding (w.left u))) (congrArg w.right hX)
                    · rintro ⟨ω₀, hω₀, rfl⟩
                      obtain ⟨u, hu, hmap⟩ := List.mem_map.1 hω₀
                      have hgu : g_V⁻¹ (g_V u) = u := Equiv.symm_apply_apply g_V u
                      refine List.mem_map.2 ⟨g_V u, (hC''_inv (g_V u)).2 (hgu.symm ▸ hu), ?_⟩
                      rw [hgV_get, hCsame u hu, hmap]
                have hsys : ∀ c : Fin cand.l, IsTupleBlockSystem (O_at c) (parts_at c) (PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c) := fun c => (validBlockPartsB_spec (by have h := List.all_eq_true.1 hd'.2.2 c (List.mem_finRange c); simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2) fun σ hσ B hB => by obtain ⟨w, hw, hwc, rfl⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c σ).1 hσ; obtain ⟨B', hB', -, -, hbij⟩ := hcomp_inv w hw c B hB; exact ⟨B', hwc ▸ hB', fun ω => by simpa [hwc] using hbij ω⟩).1
                let actB : Wr cand.m cand.l → Fin cand.l × Fin d → Fin cand.l × Fin d := fun w cj => (w.right cj.1, if hw : cand.wrToPerm w ∈ GalLab f ℓ then Fin.cast (hd_eq (w.right cj.1)) (List.get_of_mem (hcomp_inv w hw cj.1 ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2)) (List.get_mem _ _)).choose_spec.1).choose else cj.2)
                have hactB_spec : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) cj, (actB w cj).1 = w.right cj.1 ∧ ∀ ω', ω' ∈ (parts_at (actB w cj).1).get (Fin.cast (hd_eq _).symm (actB w cj).2) ↔ ∃ ω₀ ∈ (parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2), ω' = ω₀.trans (w.left (w.right cj.1)).toEmbedding := fun w hw cj => by
                  dsimp only [actB]
                  refine ⟨rfl, fun ω' => ?_⟩
                  rw [dite_eq_left hw]
                  have hsp := (hcomp_inv w hw cj.1 ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2)) (List.get_mem _ _)).choose_spec
                  have hidx : Fin.cast (hd_eq (w.right cj.1)).symm (Fin.cast (hd_eq (w.right cj.1)) (List.get_of_mem hsp.1).choose) = (List.get_of_mem hsp.1).choose := Fin.ext rfl
                  rw [hidx]
                  rw [show (parts_at (w.right cj.1)).get (List.get_of_mem hsp.1).choose = _ from (List.get_of_mem hsp.1).choose_spec]
                  exact hsp.2.2.2 ω'
                have hactB_uniq : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) c j j', (∀ ω', ω' ∈ (parts_at (w.right c)).get (Fin.cast (hd_eq (w.right c)).symm j') ↔ ∃ ω₀ ∈ (parts_at c).get (Fin.cast (hd_eq c).symm j), ω' = ω₀.trans (w.left (w.right c)).toEmbedding) → (actB w (c, j)).2 = j' := fun w hw c j j' h => by by_contra hne; have hsp := hactB_spec w hw (c, j); obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil _ ((hsys c).1 _ (List.get_mem _ _)); exact (hsys (w.right c)).2.2.2.1 _ _ (Fin.cast_injective _ |>.ne hne) _ (by simpa [hsp.1] using (hsp.2 _).2 ⟨ω₀, hω₀, rfl⟩) ((h _).2 ⟨ω₀, hω₀, rfl⟩)
                have hT_nd : T_all.Nodup := (f1_trip_wr_stable hle O_glob hO_nd blk parts_at rfl hd_eq hsys actB hactB_spec hactB_uniq st.tower.c₀ lam₀ c₁ 0).1
                unfold firstSomeOrbitsFilterP at htrip; rw [Prog.run_bind] at htrip; cases hresT : (firstSomeLabResP f a T_all.length _ _ _).run O with | none => rw [hresT] at htrip; cases htrip | some tT =>
                  rcases tT with ⟨lamT, RT, bT⟩; rw [hresT] at htrip; simp only [Prog.run_bind, Prog.run_pure', Option.some.injEq] at htrip; subst htrip
                  have hglobT := firstSomeLabResP_sound hO hg (fun lam _ => ((f1_trip_wr_stable hle O_glob hO_nd blk parts_at rfl hd_eq hsys actB hactB_spec hactB_uniq st.tower.c₀ lam₀ c₁ lam).2).choose_spec.1) hresT; obtain ⟨actT, -, heqT, hactT_iff⟩ := (f1_trip_wr_stable hle O_glob hO_nd blk parts_at rfl hd_eq hsys actB hactB_spec hactB_uniq st.tower.c₀ lam₀ c₁ lamT).2; have hspecT := resFactorOrbitsP_spec hO (fun idx => f1TripSLP cand st.tower.c₀ lam₀ c₁ parts_at d lamT hd_eq (T_all.get idx)) actT heqT hglobT.2.1 hglobT.2.2.1 hglobT.2.2.2; obtain ⟨BT, hBT, hO1_map⟩ := mem_filterFinOrbs_all hO1_mem
                  have hO1_iff : ∀ q₁ ∈ O₁, ∀ q₂, q₂ ∈ O₁ ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧ (w.right q₁.1, w.left (w.right q₁.1) q₁.2.1, (actB w (q₁.1, q₁.2.2.1)).2, (actB w (q₁.1, q₁.2.2.2)).2) = q₂ := fun q₁ hq1 q₂ => by rw [hO1_map, List.mem_map] at hq1 ⊢; obtain ⟨i, hi, rfl⟩ := hq1; obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (show q₂ ∈ T_all from List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩⟩⟩); exact ⟨fun ⟨j', hj', he⟩ => (hactT_iff i ⟨j, hj⟩).1 ((hspecT.2.2 BT hBT i hi ⟨j, hj⟩).1 ((hT_nd.get_inj_iff.1 he) ▸ hj')), fun hw => ⟨⟨j, hj⟩, (hspecT.2.2 BT hBT i hi ⟨j, hj⟩).2 ((hactT_iff i ⟨j, hj⟩).2 hw), rfl⟩⟩
                  let H₀ := PhaseA_TW_HC_CD.coordCompGroup cand (GalLab f ℓ) c₀
                  let hne₀ : ∀ B ∈ parts_at c₀, B ≠ [] := (hsys c₀).1
                  let hdisj₀ : ∀ i j : Fin (parts_at c₀).length, i ≠ j → ∀ ω, ω ∈ (parts_at c₀).get i → ω ∈ (parts_at c₀).get j → False := (hsys c₀).2.2.2.1
                  let φd : H₀ →* Perm (Fin d) :=
                    { toFun := fun σ => permOnTupleBlocks (parts := parts_at c₀) hne₀ hdisj₀ σ.1 (fun i => (hsys c₀).2.2.2.2 σ.1 σ.2 i) (fun j => (hsys c₀).2.2.2.2 σ.1⁻¹ (H₀.inv_mem σ.2) j)
                      map_one' := by
                        ext i
                        exact congrArg Fin.val (by
                          by_contra hne
                          obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hne₀ _ (List.get_mem _ _))
                          exact hdisj₀ _ _ hne _ ((permOnTupleBlocks_spec (parts := parts_at c₀) hne₀ hdisj₀ 1 (fun i => (hsys c₀).2.2.2.2 1 (H₀.one_mem) i) (fun j => (hsys c₀).2.2.2.2 1⁻¹ (H₀.one_mem) j) i ω).2 ⟨ω, hω, rfl⟩) (by simpa using hω))
                      map_mul' := by
                        intro σ₁ σ₂
                        ext i
                        exact congrArg Fin.val (by
                          by_contra hne
                          obtain ⟨ω, hω⟩ := List.exists_mem_of_ne_nil _ (hne₀ _ (List.get_mem _ _))
                          have h₁ : ω.trans (σ₂.1).toEmbedding ∈ (parts_at c₀).get (permOnTupleBlocks (parts := parts_at c₀) hne₀ hdisj₀ σ₂.1 (fun i => (hsys c₀).2.2.2.2 σ₂.1 σ₂.2 i) (fun j => (hsys c₀).2.2.2.2 σ₂.1⁻¹ (H₀.inv_mem σ₂.2) j) i) :=
                            (permOnTupleBlocks_spec (parts := parts_at c₀) hne₀ hdisj₀ σ₂.1 (fun i => (hsys c₀).2.2.2.2 σ₂.1 σ₂.2 i) (fun j => (hsys c₀).2.2.2.2 σ₂.1⁻¹ (H₀.inv_mem σ₂.2) j) i (ω.trans (σ₂.1).toEmbedding)).2 ⟨ω, hω, rfl⟩
                          have h₂ : (ω.trans (σ₂.1).toEmbedding).trans (σ₁.1).toEmbedding ∈ (parts_at c₀).get (permOnTupleBlocks (parts := parts_at c₀) hne₀ hdisj₀ σ₁.1 (fun i => (hsys c₀).2.2.2.2 σ₁.1 σ₁.2 i) (fun j => (hsys c₀).2.2.2.2 σ₁.1⁻¹ (H₀.inv_mem σ₁.2) j) (permOnTupleBlocks (parts := parts_at c₀) hne₀ hdisj₀ σ₂.1 (fun i => (hsys c₀).2.2.2.2 σ₂.1 σ₂.2 i) (fun j => (hsys c₀).2.2.2.2 σ₂.1⁻¹ (H₀.inv_mem σ₂.2) j) i)) :=
                            (permOnTupleBlocks_spec (parts := parts_at c₀) hne₀ hdisj₀ σ₁.1 (fun i => (hsys c₀).2.2.2.2 σ₁.1 σ₁.2 i) (fun j => (hsys c₀).2.2.2.2 σ₁.1⁻¹ (H₀.inv_mem σ₁.2) j) (permOnTupleBlocks (parts := parts_at c₀) hne₀ hdisj₀ σ₂.1 (fun i => (hsys c₀).2.2.2.2 σ₂.1 σ₂.2 i) (fun j => (hsys c₀).2.2.2.2 σ₂.1⁻¹ (H₀.inv_mem σ₂.2) j) i) ((ω.trans (σ₂.1).toEmbedding).trans (σ₁.1).toEmbedding)).2 ⟨_, h₁, rfl⟩
                          exact hdisj₀ _ _ hne _ ((permOnTupleBlocks_spec (parts := parts_at c₀) hne₀ hdisj₀ (σ₁.1 * σ₂.1) (fun i => (hsys c₀).2.2.2.2 (σ₁.1 * σ₂.1) (H₀.mul_mem σ₁.2 σ₂.2) i) (fun j => (hsys c₀).2.2.2.2 (σ₁.1 * σ₂.1)⁻¹ (H₀.inv_mem (H₀.mul_mem σ₁.2 σ₂.2)) j) i ((ω.trans (σ₂.1).toEmbedding).trans (σ₁.1).toEmbedding)).2 ⟨ω, hω, by ext k; simp [Perm.mul_apply]⟩) (by simpa [Perm.mul_apply] using h₂)) }
                  let e : Fin d ≃ Fin (a_p * b_p) := ⟨Fin.cast hpar.2.2.1.symm, Fin.cast hpar.2.2.1, fun x => Fin.ext rfl, fun x => Fin.ext rfl⟩
                  let φ : H₀ →* Perm (Fin (a_p * b_p)) :=
                    { toFun := fun σ => Equiv.permCongr e (φd σ)
                      map_one' := by rw [φd.map_one, Perm.one_def, Equiv.permCongr_refl, Perm.one_def]
                      map_mul' := by intro σ₁ σ₂; rw [φd.map_mul, Perm.mul_def, Perm.mul_def]; exact (Equiv.permCongr_trans (e := e) (φd σ₂) (φd σ₁)).symm }
                  have hφ_cast : ∀ (σ : H₀) (j : Fin (a_p * b_p)), Fin.cast hpar.2.2.1 (φ σ j) = φd σ (Fin.cast hpar.2.2.1 j) := fun σ j => by
                    change Fin.cast hpar.2.2.1 (Fin.cast hpar.2.2.1.symm (φd σ (Fin.cast hpar.2.2.1 j))) = φd σ (Fin.cast hpar.2.2.1 j)
                    simp
                  have hact_match : ∀ (σ : H₀) w (hw : cand.wrToPerm w ∈ GalLab f ℓ), w.right c₀ = c₀ → w.left c₀ = σ.1 → ∀ j : Fin (a_p * b_p), (actB w (c₀, Fin.cast hpar.2.2.1 j)).2 = Fin.cast hpar.2.2.1 (φ σ j) := fun σ w hw hrc hlc j => hactB_uniq w hw c₀ (Fin.cast hpar.2.2.1 j) (Fin.cast hpar.2.2.1 (φ σ j)) fun ω' => by
                    constructor
                    · intro hω
                      rw [hrc] at hω
                      rw [hφ_cast] at hω
                      obtain ⟨ω₀, hω₀, hω_eq⟩ := (permOnTupleBlocks_spec (parts := parts_at c₀) (hsys c₀).1 (hsys c₀).2.2.2.1 σ.1 (fun i => (hsys c₀).2.2.2.2 σ.1 σ.2 i) (fun j'' => (hsys c₀).2.2.2.2 σ.1⁻¹ (H₀.inv_mem σ.2) j'') (Fin.cast hpar.2.2.1 j) ω').1 hω
                      exact ⟨ω₀, hω₀, by rw [hω_eq]; simp [hlc, hrc]⟩
                    · rintro ⟨ω₀, hω₀, hω_eq⟩
                      rw [hrc]
                      rw [hφ_cast]
                      exact (permOnTupleBlocks_spec (parts := parts_at c₀) (hsys c₀).1 (hsys c₀).2.2.2.1 σ.1 (fun i => (hsys c₀).2.2.2.2 σ.1 σ.2 i) (fun j'' => (hsys c₀).2.2.2.2 σ.1⁻¹ (H₀.inv_mem σ.2) j'') (Fin.cast hpar.2.2.1 j) ω').2 ⟨ω₀, hω₀, by rw [hω_eq]; simp [hlc, hrc]⟩
                  have hchk_c0 : (∀ x, isEquivPartitionAB (fun j₁ j₂ => (j₁ == j₂) || decide ((c₀, x, Fin.cast hpar.2.2.1 j₁, Fin.cast hpar.2.2.1 j₂) ∈ O₁)) a_p b_p = true) ∧ ((List.finRange cand.m).map fun x => canonClasses (fun j₁ j₂ => (j₁ == j₂) || decide ((c₀, x, Fin.cast hpar.2.2.1 j₁, Fin.cast hpar.2.2.1 j₂) ∈ O₁))).Nodup := (by have h := List.all_eq_true.1 hchk c₀ (List.mem_finRange c₀); simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq] at h; exact h)
                  obtain ⟨e₀, he₀_iff⟩ := paF1_equiv_of_rel hpar.1 hpar.2.1 (hpar.2.2.1.symm ▸ hpar.2.2.2) _ hchk_c0.1 hchk_c0.2
                  have he₀_eq : ∀ (σ : H₀) x, e₀ (σ.1 x) = partAct (φ σ) (e₀ x) := by
                    intro σ x
                    apply equivar_same_of_rel (by omega)
                    intro u v
                    obtain ⟨w, hw, hrc, hlc⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ σ.1).1 σ.2
                    have hw' : cand.wrToPerm w⁻¹ ∈ GalLab f ℓ := by rw [map_inv]; exact (GalLab f ℓ).inv_mem hw
                    have hrc' : (w⁻¹).right c₀ = c₀ := by
                      rw [Wr.inv_right']
                      change w.right.symm c₀ = c₀
                      exact (Equiv.symm_apply_eq w.right).2 hrc.symm
                    have hlc' : (w⁻¹).left c₀ = (σ.1)⁻¹ := by
                      rw [Wr.inv_left_apply, hrc, hlc]
                    have hrel_uv : ((u == v) || decide ((c₀, σ.1 x, Fin.cast hpar.2.2.1 u, Fin.cast hpar.2.2.1 v) ∈ O₁)) =
                        ((φ σ⁻¹ u == φ σ⁻¹ v) || decide ((c₀, x, Fin.cast hpar.2.2.1 (φ σ⁻¹ u), Fin.cast hpar.2.2.1 (φ σ⁻¹ v)) ∈ O₁)) := by
                      apply Bool.eq_iff_iff.2
                      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, map_inv]
                      constructor
                      · rintro (huv | hm)
                        · left
                          rw [huv]
                        · right
                          refine (hO1_iff _ hm _).2 ⟨w⁻¹, hw', ?_⟩
                          refine Prod.ext hrc' (Prod.ext ?_ (Prod.ext ?_ ?_))
                          · rw [show (w⁻¹).left ((w⁻¹).right c₀) = (w⁻¹).left c₀ from congrArg (w⁻¹).left hrc', hlc']
                            simpa [Equiv.Perm.inv_def] using (σ.1).symm_apply_apply x
                          · simpa [map_inv] using hact_match σ⁻¹ w⁻¹ hw' hrc' hlc' u
                          · simpa [map_inv] using hact_match σ⁻¹ w⁻¹ hw' hrc' hlc' v
                      · rintro (huv | hm)
                        · left
                          exact (φ σ).injective (by simpa [Equiv.Perm.inv_def] using congrArg (φ σ) huv)
                        · right
                          refine (hO1_iff _ hm _).2 ⟨w, hw, ?_⟩
                          refine Prod.ext hrc (Prod.ext ?_ (Prod.ext ?_ ?_))
                          · rw [hrc, hlc]
                          · simpa using hact_match σ w hw hrc hlc ((φ σ)⁻¹ u)
                          · simpa using hact_match σ w hw hrc hlc ((φ σ)⁻¹ v)
                    rw [he₀_iff, hrel_uv, ← he₀_iff x (φ σ⁻¹ u) (φ σ⁻¹ v)]
                    constructor
                    · rintro ⟨B, hB, hu, hv⟩
                      refine ⟨B.map (φ σ).toEmbedding, (partAct_swap_mem_iff (e₀ x) (φ σ) _).2 ⟨B, hB, rfl⟩, ?_, ?_⟩
                      · exact Finset.mem_map.2 ⟨_, hu, by simp⟩
                      · exact Finset.mem_map.2 ⟨_, hv, by simp⟩
                    · rintro ⟨B, hB, hu, hv⟩
                      obtain ⟨B₀, hB₀, rfl⟩ := (partAct_swap_mem_iff (e₀ x) (φ σ) B).1 hB
                      refine ⟨B₀, hB₀, ?_, ?_⟩
                      · obtain ⟨u', hu', hu''⟩ := Finset.mem_map.1 hu
                        simpa [← hu''] using hu'
                      · obtain ⟨v', hv', hv''⟩ := Finset.mem_map.1 hv
                        simpa [← hv''] using hv'
                  have hH0_map : H₀.map (permCongrHom e₀).toMonoidHom = (Subgroup.map φ ⊤).map (partActHom a_p b_p (a_p * b_p)) := by
                    ext π
                    simp only [Subgroup.mem_map, MonoidHom.coe_comp, Function.comp_apply, Subgroup.mem_top, true_and]
                    constructor
                    · rintro ⟨g, hg, rfl⟩
                      refine ⟨φ ⟨g, hg⟩, ?_, ?_⟩
                      · exact ⟨⟨g, hg⟩, rfl⟩
                      · exact Equiv.ext fun P => by simpa [permCongrHom, partActHom] using (he₀_eq ⟨g, hg⟩ (e₀.symm P)).symm
                    · rintro ⟨_, ⟨⟨g, hg⟩, _, rfl⟩, rfl⟩
                      refine ⟨g, hg, ?_⟩
                      exact Equiv.ext fun P => by simpa [permCongrHom, partActHom] using he₀_eq ⟨g, hg⟩ (e₀.symm P)
                  have htransPt : IsPretransitive (Subgroup.map φ ⊤) (Fin (a_p * b_p)) := ⟨fun j₁ j₂ => by obtain ⟨ω₁, hω₁⟩ := List.exists_mem_of_ne_nil _ ((hsys c₀).1 _ (List.get_mem _ (Fin.cast hpar.2.2.1 j₁))); obtain ⟨ω₂, hω₂⟩ := List.exists_mem_of_ne_nil _ ((hsys c₀).1 _ (List.get_mem _ (Fin.cast hpar.2.2.1 j₂))); obtain ⟨σ, hσ, hσω⟩ := hO_trans ω₁ ((hsys c₀).2.2.1 _ (List.get_mem _ _) _ hω₁) ω₂ ((hsys c₀).2.2.1 _ (List.get_mem _ _) _ hω₂); refine ⟨⟨φ ⟨σ, hσ⟩, Subgroup.mem_map.2 ⟨⟨σ, hσ⟩, Subgroup.mem_top _, rfl⟩⟩, ?_⟩; by_contra hne; change φ ⟨σ, hσ⟩ j₁ ≠ j₂ at hne; refine (hsys c₀).2.2.2.1 _ _ (Fin.cast_injective _ |>.ne hne) ω₂ ?_ hω₂; rw [hφ_cast]; exact (permOnTupleBlocks_spec (parts := parts_at c₀) (hsys c₀).1 (hsys c₀).2.2.2.1 σ (fun i => (hsys c₀).2.2.2.2 σ hσ i) (fun j'' => (hsys c₀).2.2.2.2 σ⁻¹ (H₀.inv_mem hσ) j'') (Fin.cast hpar.2.2.1 j₁) ω₂).2 ⟨ω₁, hω₁, hσω.symm⟩⟩
                  have hprim0 := coord_prim_of_global_prim cand ((isPrimitiveGal_iff ℓ).1 hprim) hle c₀; have htransPart : IsPretransitive ((Subgroup.map φ ⊤).map (partActHom a_p b_p (a_p * b_p))) (Equipartition a_p b_p (a_p * b_p)) := hH0_map ▸ (isPreprimitive_map_permCongr e₀ hprim0).1
                  have hord_e0 : Nat.card (Equipartition a_p b_p (a_p * b_p)) ^ 8 < Nat.card ((Subgroup.map φ ⊤).map (partActHom a_p b_p (a_p * b_p))) := by rw [← hH0_map, Subgroup.card_map_of_injective (permCongrHom e₀).injective, Nat.card_congr e₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin]; exact hord
                  obtain ⟨hd8, hsq, h4lt⟩ := f1_d_ge_eight_and_four_pow_lt hpar.1 hpar.2.1 (by rintro _ ⟨_, ⟨⟨g, hg⟩, _, rfl⟩, rfl⟩; exact ⟨_, rfl⟩) hord_e0; rw [Nat.card_congr e₀.symm, Nat.card_eq_fintype_card, Fintype.card_fin] at hsq h4lt; obtain ⟨-, hAlt⟩ := f1_giant_cert_of_irred hPrimLit hpar.1 hpar.2.1 htransPt htransPart hord_e0; have hAlt_sub : alternatingGroup (Fin (a_p * b_p)) ≤ Subgroup.map φ ⊤ := fun g hg => hAlt (by simpa [IsGiant] using hg)
                  let S₀ : Subgroup (Perm (Fin cand.m)) := ((alternatingGroup (Fin (a_p * b_p))).map (partActHom a_p b_p (a_p * b_p))).comap (permCongrHom e₀).toMonoidHom
                  have hS0_le : S₀ ≤ H₀ := fun g hg => by obtain ⟨g', hg', heq⟩ := hH0_map.symm ▸ Subgroup.map_mono hAlt_sub hg; exact (permCongrHom e₀).injective heq ▸ hg'
                  have hS0_norm : (S₀.subgroupOf H₀).Normal := ⟨fun ⟨g, hg⟩ hgS ⟨h, hh⟩ => by rw [Subgroup.mem_subgroupOf] at hgS ⊢; simp only [S₀, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_inv] at hgS ⊢; obtain ⟨a₀, ha₀, ha₀eq⟩ := hgS; exact ⟨φ ⟨h, hh⟩ * a₀ * (φ ⟨h, hh⟩)⁻¹, (inferInstance : (alternatingGroup _).Normal).conj_mem a₀ ha₀ _, by simp [map_mul, map_inv, ha₀eq, show permCongrHom e₀ h = partActHom a_p b_p (a_p * b_p) (φ ⟨h, hh⟩) from Equiv.ext fun P => by simpa [permCongrHom, partActHom] using (he₀_eq ⟨h, hh⟩ (e₀.symm P))]⟩⟩
                  have hph_inj := partActHom_injective hpar.1 hpar.2.1 rfl
                  let fH : alternatingGroup (Fin (a_p * b_p)) →* S₀ :=
                    { toFun := fun x => ⟨permCongrHom e₀.symm (partActHom a_p b_p (a_p * b_p) x.1), by
                        simp only [S₀, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
                        exact ⟨x.1, x.2, by ext P; simp [permCongrHom]⟩⟩
                      map_one' := by ext P; simp [permCongrHom]
                      map_mul' := by intro x y; ext P; simp [permCongrHom] }
                  let eS : alternatingGroup (Fin (a_p * b_p)) ≃* S₀ :=
                    MulEquiv.ofBijective fH
                      ⟨fun x y h => Subtype.ext (hph_inj ((permCongrHom e₀.symm).injective (congrArg Subtype.val h))),
                       fun ⟨x, a₀, ha₀, ha₀eq⟩ => ⟨⟨a₀, ha₀⟩, Subtype.ext (by
                         have h := congrArg (Equiv.permCongr e₀.symm) ha₀eq
                         show (Equiv.permCongr e₀.symm) ((partActHom a_p b_p (a_p * b_p)) a₀) = x
                         rw [h]
                         simpa [Equiv.permCongr_symm] using (Equiv.symm_apply_apply (Equiv.permCongr e₀) x))⟩⟩
                  have hS0_simp : IsSimpleGroup S₀ := by
                    haveI : IsSimpleGroup (alternatingGroup (Fin (a_p * b_p))) := alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; nlinarith)
                    exact eS.symm.isSimpleGroup
                  have hS0_na : ∃ x y : S₀, x * y ≠ y * x := by obtain ⟨x, y, hxy⟩ := alternating_nonabelian (m := a_p * b_p) (by nlinarith); exact ⟨eS x, eS y, fun h => hxy (eS.injective (by simpa [map_mul] using h))⟩
                  have hS0_cent : Subgroup.centralizer (S₀ : Set (Perm (Fin cand.m))) ⊓ H₀ = ⊥ := eq_bot_iff.2 fun g ⟨hgC, hgH⟩ => Subgroup.mem_bot.2 <| (permCongrHom e₀).injective <| by
                    have hgc : ∀ a ∈ alternatingGroup (Fin (a_p * b_p)), φ ⟨g, hgH⟩ * a = a * φ ⟨g, hgH⟩ := fun a ha => hph_inj <| by
                      have h1 := Subgroup.mem_centralizer_iff.1 hgC (eS ⟨a, ha⟩).1 (eS ⟨a, ha⟩).2
                      have hce := congrArg (permCongrHom e₀) h1
                      have hgperm : e₀.permCongr g = partActHom a_p b_p (a_p * b_p) (φ ⟨g, hgH⟩) := Equiv.ext fun P => (by simpa [permCongrHom, partActHom] using he₀_eq ⟨g, hgH⟩ (e₀.symm P))
                      simpa [fH, eS, permCongrHom, ← Equiv.permCongr_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply, hgperm, map_mul] using hce.symm
                    have hφ1 : φ ⟨g, hgH⟩ = 1 := by
                      ext i
                      by_contra hne
                      have hex1 : ∃ j k : Fin (a_p * b_p), j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ j ≠ (φ ⟨g, hgH⟩) i ∧ k ≠ (φ ⟨g, hgH⟩) i := by
                        let s := (Finset.univ : Finset (Fin (a_p * b_p))).filter fun z => z ≠ i ∧ z ≠ (φ ⟨g, hgH⟩) i
                        have hs : 2 ≤ s.card := by
                          have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin (a_p * b_p))) {i, (φ ⟨g, hgH⟩) i}
                          have hle2 : ({i, (φ ⟨g, hgH⟩) i} : Finset (Fin (a_p * b_p))).card ≤ 2 := Finset.card_le_two
                          rw [show s = Finset.univ \ {i, (φ ⟨g, hgH⟩) i} from by ext z; simp [s, and_comm]]
                          have hc : (Finset.univ : Finset (Fin (a_p * b_p))).card = a_p * b_p := Finset.card_fin _
                          have h8 : 8 ≤ a_p * b_p := by nlinarith
                          have hinter : (Finset.univ ∩ {i, (φ ⟨g, hgH⟩) i}).card ≤ 2 := le_trans (Finset.card_le_card (Finset.inter_subset_right)) hle2
                          omega
                        obtain ⟨j, hj⟩ := Finset.card_pos.1 (by omega : 0 < s.card)
                        obtain ⟨k, hk⟩ := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hj]; omega : 0 < (s.erase j).card)
                        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, s] at hj hk
                        exact ⟨j, k, hj.1, hk.2.1, hk.1.symm, hj.2, hk.2.2⟩
                      obtain ⟨j, k, hji, hki, hjk, hjg, hkg⟩ := hex1
                      have hcomm := congrFun (congrArg DFunLike.coe (hgc _ (isThreeCycle_formPerm hjk hji hki).mem_alternatingGroup)) i
                      simp [Perm.mul_apply, List.formPerm_cons_cons, List.formPerm_singleton, Equiv.swap_apply_def, hji.symm, hki.symm, hjk, hjg.symm, hkg.symm, hne] at hcomm
                      by_cases hi : (φ ⟨g, hgH⟩) i = i
                      · exact hne (by rw [hi]; rfl)
                      · have hi' : ¬ ((φ ⟨g, hgH⟩) i = i) := hi
                        have hxj' : ¬ ((φ ⟨g, hgH⟩) i = j) := Ne.symm hjg
                        have hcomm1 : (φ ⟨g, hgH⟩) j = (if ((φ ⟨g, hgH⟩) i = j) then k else if ((φ ⟨g, hgH⟩) i = i) then j else if ((φ ⟨g, hgH⟩) i = i) then k else (φ ⟨g, hgH⟩) i) := by
                          simpa only [if_neg hi'] using hcomm
                        have hcomm2 : (φ ⟨g, hgH⟩) j = (if ((φ ⟨g, hgH⟩) i = i) then j else if ((φ ⟨g, hgH⟩) i = i) then k else (φ ⟨g, hgH⟩) i) := by
                          simpa only [if_neg hxj'] using hcomm1
                        have hcomm3 : (φ ⟨g, hgH⟩) j = (φ ⟨g, hgH⟩) i := by
                          simpa only [if_neg hi'] using hcomm2
                        exact hji ((φ ⟨g, hgH⟩).injective hcomm3)
                    exact Equiv.ext fun P => by
                      have hone : Equiv.toEmbedding (1 : Perm (Fin (a_p * b_p))) = Function.Embedding.refl (Fin (a_p * b_p)) := rfl
                      have hmap : Finset.map (Equiv.toEmbedding (1 : Perm (Fin (a_p * b_p)))) = id := by
                        funext s
                        rw [hone]
                        exact Finset.map_refl
                      have hpart : partAct (1 : Perm (Fin (a_p * b_p))) P = P := by
                        apply Subtype.ext
                        change P.1.image (Finset.map (Equiv.toEmbedding (1 : Perm (Fin (a_p * b_p))))) = P.1
                        rw [hmap]
                        exact Finset.image_id
                      have h := he₀_eq ⟨g, hgH⟩ (e₀.symm P)
                      rw [hφ1] at h
                      rw [show e₀ (e₀.symm P) = P from Equiv.apply_symm_apply e₀ P] at h
                      rw [hpart] at h
                      simpa [permCongrHom] using h
                  have hAS : IsAlmostSimple H₀ := ⟨S₀, hS0_le, hS0_norm, hS0_simp, let ⟨x, y, hxy⟩ := hS0_na; ⟨x.1, x.2, y.1, y.2, fun h => hxy (Subtype.ext h)⟩, hS0_cent⟩; have hF1_H0 : IsF1PartitionAS H₀ := ⟨a_p, b_p, e₀, hpar.1, hpar.2.1, hd8, hH0_map.symm ▸ Subgroup.map_mono hAlt_sub, hH0_map.symm ▸ Subgroup.map_le_range _ _⟩
                  obtain ⟨π_c, -, hG_top, hcomp_eq, htr_slice⟩ := paF1_glob_top_of_slice0 ((isPrimitiveGal_iff ℓ).1 hprim) hle c₀; let ι_glob := cand.coordVecEquiv.trans (Equiv.piCongrRight fun c => (π_c c).symm); let ι_eq := ι_glob.trans (Equiv.piCongrRight fun _ => e₀)
                  have hbase_eq := paF1_socle_in_base hAut hPrimLit hpar.1 hpar.2.1 cand.hl hd8 (isPreprimitive_map_permCongr ι_eq ((isPrimitiveGal_iff ℓ).1 hprim)) hAlt (fun x hx => by
                    obtain ⟨g, hg, hgx⟩ := Subgroup.mem_map.1 hx; subst hgx
                    obtain ⟨τ, ρ, hρ, hf⟩ := hG_top ⟨g, hg, rfl⟩
                    have hcomp : permCongrHom ι_eq g = permCongrHom (Equiv.piCongrRight fun _ => e₀) (permCongrHom ι_glob g) := by
                      ext z; simp [ι_eq, permCongrHom, Equiv.permCongr_apply]
                    refine ⟨τ, fun c => Equiv.permCongr e₀ (ρ c), fun c => by rw [← hH0_map]; exact ⟨ρ c, hρ c, rfl⟩, fun z c => ?_⟩
                    change (permCongrHom ι_eq g) z (τ c) = (Equiv.permCongr e₀ (ρ c)) (z c)
                    rw [hcomp, Equiv.permCongr_apply]
                    change e₀ ((permCongrHom ι_glob g) ((Equiv.piCongrRight fun _ => e₀).symm z) (τ c)) = e₀ (ρ c (e₀.symm (z c)))
                    exact congrArg e₀ (hf ((Equiv.piCongrRight fun _ => e₀).symm z) c)) fun c => by
                    rw [← hH0_map]
                    show prodCompGroup (Subgroup.map ι_eq.permCongrHom.toMonoidHom (GalLab f ℓ)) c = Subgroup.map e₀.permCongrHom.toMonoidHom H₀
                    ext h
                    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, coordCompGroup_eq_prodCompGroup cand hle c₀]
                    constructor
                    · intro hh
                      obtain ⟨g, hgG, τ, σ, hf, hτ, hσ⟩ := hh
                      obtain ⟨g₀, hg₀, hg₀eq⟩ := Subgroup.mem_map.1 hgG
                      obtain ⟨τ', ρ, hρ, hf'⟩ := hG_top ⟨g₀, hg₀, rfl⟩
                      refine ⟨ρ (τ'⁻¹ c), hρ (τ'⁻¹ c), ?_⟩
                      rw [← hσ]; refine Equiv.ext fun w => ?_
                      have h1 := hf (fun _ : Fin cand.l => w) c
                      rw [hτ] at h1; rw [← hg₀eq] at h1; rw [← h1]
                      have hcomp' : permCongrHom ι_eq g₀ = permCongrHom (Equiv.piCongrRight fun _ => e₀) (permCongrHom ι_glob g₀) := by
                        ext z; simp [ι_eq, permCongrHom, Equiv.permCongr_apply]
                      change _ = (permCongrHom ι_eq g₀) (fun _ => w) c
                      rw [hcomp']
                      change e₀ (ρ (τ'⁻¹ c) (e₀.symm w)) = e₀ ((permCongrHom ι_glob g₀) ((Equiv.piCongrRight fun _ => e₀).symm (fun _ => w)) c)
                      have h2 := hf' ((Equiv.piCongrRight fun _ => e₀).symm (fun _ => w)) (τ'⁻¹ c)
                      rw [show τ' (τ'⁻¹ c) = c from Equiv.apply_symm_apply τ' c] at h2
                      exact (congrArg e₀ h2).symm
                    · rintro ⟨x, hx, rfl⟩
                      have hx' : x ∈ prodCompGroup (Subgroup.map ι_glob.permCongrHom.toMonoidHom (GalLab f ℓ)) c := by
                        rw [show prodCompGroup (Subgroup.map ι_glob.permCongrHom.toMonoidHom (GalLab f ℓ)) c = _ from hcomp_eq c]; exact hx
                      obtain ⟨_, ⟨g, hg, rfl⟩, τ, σ, hf, hτ, hσ⟩ := hx'
                      have hcomp : permCongrHom ι_eq g = permCongrHom (Equiv.piCongrRight fun _ => e₀) (permCongrHom ι_glob g) := by
                        ext z; simp [ι_eq, permCongrHom, Equiv.permCongr_apply]
                      refine ⟨permCongrHom ι_eq g, ⟨g, hg, rfl⟩, τ, fun k => permCongrHom e₀ (σ k), fun z k => ?_, hτ, congrArg (permCongrHom e₀) hσ⟩
                      rw [hcomp]
                      change e₀ ((permCongrHom ι_glob g) ((Equiv.piCongrRight fun _ => e₀).symm z) (τ k)) = e₀ (σ k (e₀.symm (z k)))
                      exact congrArg e₀ (hf _ k)
                  have hBase_S0 : baseGroup S₀ cand.l ≤ (GalLab f ℓ).map (permCongrHom ι_glob).toMonoidHom := fun x hx => by
                    obtain ⟨σ, hσ, rfl⟩ := mem_baseGroup.1 hx
                    have hmem := hbase_eq (mem_baseGroup.2 ⟨fun c => permCongrHom e₀ (σ c), fun c => by obtain ⟨a₀, ha₀, ha₀eq⟩ := hσ c; exact ⟨a₀, ha₀, by simpa [permCongrHom] using ha₀eq⟩, rfl⟩)
                    obtain ⟨g, hg, hge⟩ := hmem
                    refine ⟨g, hg, (permCongrHom (Equiv.piCongrRight fun _ => e₀)).injective ?_⟩
                    have hc : permCongrHom (Equiv.piCongrRight fun _ => e₀) (permCongrHom ι_glob g) = permCongrHom ι_eq g := by
                      ext z; simp [ι_eq, permCongrHom, Equiv.permCongr_apply]
                    refine hc.trans (hge.trans ?_)
                    ext z j; simp [baseHom_apply, permCongrHom]
                  refine ⟨hst_sp, ⟨hd8, hsq, h4lt⟩, hord, cand.m, cand.l, H₀, S₀, cand.hl, hprim0, hAS, hF1_H0, hS0_le, hS0_norm, hS0_simp, hS0_na, ι_glob, hBase_S0, hG_top, htr_slice⟩


end MainTheorems
end Proofs
end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

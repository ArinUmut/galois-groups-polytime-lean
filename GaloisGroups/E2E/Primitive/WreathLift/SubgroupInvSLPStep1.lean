import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPStep1Base

/-!
# Computable Step-1 Reduction & Orbit Selection for `ConstructInv` (`SubgroupInvSLPStep1`)

Provides the computable Step-1 and orbit-selection subprograms used by `ConstructInv`:
- `Step1RedOut`, `constructInvStep1ReduceP` (+ `_spec`, `_stab_le`, `cost_constructInvStep1ReduceP`),
- `constructInvSelectOrbitAuxP`, `constructInvSelectOrbitP` (+ `_spec`, `cost_constructInvSelectOrbitP`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators SimpleQuotients Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.OuterShared
open scoped commutatorElement

section Step1Programs

/-- Output of the Step-1 giant-quotient reduction of `(H, K₁)` on `pts`:
- `gGens`: reduced generators (`≤ n ^ 2`) of `G := π_pts⁻¹((H|_pts)^∞) ◁ H`,
- `m1Gens`: reduced generators (`≤ n ^ 2`) of `M₁ := G ⊓ K₁`,
- `ts_K1M1`: left transversal of `M₁` in `K₁` (`length ≤ 6 ^ (pts.length - 1)`),
- `ts_HK1`: left transversal of `K₁` in `H` (`head? = some 1`, `length ≤ max pts.length 1`). -/
structure Step1RedOut (n : ℕ) where
  gGens : List (Perm (Fin n))
  m1Gens : List (Perm (Fin n))
  ts_K1M1 : List (Perm (Fin n))
  ts_HK1 : List (Perm (Fin n))

private lemma cosetSubgroupBFSP_fst_len_le (O : GOracle) {n : ℕ}
    (A_gens : List (Perm (Fin n))) (memK : Perm (Fin n) → GProg Bool) (cap : ℕ) :
    ((cosetSubgroupBFSP n A_gens memK cap).run O).1.length ≤ n * n := by
  simp only [cosetSubgroupBFSP, Prog.run_bind, run_simsReduceP, Prog.run_pure']
  simpa [run_simsReduceP] using (simsReduceP_spec O _).2

private lemma homPreimageP_fst_len_le (O : GOracle) {n d : ℕ}
    (A_gens : List (Perm (Fin n))) (φ : Perm (Fin n) → Perm (Fin d))
    (H_gens : List (Perm (Fin d))) (cap : ℕ) :
    ((homPreimageP n d A_gens φ H_gens cap).run O).1.length ≤ n * n := by
  simp only [homPreimageP, Prog.run_bind, run_stabChainP]
  exact cosetSubgroupBFSP_fst_len_le O A_gens _ cap

/-- Step-1 reduction for `ConstructInv` (`Full_B_Algorithm.md` §2.2): shrinks `(H, K₁)` to the
solvable-residual preimage `G = π_pts⁻¹((H|_pts)^∞)` and `M₁ = G ⊓ K₁`, together with left
transversals of `M₁` in `K₁` (`≤ 6 ^ (r - 1)`) and of `K₁` in `H` (`≤ r`). -/
def constructInvStep1ReduceP (n : ℕ) (pts : List (Fin n))
    (hGens k1Gens : List (Perm (Fin n))) : GProg (Step1RedOut n) := do
  let r := pts.length
  let hPts := hGens.map (restrictPerm pts)
  let gPts ← perfCorePtsP r hPts
  let prG ← homPreimageP n r hGens (restrictPerm pts) gPts (6 ^ (r - 1))
  let prM₁ ← cosetSubgroupBFSP n k1Gens (fun k => isSubgroupGenP n [k] prG.1) (6 ^ (r - 1))
  let prH ← cosetSubgroupBFSP n hGens (fun h => isSubgroupGenP n [h] k1Gens) r
  pure ⟨prG.1, prM₁.1, prM₁.2, prH.2⟩

#assert_computable GaloisGroups.E2E.Primitive.constructInvStep1ReduceP

private lemma restrictPerm_genGroup_range {n : ℕ} {pts : List (Fin n)} (hnd : pts.Nodup)
    (hGens : List (Perm (Fin n)))
    (hH_pts : ∀ h ∈ genGroup hGens, ∀ x ∈ pts, h x ∈ pts) :
    genGroup (hGens.map (restrictPerm pts)) =
      (restrictPermHom pts hnd (genGroup hGens) hH_pts).range := by
  let H := genGroup hGens
  let π := restrictPermHom pts hnd H hH_pts
  apply le_antisymm
  · rw [genGroup_le_iff]
    intro q hq
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hq
    exact ⟨⟨h, mem_genGroup_of_mem hh⟩, rfl⟩
  · have hmem : ∀ x, x ∈ genGroup hGens →
        restrictPerm pts x ∈ genGroup (hGens.map (restrictPerm pts)) := by
      intro x hx
      unfold genGroup at hx
      induction hx using Subgroup.closure_induction with
      | mem y hy =>
        exact mem_genGroup_of_mem (List.mem_map.2 ⟨y, hy, rfl⟩)
      | one =>
        change π 1 ∈ genGroup _
        rw [map_one]; exact (genGroup _).one_mem
      | mul a b ha hb iha ihb =>
        change π (⟨a, ha⟩ * ⟨b, hb⟩) ∈ genGroup _
        rw [map_mul]; exact (genGroup _).mul_mem iha ihb
      | inv a ha iha =>
        change π ⟨a, ha⟩⁻¹ ∈ genGroup _
        rw [map_inv]; exact (genGroup _).inv_mem iha
    rintro _ ⟨⟨h, hh⟩, rfl⟩
    exact hmem h hh

private lemma derivedSeries_subgroupCongr_map {G : Type*} [Group G] {A B : Subgroup G} (h : A = B) :
    ∀ k : ℕ, (Subgroup.derivedSeries B k).map (MulEquiv.subgroupCongr h.symm).toMonoidHom =
      Subgroup.derivedSeries A k := by
  intro k
  induction k with
  | zero =>
    rw [Subgroup.derivedSeries_zero, Subgroup.derivedSeries_zero]
    ext y
    simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]
    exact ⟨⟨y.1, h ▸ y.2⟩, Subtype.ext rfl⟩
  | succ k ih =>
    rw [Subgroup.derivedSeries_succ, Subgroup.derivedSeries_succ, Subgroup.map_commutator, ih]

theorem constructInvStep1ReduceP_spec (O : GOracle) (hPS : PraegerSaxl1980)
    {n m : ℕ} (hm : 5 ≤ m) (pts : List (Fin n)) (hnd : pts.Nodup)
    (hGens k1Gens : List (Perm (Fin n)))
    (hK₁H : genGroup k1Gens ≤ genGroup hGens)
    (hK₁_idx : (genGroup k1Gens).relIndex (genGroup hGens) = m)
    (hH_pts : ∀ h ∈ genGroup hGens, ∀ x ∈ pts, h x ∈ pts)
    (hKer : genGroup hGens ⊓ fixKer (.star pts) ≤ genGroup k1Gens)
    (φ : genGroup hGens →* Perm (Fin m))
    (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map (genGroup hGens).subtype ≤ genGroup k1Gens) :
    let out := (constructInvStep1ReduceP n pts hGens k1Gens).run O
    let H := genGroup hGens
    let K₁ := genGroup k1Gens
    let G := genGroup out.gGens
    let M₁ := genGroup out.m1Gens
    let M := G ⊓ φ.ker.map H.subtype
    m ≤ pts.length ∧
    out.gGens.length ≤ n * n ∧
    out.m1Gens.length ≤ n * n ∧
    G ≤ H ∧
    (∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G) ∧
    G.relIndex H ≤ 6 ^ (pts.length - 1) ∧
    H ⊓ fixKer (.star pts) ≤ G ∧
    G ⊓ fixKer (.star pts) ≤ M ∧
    M₁ = G ⊓ K₁ ∧
    M ≤ M₁ ∧
    (∀ a ∈ G, ∀ x ∈ M, a * x * a⁻¹ ∈ M) ∧
    M₁.relIndex G = m ∧
    (∃ φ_G : G →* alternatingGroup (Fin m),
      Function.Surjective φ_G ∧ φ_G.ker = M.subgroupOf G) ∧
    IsLeftTransversal K₁ M₁ out.ts_K1M1 ∧
    out.ts_K1M1.length ≤ 6 ^ (pts.length - 1) ∧
    IsLeftTransversal H K₁ out.ts_HK1 ∧
    out.ts_HK1.head? = some 1 ∧
    out.ts_HK1.length ≤ max pts.length 1 := by
  intro out H K₁ G_out M₁_out M_out
  set r := pts.length
  set hPts := hGens.map (restrictPerm pts)
  set gPts := (perfCorePtsP r hPts).run O
  set prG := (homPreimageP n r hGens (restrictPerm pts) gPts (6 ^ (r - 1))).run O
  set prM₁ := (cosetSubgroupBFSP n k1Gens (fun k => isSubgroupGenP n [k] prG.1) (6 ^ (r - 1))).run O
  set prH := (cosetSubgroupBFSP n hGens (fun h => isSubgroupGenP n [h] k1Gens) r).run O
  have hout_eq : out = ⟨prG.1, prM₁.1, prM₁.2, prH.2⟩ := by
    dsimp only [out, constructInvStep1ReduceP]
    rw [Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_bind, Prog.run_pure']
  have hGpts_spec := perfCorePtsP_spec O r hPts
  let π := restrictPermHom pts hnd H hH_pts
  have hHpts_eq : genGroup hPts = π.range :=
    restrictPerm_genGroup_range hnd hGens hH_pts
  let G_pts := genGroup gPts
  have hGpts_le : G_pts ≤ π.range := hHpts_eq ▸ hGpts_spec.2.1
  have hGpts_norm : ∀ a ∈ π.range, ∀ g ∈ G_pts, a * g * a⁻¹ ∈ G_pts := fun a ha g hg =>
    hGpts_spec.2.2.1 a (hHpts_eq ▸ ha) g hg
  have hGpts_ds : ∃ k : ℕ, Subgroup.derivedSeries π.range k ≤ G_pts.subgroupOf π.range := by
    obtain ⟨k, hk⟩ := hGpts_spec.2.2.2.2.1
    refine ⟨k, fun ⟨x, hx⟩ hxds => ?_⟩
    have hmem' : (⟨x, hHpts_eq.symm ▸ hx⟩ : genGroup hPts) ∈ Subgroup.derivedSeries (genGroup hPts) k := by
      rw [← derivedSeries_subgroupCongr_map hHpts_eq k]
      exact ⟨⟨x, hx⟩, hxds, Subtype.ext rfl⟩
    exact hk hmem'
  have hstep := step1_perf_core_props hPS hm hK₁H hK₁_idx hnd hH_pts hKer φ hAlt hφ_ker
    hGpts_le hGpts_norm hGpts_spec.2.2.2.1 hGpts_ds
  set G_canon : Subgroup (Perm (Fin n)) := (G_pts.comap π).map H.subtype
  have hφ_mul : ∀ g₁ ∈ H, ∀ g₂ ∈ H, restrictPerm pts (g₁ * g₂) =
      restrictPerm pts g₁ * restrictPerm pts g₂ := fun g₁ h1 g₂ h2 =>
    π.map_mul ⟨g₁, h1⟩ ⟨g₂, h2⟩
  have hG_iff : ∀ g ∈ H, g ∈ G_canon ↔ restrictPerm pts g ∈ G_pts := by
    intro g hg
    constructor
    · rintro ⟨g', hg', hgg'⟩
      have heq : (⟨g, hg⟩ : H) = g' := Subtype.ext hgg'.symm
      change π ⟨g, hg⟩ ∈ G_pts
      rw [heq]; exact hg'
    · intro hg_pts
      exact ⟨⟨g, hg⟩, hg_pts, rfl⟩
  have hprG := homPreimageP_spec O hGens (restrictPerm pts) hφ_mul gPts (6 ^ (r - 1))
    G_canon hstep.2.1 hG_iff hstep.2.2.2.1
  have hG_eq : genGroup prG.1 = G_canon := hprG.1
  have hM₁_eq : G_canon ⊓ K₁ ≤ K₁ := inf_le_right
  have hmem_M₁ : ∀ k ∈ K₁, (isSubgroupGenP n [k] prG.1).run O = true ↔ k ∈ G_canon ⊓ K₁ := by
    intro k hk
    rw [isSubgroupGenP_spec, hG_eq]
    constructor
    · intro hle; exact ⟨hle (mem_genGroup_of_mem List.mem_cons_self), hk⟩
    · intro ⟨hkG, _⟩
      rw [genGroup_le_iff]
      intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hkG
  have hprM₁ := cosetSubgroupBFSP_spec O k1Gens (fun k => isSubgroupGenP n [k] prG.1)
    (6 ^ (r - 1)) (G_canon ⊓ K₁) hM₁_eq hmem_M₁ hstep.2.2.2.2.2.2.1
  have hmem_K₁ : ∀ h ∈ H, (isSubgroupGenP n [h] k1Gens).run O = true ↔ h ∈ K₁ := by
    intro h _
    rw [isSubgroupGenP_spec]
    constructor
    · intro hle; exact hle (mem_genGroup_of_mem List.mem_cons_self)
    · intro hhK₁; rw [genGroup_le_iff]; intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hhK₁
  have hprH := cosetSubgroupBFSP_spec O hGens (fun h => isSubgroupGenP n [h] k1Gens)
    r K₁ hK₁H hmem_K₁ (by rw [hK₁_idx]; exact hstep.1)
  have hpow_pos : 1 ≤ 6 ^ (r - 1) := Nat.one_le_pow _ _ (by omega)
  have hmax1 : max (6 ^ (r - 1)) 1 = 6 ^ (r - 1) := max_eq_left hpow_pos
  have hG_out : G_out = G_canon := by dsimp only [G_out]; rw [hout_eq]; exact hG_eq
  have hM₁_out : M₁_out = G_canon ⊓ K₁ := by dsimp only [M₁_out]; rw [hout_eq]; exact hprM₁.1
  have hM_out : M_out = G_canon ⊓ φ.ker.map H.subtype := by dsimp only [M_out]; rw [hG_out]
  rw [hG_out, hM₁_out, hM_out, hout_eq]
  exact ⟨hstep.1, hprG.2.1, hprM₁.2.1, hstep.2.1, hstep.2.2.1, hstep.2.2.2.1,
    hstep.2.2.2.2.1, hstep.2.2.2.2.2.1, rfl, hstep.2.2.2.2.2.2.2.1,
    hstep.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.1, hstep.2.2.2.2.2.2.2.2.2.2,
    hprM₁.1 ▸ hprM₁.2.2.1, hmax1 ▸ hprM₁.2.2.2.2, hprH.2.2.1, hprH.2.2.2.1, hprH.2.2.2.2⟩

private lemma alt_le_normal_quot_of_iso {m : ℕ} (hm : 5 ≤ m) {n : ℕ} {G H : Subgroup (Perm (Fin n))}
    (hGH : G ≤ H) (hG_norm : ∀ h ∈ H, ∀ g ∈ G, h * g * h⁻¹ ∈ G)
    (φ : H →* Perm (Fin m)) (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (φ_G : G →* alternatingGroup (Fin m)) (hφG_surj : Function.Surjective φ_G)
    (hφG_ker : φ_G.ker = (G ⊓ φ.ker.map H.subtype).subgroupOf G) :
    alternatingGroup (Fin m) ≤ (G.subgroupOf H).map φ := by
  let N : Subgroup (Perm (Fin m)) := (G.subgroupOf H).map φ
  let φ_res : G →* Perm (Fin m) := φ.comp (Subgroup.inclusion hGH)
  have hker_eq : φ_res.ker = φ_G.ker := by
    rw [hφG_ker]
    ext ⟨g, hgG⟩
    simp only [φ_res, MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.mem_subgroupOf]
    change φ ⟨g, hGH hgG⟩ = 1 ↔ g ∈ G ∧ g ∈ φ.ker.map H.subtype
    constructor
    · intro h1
      refine ⟨hgG, ⟨g, hGH hgG⟩, h1, rfl⟩
    · rintro ⟨_, h, hh_ker, hhg⟩
      have : (⟨g, hGH hgG⟩ : H) = h := Subtype.ext hhg.symm
      rw [this]; exact hh_ker
  have hcard_N : Nat.card ↥N = Nat.card ↥(alternatingGroup (Fin m)) := by
    have hN_range : N = φ_res.range := by
      ext y
      simp only [N, φ_res, Subgroup.mem_map, MonoidHom.mem_range, MonoidHom.comp_apply,
        Subgroup.mem_subgroupOf]
      exact ⟨fun ⟨g, hg, hgy⟩ => ⟨⟨g.1, hg⟩, hgy⟩, fun ⟨g, hgy⟩ => ⟨⟨g.1, hGH g.2⟩, g.2, hgy⟩⟩
    rw [hN_range]
    have hidx_eq : Nat.card (↥G ⧸ φ_res.ker) = Nat.card (↥G ⧸ φ_G.ker) := by
      change φ_res.ker.index = φ_G.ker.index
      rw [hker_eq]
    exact (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ_res).toEquiv.symm).trans
      (hidx_eq.trans (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ_G hφG_surj).toEquiv))
  let N_A : Subgroup (alternatingGroup (Fin m)) := N.comap (alternatingGroup (Fin m)).subtype
  have hNA_norm : N_A.Normal := ⟨fun a ha b => by
    change (b * a * b⁻¹).1 ∈ N
    obtain ⟨g, hgG, hga⟩ := ha
    obtain ⟨h, hhb⟩ := hAlt b.2
    refine ⟨h * g * h⁻¹, hG_norm h.1 h.2 g.1 hgG, ?_⟩
    rw [map_mul, map_mul, map_inv, hga, hhb]
    rfl⟩
  have hsimp := alternatingGroup.isSimpleGroup (by simpa using hm : 5 ≤ Nat.card (Fin m))
  rcases hsimp.eq_bot_or_eq_top_of_normal N_A with hbot | htop
  · exfalso
    let sN : N →* ℤˣ := Equiv.Perm.sign.comp N.subtype
    have hsN_inj : Function.Injective sN := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have hxA : x.1 ∈ alternatingGroup (Fin m) := Equiv.Perm.mem_alternatingGroup.2 hx
      have hxNA : (⟨x.1, hxA⟩ : alternatingGroup (Fin m)) ∈ N_A := x.2
      rw [hbot, Subgroup.mem_bot] at hxNA
      exact Subtype.ext (congrArg (fun a : alternatingGroup (Fin m) => a.1) hxNA)
    have hle2 : Nat.card ↥N ≤ 2 := by
      have hcard_u : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
      exact (Nat.card_le_card_of_injective sN hsN_inj).trans_eq hcard_u
    let fSign : Perm (Fin m) ⧸ alternatingGroup (Fin m) → ℤˣ :=
      Quotient.lift Equiv.Perm.sign fun a b hab => by
        have h1 : Equiv.Perm.sign (a⁻¹ * b) = 1 :=
          Equiv.Perm.mem_alternatingGroup.1 (QuotientGroup.leftRel_apply.1 hab)
        rw [map_mul, map_inv] at h1
        exact inv_mul_eq_one.1 h1
    have hfSign_inj : Function.Injective fSign := by
      intro q₁ q₂ hEq
      induction q₁ using Quotient.inductionOn' with | _ a =>
      induction q₂ using Quotient.inductionOn' with | _ b =>
      apply Quotient.sound'
      rw [QuotientGroup.leftRel_apply, Equiv.Perm.mem_alternatingGroup, map_mul, map_inv]
      change Equiv.Perm.sign a = Equiv.Perm.sign b at hEq
      rw [hEq, inv_mul_cancel]
    have hidx_le2 : (alternatingGroup (Fin m)).index ≤ 2 :=
      (Nat.card_le_card_of_injective fSign hfSign_inj).trans_eq
        (by rw [Nat.card_eq_fintype_card]; decide)
    have hprod := Subgroup.card_mul_index (alternatingGroup (Fin m))
    have hperm : Nat.card (Perm (Fin m)) = m.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    have h120 : 120 ≤ m.factorial := (by decide : 120 ≤ Nat.factorial 5).trans (Nat.factorial_le hm)
    rw [hperm, ← hcard_N] at hprod
    nlinarith only [hle2, hidx_le2, hprod, h120]
  · intro σ hσ
    have hmem : (⟨σ, hσ⟩ : alternatingGroup (Fin m)) ∈ N_A := by
      rw [htop]; exact Subgroup.mem_top _
    exact hmem

theorem constructInvStep1ReduceP_stab_le (O : GOracle) (hPS : PraegerSaxl1980)
    {f : ℤ[X]} (ℓ : Labelling f) {m : ℕ} (hm : 5 ≤ m) (pts : List (Fin f.natDegree))
    (hnd : pts.Nodup) (hGens k1Gens : List (Perm (Fin f.natDegree)))
    (hHGal : genGroup hGens ≤ GalLab f ℓ)
    (hK₁H : genGroup k1Gens ≤ genGroup hGens)
    (hK₁_idx : (genGroup k1Gens).relIndex (genGroup hGens) = m)
    (hH_pts : ∀ h ∈ genGroup hGens, ∀ x ∈ pts, h x ∈ pts)
    (hKer : genGroup hGens ⊓ fixKer (.star pts) ≤ genGroup k1Gens)
    (φ : genGroup hGens →* Perm (Fin m))
    (hAlt : alternatingGroup (Fin m) ≤ φ.range)
    (hφ_ker : φ.ker.map (genGroup hGens).subtype ≤ genGroup k1Gens) :
    let out := (constructInvStep1ReduceP f.natDegree pts hGens k1Gens).run O
    ∀ z : SLP f.natDegree,
      (∀ g ∈ genGroup out.gGens, slpVal ℓ (z.relabel (⇑g)) = slpVal ℓ z ↔ g ∈ genGroup out.m1Gens) →
      ∀ h ∈ genGroup hGens, slpVal ℓ (z.relabel (⇑h)) = slpVal ℓ z → h ∈ genGroup k1Gens := by
  have hsp := constructInvStep1ReduceP_spec O hPS hm pts hnd hGens k1Gens hK₁H hK₁_idx hH_pts
    hKer φ hAlt hφ_ker
  intro out z hz_stab h hh hfix
  obtain ⟨φ_G, hφG_surj, hφG_ker⟩ := hsp.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAlt_G : alternatingGroup (Fin m) ≤ ((genGroup out.gGens).subgroupOf (genGroup hGens)).map φ :=
    alt_le_normal_quot_of_iso hm hsp.2.2.2.1 hsp.2.2.2.2.1 φ hAlt φ_G hφG_surj hφG_ker
  have hz_stab' : ∀ g ∈ genGroup out.gGens,
      slpVal ℓ (z.relabel (⇑g)) = slpVal ℓ z ↔ g ∈ genGroup out.gGens ⊓ genGroup k1Gens := by
    intro g hg
    rw [← hsp.2.2.2.2.2.2.2.2.1]
    exact hz_stab g hg
  exact step1_stab_of_perf_eq_le hm hHGal hK₁H hK₁_idx hsp.2.2.2.1 hsp.2.2.2.2.1
    φ hAlt hφ_ker hAlt_G hz_stab' h hh hfix

private lemma cost_coset_subgen_le {O : GOracle} {Kr Ks C : ℕ}
    (hKr : ∀ m (gs : List (Perm (Fin m))), (simsReduceP gs).cost O ≤ Kr * (m + gs.length + 2) ^ Kr)
    (hKs : ∀ m (gs₁ gs₂ : List (Perm (Fin m))),
      (isSubgroupGenP m gs₁ gs₂).cost O ≤ Ks * (m + gs₁.length + gs₂.length + 2) ^ Ks)
    (hKrC : Kr ≤ C) (hKsC : Ks ≤ C) (hC2 : 2 ≤ C)
    {n cap X E : ℕ} (A_gens B_gens : List (Perm (Fin n)))
    (hX2 : 2 ≤ X) (hnX : n ≤ X) (hAX : A_gens.length ≤ X) (hBX : B_gens.length ≤ X ^ 2)
    (hcap : max cap 1 ≤ 2 ^ E) :
    (cosetSubgroupBFSP n A_gens (fun g => isSubgroupGenP n [g] B_gens) cap).cost O ≤
      10 * C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
  have hX1 : 1 ≤ X := by omega
  have h4X2 : 4 ≤ X ^ 2 := by
    calc 4 = 2 ^ 2 := by decide
      _ ≤ X ^ 2 := Nat.pow_le_pow_left hX2 2
  have hnn : n * n ≤ X ^ 2 := (Nat.mul_le_mul hnX hnX).trans_eq (sq X).symm
  have hM_mem : ∀ k, (isSubgroupGenP n [k] B_gens).cost O ≤ C * (4 * X ^ 2) ^ C := fun k => by
    have hlen : n + ([k] : List (Perm (Fin n))).length + B_gens.length + 2 ≤ 4 * X ^ 2 := by
      simp only [List.length_singleton]
      have hX_X2 : X ≤ X ^ 2 := Nat.le_self_pow (by omega) X
      omega
    exact (hKs n [k] B_gens).trans (Nat.mul_le_mul hKsC
      ((Nat.pow_le_pow_left hlen Ks).trans (Nat.pow_le_pow_right (by omega) hKsC)))
  have hKr' : ∀ m (gs : List (Perm (Fin m))), (simsReduceP gs).cost O ≤ C * (m + gs.length + 2) ^ C :=
    fun m gs => (hKr m gs).trans (Nat.mul_le_mul hKrC (Nat.pow_le_pow_right (by omega) hKrC))
  have hbfs := cosetSubgroupBFSP_cost_le O A_gens (fun g => isSubgroupGenP n [g] B_gens)
    cap (C * (4 * X ^ 2) ^ C) C hKr' hM_mem
  have hA_X : n + A_gens.length + 2 ≤ 2 * X ^ 2 := by
    have h3X : n + A_gens.length + 2 ≤ 3 * X := by omega
    have h32 : 3 ≤ 2 * X := by omega
    calc n + A_gens.length + 2 ≤ 3 * X := h3X
      _ ≤ (2 * X) * X := Nat.mul_le_mul_right X h32
      _ = 2 * X ^ 2 := by ring
  have h2E : 1 ≤ 2 ^ E := Nat.one_le_pow _ _ (by omega)
  have hNsch : n + max cap 1 * (n * n) + 2 ≤ 2 ^ (E + 2) * X ^ 2 := by
    have hmul_cap : max cap 1 * (n * n) ≤ 2 ^ E * X ^ 2 := Nat.mul_le_mul hcap hnn
    have hn2_sq : n + 2 ≤ X ^ 2 := by
      have : n + 2 ≤ 2 * X := by omega
      have hX_sq : X ≤ X ^ 2 := Nat.le_self_pow (by omega) X
      have h2X_sq : 2 * X ≤ X ^ 2 := by
        calc 2 * X ≤ X * X := Nat.mul_le_mul_right X hX2
          _ = X ^ 2 := (sq X).symm
      omega
    calc n + max cap 1 * (n * n) + 2 ≤ X ^ 2 + 2 ^ E * X ^ 2 := by omega
      _ ≤ 2 ^ E * X ^ 2 + 2 ^ E * X ^ 2 := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ h2E) _
      _ = 2 * 2 ^ E * X ^ 2 := by ring
      _ ≤ 4 * 2 ^ E * X ^ 2 := by
          have h24 : 2 ≤ 4 := by decide
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h24)
      _ = 2 ^ (E + 2) * X ^ 2 := by rw [pow_add]; ring
  have h2pos : 1 ≤ 2 ^ (4 * C * E + 4 * C) := Nat.one_le_pow _ _ (by omega)
  have ht1 : C * (n + A_gens.length + 2) ^ C ≤ C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
    have hp1 : (n + A_gens.length + 2) ^ C ≤ 2 ^ C * X ^ (2 * C) := by
      refine (Nat.pow_le_pow_left hA_X C).trans ?_
      rw [mul_pow, ← pow_mul]
    have h2C : 2 ^ C ≤ 2 ^ (4 * C * E + 4 * C) := Nat.pow_le_pow_right (by omega) (by omega)
    have hp2 : X ^ (2 * C) ≤ X ^ (3 * C) := Nat.pow_le_pow_right hX1 (by omega)
    calc C * (n + A_gens.length + 2) ^ C
        ≤ C * (2 ^ C * X ^ (2 * C)) := Nat.mul_le_mul_left C hp1
      _ ≤ C * (2 ^ (4 * C * E + 4 * C) * X ^ (3 * C)) :=
          Nat.mul_le_mul_left C (Nat.mul_le_mul h2C hp2)
      _ = C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
          generalize (2 ^ (4 * C * E + 4 * C)) = P2; generalize (X ^ (3 * C)) = PX; ring
  have ht2 : C * (n + max cap 1 * (n * n) + 2) ^ C ≤ C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
    have hp1 : (n + max cap 1 * (n * n) + 2) ^ C ≤ 2 ^ ((E + 2) * C) * X ^ (2 * C) := by
      refine (Nat.pow_le_pow_left hNsch C).trans ?_
      rw [mul_pow, ← pow_mul, ← pow_mul]
    have hexp1 : (E + 2) * C ≤ 4 * C * E + 4 * C := by
      have : C * E ≤ 4 * C * E := Nat.mul_le_mul_right E (by omega)
      calc (E + 2) * C = C * E + 2 * C := by ring
        _ ≤ 4 * C * E + 4 * C := by omega
    have hp2 : 2 ^ ((E + 2) * C) ≤ 2 ^ (4 * C * E + 4 * C) := Nat.pow_le_pow_right (by omega) hexp1
    have hp3 : X ^ (2 * C) ≤ X ^ (3 * C) := Nat.pow_le_pow_right hX1 (by omega)
    calc C * (n + max cap 1 * (n * n) + 2) ^ C
        ≤ C * (2 ^ ((E + 2) * C) * X ^ (2 * C)) := Nat.mul_le_mul_left C hp1
      _ ≤ C * (2 ^ (4 * C * E + 4 * C) * X ^ (3 * C)) := Nat.mul_le_mul_left C (Nat.mul_le_mul hp2 hp3)
      _ = C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
          generalize (2 ^ (4 * C * E + 4 * C)) = P2; generalize (X ^ (3 * C)) = PX; ring
  have ht3 : max cap 1 * (2 * (n * n) * (max cap 1 * (C * (4 * X ^ 2) ^ C))) +
      max cap 1 * (n * n) * (max cap 1 * (C * (4 * X ^ 2) ^ C)) ≤
      8 * C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
    set cap' := max cap 1
    have h4XC : (4 * X ^ 2) ^ C = 2 ^ (2 * C) * X ^ (2 * C) := by
      rw [mul_pow, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    have hcap_sq : cap' * cap' ≤ 2 ^ (2 * E) := by
      rw [two_mul, pow_add]
      exact Nat.mul_le_mul hcap hcap
    have hcomb : cap' * cap' * 2 ^ (2 * C) ≤ 2 ^ (4 * C * E + 4 * C) := by
      have hp_le : 2 ^ (2 * E) * 2 ^ (2 * C) = 2 ^ (2 * E + 2 * C) := (pow_add 2 _ _).symm
      have hexp : 2 * E + 2 * C ≤ 4 * C * E + 4 * C := by
        have : 2 * E ≤ 4 * C * E := Nat.mul_le_mul_right E (by omega)
        omega
      exact (Nat.mul_le_mul_right _ hcap_sq).trans (hp_le ▸ Nat.pow_le_pow_right (by omega) hexp)
    have hX_pow : X ^ 2 * X ^ (2 * C) ≤ X ^ (3 * C) := by
      rw [← pow_add]; exact Nat.pow_le_pow_right hX1 (by omega)
    have hterm : cap' * (n * n) * (cap' * (C * (4 * X ^ 2) ^ C)) ≤
        C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
      rw [h4XC]
      calc cap' * (n * n) * (cap' * (C * (2 ^ (2 * C) * X ^ (2 * C))))
          = C * (cap' * cap' * 2 ^ (2 * C)) * (n * n * X ^ (2 * C)) := by
              generalize (2 ^ (2 * C)) = P2C; generalize (X ^ (2 * C)) = PXC; ring
        _ ≤ C * 2 ^ (4 * C * E + 4 * C) * (X ^ 2 * X ^ (2 * C)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left C hcomb) (Nat.mul_le_mul_right _ hnn)
        _ ≤ C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := Nat.mul_le_mul_left _ hX_pow
    calc cap' * (2 * (n * n) * (cap' * (C * (4 * X ^ 2) ^ C))) +
          cap' * (n * n) * (cap' * (C * (4 * X ^ 2) ^ C))
        = 3 * (cap' * (n * n) * (cap' * (C * (4 * X ^ 2) ^ C))) := by
            generalize ((4 * X ^ 2) ^ C) = PF; ring
      _ ≤ 3 * (C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C)) := Nat.mul_le_mul_left 3 hterm
      _ ≤ 8 * (C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C)) := Nat.mul_le_mul_right _ (by decide)
      _ = 8 * C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
          generalize (2 ^ (4 * C * E + 4 * C)) = P2; generalize (X ^ (3 * C)) = PX; ring
  refine hbfs.trans ?_
  calc C * (n + A_gens.length + 2) ^ C + C * (n + max cap 1 * (n * n) + 2) ^ C +
        (max cap 1 * (2 * (n * n) * (max cap 1 * (C * (4 * X ^ 2) ^ C))) +
         max cap 1 * (n * n) * (max cap 1 * (C * (4 * X ^ 2) ^ C)))
      ≤ C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) +
          C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) +
          8 * C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) :=
        Nat.add_le_add (Nat.add_le_add ht1 ht2) ht3
    _ = 10 * C * 2 ^ (4 * C * E + 4 * C) * X ^ (3 * C) := by
        generalize (2 ^ (4 * C * E + 4 * C)) = P2; generalize (X ^ (3 * C)) = PX; ring

theorem cost_constructInvStep1ReduceP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (pts : List (Fin n)) (hGens k1Gens : List (Perm (Fin n))),
      (constructInvStep1ReduceP n pts hGens k1Gens).cost O ≤
        K * 2 ^ (K * pts.length) * (n + hGens.length + k1Gens.length + 2) ^ K := by
  obtain ⟨Kp, hKp⟩ := cost_perfCorePtsP hO
  obtain ⟨Kh, hKh⟩ := cost_homPreimageP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Ks, hKs⟩ := cost_isSubgroupGenP hO
  let C : ℕ := max Kp (max Kh (max Kr Ks)) + 4
  have hC2 : 2 ≤ C := by omega
  have hKpC : Kp ≤ C := by omega
  have hKhC : Kh ≤ C := by omega
  have hKrC : Kr ≤ C := by omega
  have hKsC : Ks ≤ C := by omega
  let K : ℕ := 22 * C * 2 ^ (4 * C) + 12 * C + 8
  refine ⟨K, fun n pts hGens k1Gens => ?_⟩
  set r := pts.length
  set X := n + hGens.length + k1Gens.length + 2
  have hX1 : 1 ≤ X := by omega
  have hX2 : 2 ≤ X := by omega
  have hr_pow : r ≤ 2 ^ r := Nat.lt_pow_self (by norm_num : 1 < 2) |>.le
  have hpow_r1 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
  have hcap6 : max (6 ^ (r - 1)) 1 ≤ 2 ^ (3 * r) := by
    have h68 : 6 ≤ 2 ^ 3 := by decide
    have h6r : 6 ^ (r - 1) ≤ (2 ^ 3) ^ (r - 1) := Nat.pow_le_pow_left h68 _
    have h8r : (2 ^ 3) ^ (r - 1) ≤ (2 ^ 3) ^ r := Nat.pow_le_pow_right (by omega) (Nat.sub_le r 1)
    exact max_le (h6r.trans (h8r.trans_eq (by rw [← pow_mul]))) (Nat.one_le_pow _ _ (by omega))
  set hPts := hGens.map (restrictPerm pts)
  set gPts := (perfCorePtsP r hPts).run O
  have hgPts_len : gPts.length ≤ r * r := (perfCorePtsP_spec O r hPts).1
  have h1 : (perfCorePtsP r hPts).cost O ≤ C * 2 ^ (C * r) * X ^ C := by
    have harg : r + hPts.length + 2 ≤ 2 ^ r * X := by
      have hlen : hPts.length = hGens.length := List.length_map _
      have hgx : hPts.length + 2 ≤ X := by dsimp only [X]; omega
      by_cases hr0 : r = 0
      · rw [hr0]; simp; omega
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have h2r : 2 ≤ 2 ^ r := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr1
        have hadd_mul : 2 ^ r + X ≤ 2 ^ r * X := by nlinarith only [h2r, hX2]
        omega
    calc (perfCorePtsP r hPts).cost O ≤ Kp * (r + hPts.length + 2) ^ Kp := hKp r hPts
      _ ≤ C * (2 ^ r * X) ^ C := Nat.mul_le_mul hKpC
          ((Nat.pow_le_pow_left harg Kp).trans (Nat.pow_le_pow_right (Nat.mul_pos hpow_r1 hX1) hKpC))
      _ = C * 2 ^ (C * r) * X ^ C := by rw [mul_pow, ← pow_mul, mul_comm r C, mul_assoc]
  have h2 : (homPreimageP n r hGens (restrictPerm pts) gPts (6 ^ (r - 1))).cost O ≤
      C * 2 ^ (6 * C * r) * X ^ (2 * C) := by
    have harg : n + r + hGens.length + gPts.length + 2 ≤ 2 ^ (3 * r) * X ^ 2 := by
      have hX_sq : X ≤ X ^ 2 := Nat.le_self_pow (by omega) X
      have h4_sq : 4 ≤ X ^ 2 := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ X ^ 2 := Nat.pow_le_pow_left hX2 2
      by_cases hr0 : r = 0
      · have hg0 : gPts.length = 0 := by nlinarith only [hgPts_len, hr0]
        have hpow0 : 1 = 2 ^ (3 * r) := by rw [hr0]; decide
        have hn_X2 : n + r + hGens.length + gPts.length + 2 ≤ X ^ 2 := by
          have : n + hGens.length + 2 ≤ X := by dsimp only [X]; omega
          omega
        calc n + r + hGens.length + gPts.length + 2
            ≤ X ^ 2 := hn_X2
          _ = 1 * X ^ 2 := (one_mul _).symm
          _ = 2 ^ (3 * r) * X ^ 2 := by rw [← hpow0]
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have h8r : 8 ≤ 2 ^ (3 * r) := by
          calc 8 = 2 ^ 3 := by decide
            _ ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by omega) (by omega)
        have hr2 : r * r ≤ 2 ^ (2 * r) := by rw [two_mul, pow_add]; exact Nat.mul_le_mul hr_pow hr_pow
        have h2r3 : 2 ^ (2 * r) ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by omega) (by omega)
        have hr_le : r ≤ 2 ^ (3 * r) := hr_pow.trans (Nat.pow_le_pow_right (by omega) (by omega))
        have hg_le : gPts.length ≤ 2 ^ (3 * r) := hgPts_len.trans (hr2.trans h2r3)
        have hsum : n + r + hGens.length + gPts.length + 2 ≤ X ^ 2 + 2 * 2 ^ (3 * r) := by
          have : n + hGens.length + 2 ≤ X := by dsimp only [X]; omega
          omega
        have hprod : X ^ 2 + 2 * 2 ^ (3 * r) ≤ 2 ^ (3 * r) * X ^ 2 := by nlinarith only [h4_sq, h8r]
        exact hsum.trans hprod
    have hpos_a : 1 ≤ 2 ^ (3 * r) * X ^ 2 := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.pow_pos hX1)
    calc (homPreimageP n r hGens (restrictPerm pts) gPts (6 ^ (r - 1))).cost O
        ≤ Kh * (max (6 ^ (r - 1)) 1) ^ Kh * (n + r + hGens.length + gPts.length + 2) ^ Kh :=
          hKh n r hGens (restrictPerm pts) gPts (6 ^ (r - 1))
      _ ≤ C * (2 ^ (3 * r)) ^ C * (2 ^ (3 * r) * X ^ 2) ^ C := by
          apply Nat.mul_le_mul (Nat.mul_le_mul hKhC
            ((Nat.pow_le_pow_left hcap6 Kh).trans
              (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by omega)) hKhC)))
            ((Nat.pow_le_pow_left harg Kh).trans (Nat.pow_le_pow_right hpos_a hKhC))
      _ = C * 2 ^ (6 * C * r) * X ^ (2 * C) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
          have he1 : 3 * r * C = 3 * C * r := by ring
          rw [he1]
          calc C * 2 ^ (3 * C * r) * (2 ^ (3 * C * r) * X ^ (2 * C))
              = C * (2 ^ (3 * C * r) * 2 ^ (3 * C * r)) * X ^ (2 * C) := by
                  generalize (2 ^ (3 * C * r)) = P1; generalize (X ^ (2 * C)) = PX; ring
            _ = C * 2 ^ (3 * C * r + 3 * C * r) * X ^ (2 * C) := by rw [← pow_add]
            _ = C * 2 ^ (6 * C * r) * X ^ (2 * C) := by
                rw [show 3 * C * r + 3 * C * r = 6 * C * r by ring]
  set prG := (homPreimageP n r hGens (restrictPerm pts) gPts (6 ^ (r - 1))).run O
  have hprG_len : prG.1.length ≤ n * n := homPreimageP_fst_len_le O hGens (restrictPerm pts) gPts _
  have hnn_X2 : n * n ≤ X ^ 2 := by
    have : n ≤ X := by dsimp only [X]; omega
    exact (Nat.mul_le_mul this this).trans_eq (sq X).symm
  have h3 := cost_coset_subgen_le hKr hKs hKrC hKsC hC2 (n := n) (cap := 6 ^ (r - 1)) (X := X)
    (E := 3 * r) k1Gens prG.1 hX2 (by omega) (by omega) (hprG_len.trans hnn_X2) hcap6
  have hcap_r : max r 1 ≤ 2 ^ r := max_le hr_pow hpow_r1
  have hk1_X2 : k1Gens.length ≤ X ^ 2 :=
    (by dsimp only [X]; omega : k1Gens.length ≤ X).trans (Nat.le_self_pow (by omega) X)
  have h4 := cost_coset_subgen_le hKr hKs hKrC hKsC hC2 (n := n) (cap := r) (X := X)
    (E := r) hGens k1Gens hX2 (by omega) (by omega) hk1_X2 hcap_r
  have hsum_cost : (constructInvStep1ReduceP n pts hGens k1Gens).cost O ≤
      C * 2 ^ (C * r) * X ^ C +
      (C * 2 ^ (6 * C * r) * X ^ (2 * C) +
      (10 * C * 2 ^ (4 * C * (3 * r) + 4 * C) * X ^ (3 * C) +
       10 * C * 2 ^ (4 * C * r + 4 * C) * X ^ (3 * C))) := by
    dsimp only [constructInvStep1ReduceP]
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
    exact Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 h4))
  have heK_pow : 12 * C ≤ K := by dsimp only [K]; omega
  have he3C_K : 3 * C ≤ K := by dsimp only [K]; omega
  have hX_1 : X ^ C ≤ X ^ K := Nat.pow_le_pow_right hX1 (by omega)
  have hX_2 : X ^ (2 * C) ≤ X ^ K := Nat.pow_le_pow_right hX1 (by omega)
  have hX_3 : X ^ (3 * C) ≤ X ^ K := Nat.pow_le_pow_right hX1 he3C_K
  have hP_1 : 2 ^ (C * r) ≤ 2 ^ (K * r) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r (by omega))
  have hP_2 : 2 ^ (6 * C * r) ≤ 2 ^ (K * r) :=
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r (by omega))
  have hP_3 : 2 ^ (4 * C * (3 * r) + 4 * C) ≤ 2 ^ (4 * C) * 2 ^ (K * r) := by
    rw [show 4 * C * (3 * r) + 4 * C = 4 * C + 12 * C * r by ring, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r heK_pow))
  have hP_4 : 2 ^ (4 * C * r + 4 * C) ≤ 2 ^ (4 * C) * 2 ^ (K * r) := by
    rw [show 4 * C * r + 4 * C = 4 * C + 4 * C * r by ring, pow_add]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r (by omega)))
  have h4C_1 : 1 ≤ 2 ^ (4 * C) := Nat.one_le_pow _ _ (by omega)
  have htA : C * 2 ^ (C * r) * X ^ C ≤ C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
    calc C * 2 ^ (C * r) * X ^ C ≤ C * 2 ^ (K * r) * X ^ K :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C hP_1) hX_1
      _ ≤ 2 ^ (4 * C) * (C * 2 ^ (K * r) * X ^ K) := Nat.le_mul_of_pos_left _ h4C_1
      _ = C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
          generalize (2 ^ (4 * C)) = P4; generalize (2 ^ (K * r)) = PK; generalize (X ^ K) = PX; ring
  have htB : C * 2 ^ (6 * C * r) * X ^ (2 * C) ≤ C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
    calc C * 2 ^ (6 * C * r) * X ^ (2 * C) ≤ C * 2 ^ (K * r) * X ^ K :=
          Nat.mul_le_mul (Nat.mul_le_mul_left C hP_2) hX_2
      _ ≤ 2 ^ (4 * C) * (C * 2 ^ (K * r) * X ^ K) := Nat.le_mul_of_pos_left _ h4C_1
      _ = C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
          generalize (2 ^ (4 * C)) = P4; generalize (2 ^ (K * r)) = PK; generalize (X ^ K) = PX; ring
  have htC : 10 * C * 2 ^ (4 * C * (3 * r) + 4 * C) * X ^ (3 * C) ≤
      10 * C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
    calc 10 * C * 2 ^ (4 * C * (3 * r) + 4 * C) * X ^ (3 * C)
        ≤ 10 * C * (2 ^ (4 * C) * 2 ^ (K * r)) * X ^ K :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (10 * C) hP_3) hX_3
      _ = 10 * C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
          generalize (2 ^ (4 * C)) = P4; generalize (2 ^ (K * r)) = PK; generalize (X ^ K) = PX; ring
  have htD : 10 * C * 2 ^ (4 * C * r + 4 * C) * X ^ (3 * C) ≤
      10 * C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
    calc 10 * C * 2 ^ (4 * C * r + 4 * C) * X ^ (3 * C)
        ≤ 10 * C * (2 ^ (4 * C) * 2 ^ (K * r)) * X ^ K :=
          Nat.mul_le_mul (Nat.mul_le_mul_left (10 * C) hP_4) hX_3
      _ = 10 * C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K := by
          generalize (2 ^ (4 * C)) = P4; generalize (2 ^ (K * r)) = PK; generalize (X ^ K) = PX; ring
  refine hsum_cost.trans ?_
  calc C * 2 ^ (C * r) * X ^ C + (C * 2 ^ (6 * C * r) * X ^ (2 * C) +
        (10 * C * 2 ^ (4 * C * (3 * r) + 4 * C) * X ^ (3 * C) +
         10 * C * 2 ^ (4 * C * r + 4 * C) * X ^ (3 * C)))
      ≤ C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K +
          (C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K +
          (10 * C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K +
           10 * C * 2 ^ (4 * C) * 2 ^ (K * r) * X ^ K)) :=
        Nat.add_le_add htA (Nat.add_le_add htB (Nat.add_le_add htC htD))
    _ = (22 * C * 2 ^ (4 * C)) * 2 ^ (K * r) * X ^ K := by
        generalize (2 ^ (4 * C)) = P4; generalize (2 ^ (K * r)) = PK; generalize (X ^ K) = PX; ring
    _ ≤ K * 2 ^ (K * r) * X ^ K := by
        have hcoeff : 22 * C * 2 ^ (4 * C) ≤ K := by dsimp only [K]; omega
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcoeff)

/-- Scan candidate orbit point-lists `cands` and return the first `oPts` whose pointwise
fixer in `⟨gGens⟩` lies inside `⟨m1Gens⟩`. -/
def constructInvSelectOrbitAuxP (n : ℕ) (gGens m1Gens : List (Perm (Fin n))) :
    List (List (Fin n)) → List (Fin n) → GProg (List (Fin n))
  | [], fallback => pure fallback
  | oPts :: rest, fallback => do
    let k_o ← pointStabChainP n gGens oPts
    let ok ← isSubgroupGenP n k_o m1Gens
    if ok then pure oPts else constructInvSelectOrbitAuxP n gGens m1Gens rest fallback

#assert_computable GaloisGroups.E2E.Primitive.constructInvSelectOrbitAuxP

/-- Choose a `G`-orbit inside `pts` descending the giant quotient `G / M` when `G` acts
intransitively on `pts` (`Full_B_Algorithm.md` §2.2). -/
def constructInvSelectOrbitP (n : ℕ) (pts : List (Fin n)) (os : List (List (Fin pts.length)))
    (gGens m1Gens : List (Perm (Fin n))) : GProg (List (Fin n)) :=
  constructInvSelectOrbitAuxP n gGens m1Gens (os.map fun o => o.map fun i => pts[i]) pts

#assert_computable GaloisGroups.E2E.Primitive.constructInvSelectOrbitP

private lemma orbit_map_pts_props {n : ℕ} {pts : List (Fin n)} (hnd : pts.Nodup)
    (G : Subgroup (Perm (Fin n))) (hG_pts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (o : List (Fin pts.length)) (ho_ne : o ≠ []) (ho_nd : o.Nodup)
    (ho_inv : ∀ g ∈ G, ∀ i ∈ o, restrictPerm pts g i ∈ o)
    (ho_trans : ∀ i ∈ o, ∀ j ∈ o, ∃ g ∈ G, restrictPerm pts g i = j) :
    let oPts := o.map fun i : Fin pts.length => pts[i]
    oPts ≠ [] ∧ oPts.Nodup ∧ (∀ x ∈ oPts, x ∈ pts) ∧
    (∀ g ∈ G, ∀ x ∈ oPts, g x ∈ oPts) ∧
    (∀ x y : Fin n, x ∈ oPts → y ∈ oPts → ∃ g ∈ G, g x = y) := by
  intro oPts
  have ho_ne' : oPts ≠ [] := by simp [oPts, ho_ne]
  have hinj_get : Function.Injective fun i : Fin pts.length => pts[i] := fun i j h =>
    List.nodup_iff_injective_getElem.1 hnd h
  have ho_nd' : oPts.Nodup := ho_nd.map hinj_get
  have ho_sub : ∀ x ∈ oPts, x ∈ pts := fun x hx => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx
    exact List.getElem_mem _
  have ho_inv' : ∀ g ∈ G, ∀ x ∈ oPts, g x ∈ oPts := by
    intro g hg x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    have hg_inv : ∀ y ∈ pts, g y ∈ pts ∧ g⁻¹ y ∈ pts :=
      fun y hy => ⟨hG_pts g hg y hy, hG_pts g⁻¹ (G.inv_mem hg) y hy⟩
    have hget := restrictPerm_apply hnd hg_inv i
    rw [← hget]
    exact List.mem_map.2 ⟨restrictPerm pts g i, ho_inv g hg i hi, rfl⟩
  have ho_trans' : ∀ x y : Fin n, x ∈ oPts → y ∈ oPts → ∃ g ∈ G, g x = y := by
    intro x y hx hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    obtain ⟨g, hg, hgj⟩ := ho_trans i hi j hj
    refine ⟨g, hg, ?_⟩
    have hg_inv : ∀ w ∈ pts, g w ∈ pts ∧ g⁻¹ w ∈ pts :=
      fun w hw => ⟨hG_pts g hg w hw, hG_pts g⁻¹ (G.inv_mem hg) w hw⟩
    have hget := restrictPerm_apply hnd hg_inv i
    calc g pts[i] = pts[(restrictPerm pts g i).1] := hget.symm
      _ = pts[j.1] := congrArg (fun idx : Fin pts.length => pts[idx]) hgj
  exact ⟨ho_ne', ho_nd', ho_sub, ho_inv', ho_trans'⟩

theorem constructInvSelectOrbitP_spec (O : GOracle) {n m : ℕ} (hm : 5 ≤ m)
    {pts : List (Fin n)} (hnd : pts.Nodup) (_hpts_ne : pts ≠ [])
    {gGens m1Gens : List (Perm (Fin n))} {M : Subgroup (Perm (Fin n))}
    (hMM₁ : M ≤ genGroup m1Gens) (_hM₁G : genGroup m1Gens ≤ genGroup gGens)
    (hM₁_idx : (genGroup m1Gens).relIndex (genGroup gGens) = m)
    (hG_pts : ∀ g ∈ genGroup gGens, ∀ x ∈ pts, g x ∈ pts)
    (hKer : genGroup gGens ⊓ fixKer (.star pts) ≤ M)
    (_hM_norm : ∀ a ∈ genGroup gGens, ∀ x ∈ M, a * x * a⁻¹ ∈ M)
    (φ : genGroup gGens →* alternatingGroup (Fin m))
    (hφ_surj : Function.Surjective φ)
    (hφ_ker : φ.ker = M.subgroupOf (genGroup gGens))
    {os : List (List (Fin pts.length))}
    (hos_ne : os ≠ [])
    (hos_2 : 2 ≤ os.length)
    (hos_props : ∀ o ∈ os, o ≠ [] ∧ o.Nodup ∧
      (∀ q ∈ genGroup (gGens.map (restrictPerm pts)), ∀ y ∈ o, q y ∈ o) ∧
      (∀ x y : Fin pts.length, x ∈ o → y ∈ o →
        ∃ q ∈ genGroup (gGens.map (restrictPerm pts)), q x = y))
    (hos_disj : os.Pairwise List.Disjoint)
    (hos_cov : ∀ x : Fin pts.length, ∃ o ∈ os, x ∈ o) :
    let G := genGroup gGens
    let oPts := (constructInvSelectOrbitP n pts os gGens m1Gens).run O
    oPts ≠ [] ∧ oPts.Nodup ∧ oPts.length < pts.length ∧
    m ≤ oPts.length ∧
    (∀ x ∈ oPts, x ∈ pts) ∧
    (∀ g ∈ G, ∀ x ∈ oPts, g x ∈ oPts) ∧
    (∀ x y : Fin n, x ∈ oPts → y ∈ oPts → ∃ g ∈ G, g x = y) ∧
    G ⊓ fixKer (.star oPts) ≤ M := by
  intro G oPts
  let M₁ := genGroup m1Gens
  have hGpts_eq : genGroup (gGens.map (restrictPerm pts)) =
      (restrictPermHom pts hnd G hG_pts).range :=
    restrictPerm_genGroup_range hnd gGens hG_pts
  have ho_len_lt : ∀ o ∈ os, o.length < pts.length := by
    intro o ho
    have hdisj_sum : ∀ l : List (List (Fin pts.length)),
        (∀ b ∈ l, b.Nodup) → l.Pairwise List.Disjoint →
        (l.map List.length).sum ≤ Fintype.card (Fin pts.length) := by
      intro l hnd_l hpw
      have hnd_f : l.flatten.Nodup := List.nodup_flatten.2 ⟨hnd_l, hpw⟩
      rw [← List.length_flatten]
      exact hnd_f.length_le_card
    have hsum_le : (os.map List.length).sum ≤ pts.length := by
      simpa [Fintype.card_fin] using hdisj_sum os (fun q hq => (hos_props q hq).2.1) hos_disj
    have h_ex_other : ∃ o₂ ∈ os, o₂ ≠ o := by
      cases os with
      | nil => simp at hos_2
      | cons a tl =>
        cases tl with
        | nil => simp at hos_2
        | cons b tl2 =>
          by_cases hoa : o = a
          · refine ⟨b, List.mem_cons_of_mem _ List.mem_cons_self, fun h => ?_⟩
            have hb_mem : b ∈ a :: b :: tl2 := List.mem_cons_of_mem _ List.mem_cons_self
            have hpw := (List.pairwise_cons.1 hos_disj).1 b List.mem_cons_self
            obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (hos_props b hb_mem).1
            have hxa : x ∈ a := by rw [← hoa, ← h]; exact hx
            exact hpw hxa hx
          · exact ⟨a, List.mem_cons_self, Ne.symm hoa⟩
    obtain ⟨o₂, ho₂, hne⟩ := h_ex_other
    have hpos₂ : 1 ≤ o₂.length := List.length_pos_iff_ne_nil.2 (hos_props o₂ ho₂).1
    have hboth_le : o.length + o₂.length ≤ (os.map List.length).sum := by
      have aux : ∀ (l : List (List (Fin pts.length))), l.Pairwise List.Disjoint →
          ∀ u v : List (Fin pts.length), u ∈ l → v ∈ l → u ≠ v →
          u.length + v.length ≤ (l.map List.length).sum := by
        intro l
        induction l with
        | nil => intro _ _ _ hu; cases hu
        | cons x tl ih =>
          intro hpw u v hu hv huv
          simp only [List.map_cons, List.sum_cons]
          rcases List.mem_cons.1 hu with rfl | hu'
          · rcases List.mem_cons.1 hv with rfl | hv'
            · exact absurd rfl huv
            · have hv_le : v.length ≤ (tl.map List.length).sum :=
                List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv')
              omega
          · rcases List.mem_cons.1 hv with rfl | hv'
            · have hu_le : u.length ≤ (tl.map List.length).sum :=
                List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hu')
              omega
            · have hrec := ih (List.pairwise_cons.1 hpw).2 u v hu' hv' huv
              omega
      exact aux os hos_disj o o₂ ho ho₂ (Ne.symm hne)
    omega
  have hex_good : ∃ o ∈ os, G ⊓ fixKer (.star (o.map fun i => pts[i])) ≤ M₁ := by
    refine intrans_orbit_exists_fixKer hm hnd hMM₁ hKer φ hφ_surj hφ_ker hos_ne ?_ hos_cov
    intro o ho g hg i hi
    have hq_mem : restrictPerm pts g ∈ genGroup (gGens.map (restrictPerm pts)) :=
      hGpts_eq ▸ ⟨⟨g, hg⟩, rfl⟩
    have hget := restrictPerm_apply hnd
      (fun y hy => ⟨hG_pts g hg y hy, hG_pts g⁻¹ (G.inv_mem hg) y hy⟩) i
    exact ⟨restrictPerm pts g i, (hos_props o ho).2.2.1 (restrictPerm pts g) hq_mem i hi, hget.symm⟩
  have haux_spec : ∀ (cands : List (List (Fin n))) (fallback : List (Fin n)),
      (∃ c ∈ cands, G ⊓ fixKer (.star c) ≤ M₁) →
      (∀ c ∈ cands, ∃ o ∈ os, c = o.map fun i => pts[i]) →
      ∃ o ∈ os, (constructInvSelectOrbitAuxP n gGens m1Gens cands fallback).run O =
        (o.map fun i => pts[i]) ∧
        G ⊓ fixKer (.star (o.map fun i => pts[i])) ≤ M₁ := by
    intro cands
    induction cands with
    | nil => intro _ ⟨_, h, _⟩ _; cases h
    | cons c tl ih =>
      intro fallback ⟨c₀, hc₀_mem, hc₀_le⟩ hmap
      simp only [constructInvSelectOrbitAuxP, Prog.run_bind]
      set k_o := (pointStabChainP n gGens c).run O
      have hk_eq : genGroup k_o = G ⊓ fixKer (.star c) := by
        have h1 := (pointStabChainP_spec O n gGens c).1
        rw [← fixKer_star_eq_iInf_stab]
        exact h1
      cases hok : (isSubgroupGenP n k_o m1Gens).run O with
      | true =>
        simp only [↓reduceIte, Prog.run_pure']
        obtain ⟨o, ho, rfl⟩ := hmap c List.mem_cons_self
        have hle : G ⊓ fixKer (.star (o.map fun i => pts[i])) ≤ M₁ := by
          rw [← hk_eq]
          exact (isSubgroupGenP_spec O n k_o m1Gens).1 hok
        exact ⟨o, ho, rfl, hle⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hnot : ¬ G ⊓ fixKer (.star c) ≤ M₁ := by
          rw [← hk_eq, ← isSubgroupGenP_spec O n k_o m1Gens]
          intro ht; rw [ht] at hok; cases hok
        have hc₀_tl : c₀ ∈ tl := by
          rcases List.mem_cons.1 hc₀_mem with rfl | h
          · exact absurd hc₀_le hnot
          · exact h
        exact ih fallback ⟨c₀, hc₀_tl, hc₀_le⟩ fun w hw => hmap w (List.mem_cons_of_mem _ hw)
  obtain ⟨o_good, ho_good, hgo_le⟩ := hex_good
  obtain ⟨o, ho_mem, hoPts_eq, hKo_M₁⟩ :=
    haux_spec (os.map fun o => o.map fun i => pts[i]) pts
      ⟨o_good.map fun i => pts[i], List.mem_map.2 ⟨o_good, ho_good, rfl⟩, hgo_le⟩
      fun c hc => by
        obtain ⟨o', ho', rfl⟩ := List.mem_map.1 hc
        exact ⟨o', ho', rfl⟩
  have ho_props := orbit_map_pts_props hnd G hG_pts o (hos_props o ho_mem).1 (hos_props o ho_mem).2.1
    (fun g hg j hj => (hos_props o ho_mem).2.2.1 _ (hGpts_eq ▸ ⟨⟨g, hg⟩, rfl⟩) j hj)
    (fun x hx y hy => by
      obtain ⟨q, hq, hqy⟩ := (hos_props o ho_mem).2.2.2 x y hx hy
      obtain ⟨⟨g, hg⟩, rfl⟩ := hGpts_eq ▸ hq
      exact ⟨g, hg, hqy⟩)
  have ho_lt : (o.map fun i => pts[i]).length < pts.length := by
    rw [List.length_map]; exact ho_len_lt o ho_mem
  let inclA : alternatingGroup (Fin m) →* Perm (Fin m) := (alternatingGroup (Fin m)).subtype
  let φ_perm : G →* Perm (Fin m) := inclA.comp φ
  have hAlt_ran : alternatingGroup (Fin m) ≤ φ_perm.range := by
    intro σ hσ
    obtain ⟨g, hg⟩ := hφ_surj ⟨σ, hσ⟩
    exact ⟨g, congrArg Subtype.val hg⟩
  have hKer_M₁ : φ_perm.ker.map G.subtype ≤ M₁ := by
    intro x ⟨g, hg, hgx⟩
    have hgφ : g ∈ φ.ker := Subtype.ext (by simpa [φ_perm, inclA] using hg)
    rw [hφ_ker] at hgφ
    have hgm : (g : Perm (Fin n)) ∈ M := hgφ
    rw [← hgx]
    exact hMM₁ hgm
  have hKo_norm : (G ⊓ fixKer (.star (o.map fun i => pts[i]))).subgroupOf G |>.Normal := by
    refine ⟨fun x hx g => ?_⟩
    refine ⟨G.mul_mem (G.mul_mem g.2 hx.1) (G.inv_mem g.2), fun y hy => ?_⟩
    rw [RootTree.leaves_star] at hy
    have hginv_mem : g.1⁻¹ y ∈ o.map fun i => pts[i] :=
      ho_props.2.2.2.1 g.1⁻¹ (G.inv_mem g.2) y hy
    have hxf : x.1 (g.1⁻¹ y) = g.1⁻¹ y := hx.2 _ (by rw [RootTree.leaves_star]; exact hginv_mem)
    change (g.1 * x.1 * g.1⁻¹) y = y
    rw [Perm.mul_apply, Perm.mul_apply, hxf]
    exact g.1.apply_symm_apply y
  have hKo_M : G ⊓ fixKer (.star (o.map fun i => pts[i])) ≤ M := by
    have hle := (normal_le_ker_of_giant_quot hm φ_perm hAlt_ran (M₁.subgroupOf G)
      (fun g hg => hKer_M₁ ⟨g, hg, rfl⟩) hM₁_idx).1
      ((G ⊓ fixKer (.star (o.map fun i => pts[i]))).subgroupOf G) hKo_norm
      (fun g hg => hKo_M₁ hg)
    intro x hx
    have hxφ : (⟨x, hx.1⟩ : G) ∈ φ.ker := Subtype.ext (by simpa [φ_perm, inclA] using hle hx)
    rw [hφ_ker] at hxφ
    exact hxφ
  have hm_le_o : m ≤ (o.map fun i => pts[i]).length :=
    quot_alt_force_deg_le hm hM₁_idx ho_props.2.1 ho_props.2.2.2.1 hKo_M₁
      φ_perm hAlt_ran hKer_M₁
  change oPts ≠ [] ∧ oPts.Nodup ∧ oPts.length < pts.length ∧ m ≤ oPts.length ∧
    (∀ x ∈ oPts, x ∈ pts) ∧ (∀ g ∈ G, ∀ x ∈ oPts, g x ∈ oPts) ∧
    (∀ x y : Fin n, x ∈ oPts → y ∈ oPts → ∃ g ∈ G, g x = y) ∧ G ⊓ fixKer (.star oPts) ≤ M
  have hoPts_eq' : oPts = o.map fun i => pts[i] := hoPts_eq
  rw [hoPts_eq']
  exact ⟨ho_props.1, ho_props.2.1, ho_lt, hm_le_o, ho_props.2.2.1,
    ho_props.2.2.2.1, ho_props.2.2.2.2, hKo_M⟩

theorem cost_constructInvSelectOrbitP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (n : ℕ) (pts : List (Fin n)) (os : List (List (Fin pts.length)))
      (gGens m1Gens : List (Perm (Fin n))),
      (constructInvSelectOrbitP n pts os gGens m1Gens).cost O ≤
        K * (n + os.length + (os.map List.length).sum + gGens.length + m1Gens.length + 2) ^ K := by
  obtain ⟨Kp, hKp⟩ := cost_pointStabChainP hO
  obtain ⟨Ks, hKs⟩ := cost_isSubgroupGenP hO
  let C : ℕ := max Kp Ks + 2
  have hKpC : Kp ≤ C := by omega
  have hKsC : Ks ≤ C := by omega
  let K : ℕ := 3 * C + 2
  refine ⟨K, fun n pts os gGens m1Gens => ?_⟩
  set N := n + os.length + (os.map List.length).sum + gGens.length + m1Gens.length + 2
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hKp3C : Kp ≤ 3 * C := hKpC.trans (by omega)
  have hc_aux : ∀ (cands : List (List (Fin n))) (fallback : List (Fin n)),
      (∀ c ∈ cands, c.length ≤ (os.map List.length).sum) →
      (constructInvSelectOrbitAuxP n gGens m1Gens cands fallback).cost O ≤
        cands.length * (2 * C * N ^ (3 * C)) := by
    intro cands
    induction cands with
    | nil => intro _ _; simp [constructInvSelectOrbitAuxP]
    | cons c tl ih =>
      intro fallback hc_len
      simp only [constructInvSelectOrbitAuxP, Prog.cost_bind, List.length_cons]
      rw [Nat.succ_mul]
      have hc0 := hc_len c List.mem_cons_self
      have h1 : (pointStabChainP n gGens c).cost O ≤ C * N ^ (3 * C) := by
        have ha : n + gGens.length + c.length + 2 ≤ N := by dsimp only [N]; omega
        exact (hKp n gGens c).trans (Nat.mul_le_mul hKpC
          ((Nat.pow_le_pow_left ha Kp).trans (Nat.pow_le_pow_right hN1 hKp3C)))
      set k_o := (pointStabChainP n gGens c).run O
      have hk_len : k_o.length ≤ n * n := (pointStabChainP_spec O n gGens c).2
      have h2 : (isSubgroupGenP n k_o m1Gens).cost O ≤ C * N ^ (3 * C) := by
        have hnN : n ≤ N := by dsimp only [N]; omega
        have hnn : k_o.length ≤ N ^ 2 :=
          hk_len.trans ((Nat.mul_le_mul hnN hnN).trans_eq (sq N).symm)
        have hN_N2 : N ≤ N ^ 2 := Nat.le_self_pow (by omega) N
        have hmN : n + m1Gens.length + 2 ≤ N := by dsimp only [N]; omega
        have ha : n + k_o.length + m1Gens.length + 2 ≤ 2 * N ^ 2 := by omega
        have h23 : 2 * N ^ 2 ≤ N ^ 3 := by
          calc 2 * N ^ 2 ≤ N * N ^ 2 := Nat.mul_le_mul_right _ hN2
            _ = N ^ 3 := (pow_succ' N 2).symm
        have ha' : n + k_o.length + m1Gens.length + 2 ≤ N ^ 3 := ha.trans h23
        have hp : (n + k_o.length + m1Gens.length + 2) ^ Ks ≤ N ^ (3 * C) :=
          (Nat.pow_le_pow_left ha' Ks).trans (by
            rw [← pow_mul]
            exact Nat.pow_le_pow_right hN1 (Nat.mul_le_mul_left 3 hKsC))
        exact (hKs n k_o m1Gens).trans (Nat.mul_le_mul hKsC hp)
      have h3 : (if (isSubgroupGenP n k_o m1Gens).run O = true then pure c
          else constructInvSelectOrbitAuxP n gGens m1Gens tl fallback).cost O ≤
          tl.length * (2 * C * N ^ (3 * C)) := by
        split_ifs
        · simp
        · exact ih fallback fun w hw => hc_len w (List.mem_cons_of_mem _ hw)
      calc (pointStabChainP n gGens c).cost O + ((isSubgroupGenP n k_o m1Gens).cost O +
            (if (isSubgroupGenP n k_o m1Gens).run O = true then pure c
              else constructInvSelectOrbitAuxP n gGens m1Gens tl fallback).cost O)
          ≤ C * N ^ (3 * C) + (C * N ^ (3 * C) + tl.length * (2 * C * N ^ (3 * C))) :=
            Nat.add_le_add h1 (Nat.add_le_add h2 h3)
        _ = tl.length * (2 * C * N ^ (3 * C)) + 2 * C * N ^ (3 * C) := by
            generalize (N ^ (3 * C)) = P3; ring
  dsimp only [constructInvSelectOrbitP]
  have hmap_len : ∀ c ∈ os.map (fun o => o.map fun i => pts[i]), c.length ≤ (os.map List.length).sum := by
    intro c hc
    obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hc
    rw [List.length_map]
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ho)
  have hle := hc_aux (os.map fun o => o.map fun i => pts[i]) pts hmap_len
  rw [List.length_map] at hle
  have hos_N : os.length ≤ N := by dsimp only [N]; omega
  calc (constructInvSelectOrbitAuxP n gGens m1Gens (os.map fun o => o.map fun i => pts[i]) pts).cost O
      ≤ os.length * (2 * C * N ^ (3 * C)) := hle
    _ ≤ N * (2 * C * N ^ (3 * C)) := Nat.mul_le_mul_right _ hos_N
    _ = 2 * C * N ^ (3 * C + 1) := by
        rw [pow_succ' N (3 * C)]
        generalize (N ^ (3 * C)) = P3; ring
    _ ≤ K * N ^ K := Nat.mul_le_mul (by dsimp only [K]; omega)
        (Nat.pow_le_pow_right hN1 (by dsimp only [K]; omega))

end Step1Programs

end GaloisGroups.E2E.Primitive

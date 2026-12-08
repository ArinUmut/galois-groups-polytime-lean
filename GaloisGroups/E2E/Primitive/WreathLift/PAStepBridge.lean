import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupLift
import GaloisGroups.E2E.Primitive.WreathLift.Case2FiberAlignBase

/-!
# PA step bridge: `PACase2LiftHyp` implies `Case2CoreHyp` (`PAStepBridge`)

For `baseGens = []`, the structural Case-2 hypothesis `PACase2LiftHyp` of `SetupLift` supplies
every field of the abstract hypothesis `Case2CoreHyp` (`Case2FiberAlignBase`), for the coordinate
SLPs of the tower `CoordTowerData` (`coordTopSLP`, `coordFiberSLP`) and the aligned Galois group
`(GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)`.

Main result: `pa_case2CoreHyp`.

Auxiliary results:
* `paAlignPre`, `paAlignPost`: explicit preimages under `cand.wrToPerm` of the aligned
  homomorphism (`wrToPerm_paAlignPre`, `paAligned_paAlignPost`).
* `paCompGroup_eq`: the stabilizer component of the aligned Galois group is `paAlignedCompGroup`.
* `aeval_slpVal_relabel`: a Galois element carries a root of a rational polynomial to a root.

The budget component `1 ≤ baseCap` is not a hypothesis: it follows from `PACase2LiftHyp` when
`baseGens = []`. The cost bound `baseCap ^ l ≤ (f.natDegree + 2) ^ 12` is not a field of
`Case2CoreHyp` and is not used.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

open Polynomial Equiv MulAction Finset
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.CartProdCore

noncomputable section Proofs

/-! ### 1. Explicit preimages of `paAlignedWrHom` -/

/-- Preimage of `g` under the aligned action: `cand.wrToPerm (paAlignPre cand coordAlign g)` equals
`paAlignedWrHom cand coordAlign g`. The left component at `c` is `(coordAlign c)⁻¹ * g.left c *
coordAlign (g.right⁻¹ c)`. -/
def paAlignPre {n : ℕ} (cand : CartProdCand n) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (g : Wr cand.m cand.l) : Wr cand.m cand.l :=
  ⟨fun c => (coordAlign c).symm * g.left c * coordAlign (g.right⁻¹ c), g.right⟩

/-- Inverse of `paAlignPre`: `paAlignedWrHom cand coordAlign (paAlignPost cand coordAlign v) =
cand.wrToPerm v`. -/
def paAlignPost {n : ℕ} (cand : CartProdCand n) (coordAlign : Fin cand.l → Perm (Fin cand.m))
    (v : Wr cand.m cand.l) : Wr cand.m cand.l :=
  ⟨fun c => coordAlign c * v.left c * (coordAlign (v.right⁻¹ c)).symm, v.right⟩

/-- Coordinate form of `paAlignedWrHom` (the argument of the private
`SetupLift.paAlignedWrHom_coord`). -/
theorem paAligned_coord {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (g : Wr cand.m cand.l) (u : Fin n)
    (i : Fin cand.l) :
    cand.coordVecEquiv (paAlignedWrHom cand coordAlign g u) i =
      (coordAlign i).symm
        (g.left i (coordAlign (g.right⁻¹ i) (cand.coordVecEquiv u (g.right⁻¹ i)))) := by
  change cand.coordVecEquiv ((cand.coordVecEquiv.trans (Equiv.piCongrRight coordAlign)).symm
    (vecHom cand.m cand.l g ((cand.coordVecEquiv.trans (Equiv.piCongrRight coordAlign)) u))) i = _
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]; rfl

theorem coordVecEquiv_wrToPerm {n : ℕ} (cand : CartProdCand n) (w : Wr cand.m cand.l) (u : Fin n)
    (i : Fin cand.l) :
    cand.coordVecEquiv (cand.wrToPerm w u) i = w.left i (cand.coordVecEquiv u (w.right⁻¹ i)) :=
  cand.coord_wrToPerm w u i

theorem wrToPerm_paAlignPre {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (g : Wr cand.m cand.l) :
    cand.wrToPerm (paAlignPre cand coordAlign g) = paAlignedWrHom cand coordAlign g := by
  refine Equiv.ext fun u => cand.coordVecEquiv.injective (funext fun i => ?_)
  rw [coordVecEquiv_wrToPerm, paAligned_coord]
  rfl

theorem paAligned_paAlignPost {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (v : Wr cand.m cand.l) :
    paAlignedWrHom cand coordAlign (paAlignPost cand coordAlign v) = cand.wrToPerm v := by
  refine Equiv.ext fun u => cand.coordVecEquiv.injective (funext fun i => ?_)
  rw [paAligned_coord, coordVecEquiv_wrToPerm]
  simp only [paAlignPost, Equiv.Perm.mul_apply, Equiv.symm_apply_apply]

theorem paAlignPre_left_right {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (g : Wr cand.m cand.l) (c : Fin cand.l)
    (j : Fin cand.m) :
    (paAlignPre cand coordAlign g).left (g.right c) ((coordAlign c).symm j) =
      (coordAlign (g.right c)).symm (g.left (g.right c) j) := by
  have hinv : g.right⁻¹ (g.right c) = c := by
    show (g.right⁻¹ * g.right) c = c
    rw [inv_mul_cancel]; rfl
  simp only [paAlignPre, Equiv.Perm.mul_apply, hinv, Equiv.apply_symm_apply]

theorem paAlignPost_left_right {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (v : Wr cand.m cand.l) (c : Fin cand.l)
    (j : Fin cand.m) :
    (coordAlign (v.right c)).symm ((paAlignPost cand coordAlign v).left (v.right c) j) =
      v.left (v.right c) ((coordAlign c).symm j) := by
  have hinv : v.right⁻¹ (v.right c) = c := by
    show (v.right⁻¹ * v.right) c = c
    rw [inv_mul_cancel]; rfl
  simp only [paAlignPost, Equiv.Perm.mul_apply, hinv, Equiv.symm_apply_apply]

theorem paAlignPre_left_fix {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (g : Wr cand.m cand.l) (c : Fin cand.l)
    (hc : g.right c = c) :
    (paAlignPre cand coordAlign g).left c = (coordAlign c).symm * g.left c * coordAlign c := by
  have hinv : g.right⁻¹ c = c := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact hc.symm
  simp only [paAlignPre, hinv]

theorem paAlignPost_left_fix {n : ℕ} (cand : CartProdCand n)
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (v : Wr cand.m cand.l) (c : Fin cand.l)
    (hc : v.right c = c) :
    (paAlignPost cand coordAlign v).left c = coordAlign c * v.left c * (coordAlign c).symm := by
  have hinv : v.right⁻¹ c = c := by
    rw [Equiv.Perm.inv_eq_iff_eq]; exact hc.symm
  simp only [paAlignPost, hinv]

/-! ### 2. Component groups and Galois conjugation -/

/-- The stabilizer component of the aligned Galois group is `paAlignedCompGroup`. -/
theorem paCompGroup_eq {f : ℤ[X]} (ℓ : Labelling f) {cand : CartProdCand f.natDegree}
    (coordAlign : Fin cand.l → Perm (Fin cand.m)) (c : Fin cand.l) :
    (((GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)).subgroupOf (Wr.stabCoord c)).map
        (Wr.compAt c) = paAlignedCompGroup cand (GalLab f ℓ) coordAlign c := by
  ext σ
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : paAlignedWrHom cand coordAlign x.1 ∈ GalLab f ℓ :=
      Subgroup.mem_comap.1 (Subgroup.mem_subgroupOf.1 hx)
    have hxc : x.1.right c = c := x.2
    unfold paAlignedCompGroup
    refine Subgroup.mem_map.2 ⟨(paAlignPre cand coordAlign x.1).left c, ?_, ?_⟩
    · rw [mem_coordCompGroup]
      exact ⟨paAlignPre cand coordAlign x.1, by rw [wrToPerm_paAlignPre]; exact hx', hxc, rfl⟩
    · show Equiv.permCongr (coordAlign c) ((paAlignPre cand coordAlign x.1).left c) = x.1.left c
      rw [paAlignPre_left_fix cand coordAlign x.1 c hxc]
      ext y
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]
  · intro hσ
    unfold paAlignedCompGroup at hσ
    obtain ⟨τ, hτ, hτσ⟩ := Subgroup.mem_map.1 hσ
    rw [mem_coordCompGroup] at hτ
    obtain ⟨w, hwG, hwc, rfl⟩ := hτ
    refine Subgroup.mem_map.2 ⟨⟨paAlignPost cand coordAlign w, hwc⟩, ?_, ?_⟩
    · refine Subgroup.mem_subgroupOf.2 (Subgroup.mem_comap.2 ?_)
      show paAlignedWrHom cand coordAlign (paAlignPost cand coordAlign w) ∈ GalLab f ℓ
      rw [paAligned_paAlignPost]; exact hwG
    · rw [← hτσ]
      show (paAlignPost cand coordAlign w).left c = Equiv.permCongr (coordAlign c) (w.left c)
      rw [paAlignPost_left_fix cand coordAlign w c hwc]
      ext y
      simp [Equiv.permCongr_apply, Equiv.Perm.mul_apply]

/-- Coordinate form of the Galois action on the roots: `Gal` moves the roots of a polynomial
over `ℚ` to roots of the same polynomial. -/
theorem coe_aeval_rootField {f : ℤ[X]} (y : rootField (fQ f) ℂ) (q : ℚ[X]) :
    aeval (y : ℂ) q = ((aeval y q : rootField (fQ f) ℂ) : ℂ) :=
  Polynomial.aeval_algHom_apply (IntermediateField.val (rootField (fQ f) ℂ)) y q

theorem aeval_eq_zero_of_coe {f : ℤ[X]} (q : ℚ[X]) (y : rootField (fQ f) ℂ)
    (hy : aeval (y : ℂ) q = 0) : aeval y q = 0 :=
  Subtype.val_injective ((coe_aeval_rootField y q).symm.trans (hy.trans rfl))

/-- A Galois element `φ` of the field of roots carries a root `slpVal ℓ P` of `q` to the root
`slpVal ℓ (P.relabel π)`, so the latter is a root of `q`. -/
theorem aeval_slpVal_relabel {f : ℤ[X]} (ℓ : Labelling f) {π : Perm (Fin f.natDegree)}
    (φ : rootField (fQ f) ℂ ≃ₐ[ℚ] rootField (fQ f) ℂ)
    (hφ : ∀ i : Fin f.natDegree,
      (φ ⟨(ℓ i : ℂ), mem_rootField (fQ f) ℂ (ℓ i).2⟩ : ℂ) = ℓ (π i))
    (q : ℚ[X]) (P : SLP f.natDegree) (hP : aeval (slpVal ℓ P) q = 0) :
    aeval (slpVal ℓ (P.relabel π)) q = 0 := by
  have hx : aeval (⟨slpVal ℓ P, slpVal_mem_rootField ℓ P⟩ : rootField (fQ f) ℂ) q = 0 :=
    aeval_eq_zero_of_coe q _ hP
  have hA : aeval (φ ⟨slpVal ℓ P, slpVal_mem_rootField ℓ P⟩) q = 0 := by
    have h1 := Polynomial.aeval_algHom_apply
      (φ : rootField (fQ f) ℂ →ₐ[ℚ] rootField (fQ f) ℂ) ⟨slpVal ℓ P, slpVal_mem_rootField ℓ P⟩ q
    rw [hx, map_zero] at h1
    exact h1
  have hy : aeval ((φ ⟨slpVal ℓ P, slpVal_mem_rootField ℓ P⟩ : rootField (fQ f) ℂ) : ℂ) q = 0 :=
    (coe_aeval_rootField _ q).trans ((congrArg (fun z : rootField (fQ f) ℂ => (z : ℂ)) hA).trans rfl)
  rw [← aut_apply_slpVal ℓ (π := π) φ hφ P]
  exact hy

/-- A list of elements of `Fin k` without repetition that contains every element has length `k`. -/
theorem length_eq_of_nodup_mem {k : ℕ} {L : List (Fin k)} (hnd : L.Nodup) (hmem : ∀ x, x ∈ L) :
    L.length = k := by
  have h1 : L.toFinset = Finset.univ := by
    ext x; simp [hmem x]
  have h2 := List.toFinset_card_of_nodup hnd
  rw [h1, Finset.card_univ, Fintype.card_fin] at h2
  exact h2.symm

/-! ### 3. The bridge -/

/-- **Bridge `PACase2LiftHyp` → `Case2CoreHyp`.** For `baseGens = []`, the tower coordinate SLPs
and the aligned Galois group satisfy the abstract Case-2 hypothesis with the same `baseCap`. -/
theorem pa_case2CoreHyp {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    {cand : CartProdCand f.natDegree} {td : CoordTowerData f.natDegree cand}
    {coordAlign : Fin cand.l → Perm (Fin cand.m)} {topGens : List (Perm (Fin cand.l))}
    {baseGens : List (Perm (Fin cand.m))} {baseCap : ℕ}
    (h : PACase2LiftHyp a ℓ td coordAlign topGens baseGens baseCap) (hB : baseGens = []) :
    Case2CoreHyp a ℓ (fun c => coordTopSLP cand td.c₀ td.c₁ c)
      (fun c j => coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)) td.baseNF topGens baseCap
      ((GalLab f ℓ).comap (paAlignedWrHom cand coordAlign)) := by
  subst hB
  obtain ⟨hg, hprim, hle, hspec, htop, -, hcoord⟩ := h
  haveI : Fact (((fQ f).map (algebraMap ℚ ℂ)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hprimL : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) :=
    (isPrimitiveGal_iff ℓ).1 hprim
  have htrans := pa_top_pretransitive_of_prim hprimL hle
  have hl0 : 0 < cand.l := by have := cand.hl; omega
  have hm0 : 0 < cand.m := by have := cand.hm; omega
  -- Every `c` reaches every `c'` through an element of the top group.
  have hwit : ∀ c c' : Fin cand.l, ∃ w ∈ (GalLab f ℓ).comap cand.wrToPerm, w.right c = c' := by
    intro c c'
    obtain ⟨g, hg'⟩ := MulAction.exists_smul_eq
      (((GalLab f ℓ).comap cand.wrToPerm).map SemidirectProduct.rightHom) c c'
    obtain ⟨w, hw, hwg⟩ := Subgroup.mem_map.1 g.2
    refine ⟨w, hw, ?_⟩
    have h1 : w.right = (g : Perm (Fin cand.l)) := hwg
    rw [h1]
    exact hg'
  -- Fields of the coordinate tower used below.
  have hcs : ∀ c : Fin cand.l, (td.baseNF c).Valid ∧ (td.baseNF c).μ = td.coordMinPoly c ∧
      (td.baseNF c).gen = slpVal ℓ (coordTopSLP cand td.c₀ td.c₁ c) ∧
      (td.coordMinPoly c).Monic ∧ (td.coordOrbit c).Nodup ∧
      (td.coordOrbit c).length = (td.coordMinPoly c).natDegree ∧
      (∀ c' : Fin cand.l, c' ∈ td.coordOrbit c ↔
        ∃ w ∈ (GalLab f ℓ).comap cand.wrToPerm, w.right c = c') := by
    intro c
    obtain ⟨hmon, -, -, -, hnd, hlen, horb, hval, hμ, hgen, -⟩ := hspec.coord_spec c
    exact ⟨hval, hμ, hgen, hmon, hnd, hlen, horb⟩
  have hcoordinj : ∀ c : Fin cand.l,
      Function.Injective fun j : Fin cand.m => slpVal ℓ (coordFiberSLP cand td.c₀ c ((coordAlign c).symm j)) := by
    intro c j₁ j₂ hj
    have h2 : ((c, (coordAlign c).symm j₁) : Fin cand.l × Fin cand.m) =
        (c, (coordAlign c).symm j₂) := hspec.theta_inj hj
    exact (coordAlign c).symm.injective (congrArg Prod.snd h2)
  have hdeg : ∀ c : Fin cand.l, (td.baseNF c).μ.natDegree = cand.l := by
    intro c
    obtain ⟨-, hμ, -, -, hnd, hlen, horb⟩ := hcs c
    have hall : ∀ x : Fin cand.l, x ∈ td.coordOrbit c := fun x => (horb x).2 (hwit c x)
    have h1 : (td.coordOrbit c).toFinset = Finset.univ := by
      ext x; simp [hall x]
    have h2 := List.toFinset_card_of_nodup hnd
    rw [h1, Finset.card_univ, Fintype.card_fin] at h2
    rw [hμ, ← hlen]
    exact h2.symm
  have hroots : ∀ c c' : Fin cand.l,
      slpVal ℓ (coordTopSLP cand td.c₀ td.c₁ c') ∈ (fQ (td.baseNF c).μ).rootSet ℂ := by
    intro c c'
    obtain ⟨hval, hμ, hgen, hmon, -, -, -⟩ := hcs c
    have hμ0 : fQ (td.coordMinPoly c) ≠ 0 := (hmon.map _).ne_zero
    have hη : aeval (slpVal ℓ (coordTopSLP cand td.c₀ td.c₁ c)) (fQ (td.coordMinPoly c)) = 0 := by
      have h0 := (td.baseNF c).gen_isRoot hval
      rw [hgen, hμ] at h0
      exact (mem_rootSet_of_ne hμ0).1 h0
    obtain ⟨w, hw, hwc⟩ := hwit c c'
    have hπ : cand.wrToPerm w ∈ galPermGroup (fQ f) ℂ ℓ := Subgroup.mem_comap.1 hw
    obtain ⟨φ, hφ⟩ := (mem_galPermGroup_iff_adjoin (fQ f) ℂ ℓ (cand.wrToPerm w)).1 hπ
    have hconj := aeval_slpVal_relabel ℓ (π := cand.wrToPerm w) φ hφ (fQ (td.coordMinPoly c))
      (coordTopSLP cand td.c₀ td.c₁ c) hη
    rw [slpVal_relabel_coordTopSLP, hwc] at hconj
    rw [hμ]
    exact (mem_rootSet_of_ne hμ0).2 hconj
  -- The component group at `0` has at most `baseCap` elements, and `baseCap ≥ 1`.
  have hbot : genGroup ([] : List (Perm (Fin cand.m))) = ⊥ := by simp [genGroup]
  have hbound := (hcoord ⟨0, hl0⟩).2.2
  rw [hbot, Subgroup.card_bot, mul_one] at hbound
  have hpos : 0 < Nat.card (paAlignedCompGroup cand (GalLab f ℓ) coordAlign ⟨0, hl0⟩) :=
    Nat.card_pos_iff.2 ⟨inferInstance, inferInstance⟩
  have hcap : 1 ≤ baseCap := by omega
  refine
    { hg := hg
      hl := hl0
      hm := hm0
      hcap := hcap
      htop_inj := hspec.eta_inj
      hcoord_inj := hcoordinj
      hbase_valid := fun c => (hcs c).1
      hbase_gen := fun c => (hcs c).2.2.1
      hbase_deg := hdeg
      hbase_roots := hroots
      hG_top := htop.symm
      hG_card := by rw [paCompGroup_eq]; exact hbound
      hG_forw := ?_
      hG_back := ?_ }
  · intro w hw
    have hπ : cand.wrToPerm (paAlignPre cand coordAlign w) ∈ GalLab f ℓ := by
      rw [wrToPerm_paAlignPre]; exact Subgroup.mem_comap.1 hw
    refine ⟨cand.wrToPerm (paAlignPre cand coordAlign w), hπ, fun c => ?_, fun c j => ?_⟩
    · exact slpVal_relabel_coordTopSLP ℓ cand td.c₀ td.c₁ (paAlignPre cand coordAlign w) c
    · have hy : (paAlignPre cand coordAlign w).left (w.right c) ((coordAlign c).symm j) =
          (coordAlign (w.right c)).symm (w.left (w.right c) j) :=
        paAlignPre_left_right cand coordAlign w c j
      exact (slpVal_relabel_coordFiberSLP ℓ cand td.c₀ (paAlignPre cand coordAlign w) c
        ((coordAlign c).symm j)).trans
        (congrArg (fun y => slpVal ℓ (coordFiberSLP cand td.c₀ (w.right c) y)) hy)
  · intro π hπ
    obtain ⟨v, rfl⟩ : ∃ v : Wr cand.m cand.l, cand.wrToPerm v = π :=
      ⟨wrOfMem hle hπ, wrToPerm_wrOfMem hle hπ⟩
    refine ⟨paAlignPost cand coordAlign v, ?_, fun c => ?_, fun c j => ?_⟩
    · show paAlignedWrHom cand coordAlign (paAlignPost cand coordAlign v) ∈ GalLab f ℓ
      rw [paAligned_paAlignPost]; exact hπ
    · exact slpVal_relabel_coordTopSLP ℓ cand td.c₀ td.c₁ v c
    · exact (slpVal_relabel_coordFiberSLP ℓ cand td.c₀ v c ((coordAlign c).symm j)).trans
        (congrArg (fun y => slpVal ℓ (coordFiberSLP cand td.c₀ (v.right c) y))
          (paAlignPost_left_right cand coordAlign v c j).symm)

end Proofs

end GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

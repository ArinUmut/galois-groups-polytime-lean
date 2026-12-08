import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.CameronStructBridge
import GaloisGroups.E2E.Primitive.PhaseB_PA_Classical.SetupLift
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebraBase
import GaloisGroups.E2E.CameronGalois.Main
import GaloisGroups.E2E.CameronGalois.StructProg
import GaloisGroups.E2E.CameronGalois.StructSound
import GaloisGroups.E2E.CameronGalois.StructComplete
import GaloisGroups.E2E.CameronGalois.StructCost
import GaloisGroups.E2E.CameronGalois.BranchProg
import GaloisGroups.E2E.CameronGalois.BranchComplete
import GaloisGroups.E2E.CameronGalois.BranchCost
import GaloisGroups.E2E.CameronGalois.OutGens
import GaloisGroups.E2E.CameronGalois.TopGalois
import GaloisGroups.E2E.CameronGalois.Certificate
import GaloisGroups.E2E.CameronGalois.Certificate2
import GaloisGroups.E2E.CameronGalois.Bridge
import GaloisGroups.E2E.CameronGalois.CostUtil

/-!
# Polynomial-Time Cameron `PA` Branch (`CameronPolyLift`)

Replaces the two super-polynomial Landau calls in `CameronGalois.structProg`:
1. `progL Hη bη S.r.factorial` (for `CondC`): skipped completely when `2 ≤ S.r` via
   `PrimitiveLiterature.bpsSocleInBase` + `Cameron.CondC`, and replaced by `Core.landauLabP H b 1`
   when `S.r ≤ 1`.
2. `progL U bU (2^S.r * S.r.factorial)`: replaced by `Core.landauLabP U bU 2` when `S.r ≤ 1`,
   and by `ops.c2TopGalP stage nf U bU (2 * S.r)` (`PAWreathLiftOps`) when `2 ≤ S.r`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv Polynomial GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

section SectionLift

private lemma units_int_sq_one (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

/-- Check whether `B₁ : List (Fin (r * 2))` contains exactly one point over each coordinate `c : Fin r`. -/
def validSectionB1 (r : ℕ) (B₁ : List (Fin (r * 2))) : Bool :=
  (List.finRange r).all fun c =>
    (B₁.filter fun j => (uEnum r j).1 == c).length == 1

/-- Sign `ε ∈ ℤˣ` selected over coordinate `c` by a section `B₁`. -/
def sectionSign (r : ℕ) (B₁ : List (Fin (r * 2))) (c : Fin r) : ℤˣ :=
  match B₁.find? fun j => (uEnum r j).1 == c with
  | some j => (uEnum r j).2
  | none => 1

/-- Lift `τ : Perm (Fin r)` to `Perm (Fin (r * 2))` preserving the sign section `B₁`. -/
def liftSectionHom (r : ℕ) (B₁ : List (Fin (r * 2))) :
    Perm (Fin r) →* Perm (Fin (r * 2)) where
  toFun τ :=
    Equiv.permCongr (uEnum r).symm
      { toFun := fun p => (τ p.1, p.2 * sectionSign r B₁ p.1 * sectionSign r B₁ (τ p.1))
        invFun := fun p => (τ.symm p.1, p.2 * sectionSign r B₁ (τ.symm p.1) * sectionSign r B₁ p.1)
        left_inv := fun ⟨c, ε⟩ => Prod.ext (τ.symm_apply_apply c) (by
          dsimp only; rw [τ.symm_apply_apply]
          rcases Int.units_eq_one_or ε with rfl | rfl <;>
            rcases Int.units_eq_one_or (sectionSign r B₁ c) with h1 | h1 <;>
            rcases Int.units_eq_one_or (sectionSign r B₁ (τ c)) with h2 | h2 <;>
            · rw [h1, h2]; decide)
        right_inv := fun ⟨c, ε⟩ => Prod.ext (τ.apply_symm_apply c) (by
          dsimp only; rw [τ.apply_symm_apply]
          rcases Int.units_eq_one_or ε with rfl | rfl <;>
            rcases Int.units_eq_one_or (sectionSign r B₁ (τ.symm c)) with h1 | h1 <;>
            rcases Int.units_eq_one_or (sectionSign r B₁ c) with h2 | h2 <;>
            · rw [h1, h2]; decide) }
  map_one' := Equiv.ext fun i => (uEnum r).injective <| by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
      Perm.coe_one, id_eq, mul_assoc, units_int_sq_one, mul_one]
  map_mul' τ₁ τ₂ := Equiv.ext fun i => (uEnum r).injective <| by
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.coe_fn_mk,
      Perm.coe_mul, Function.comp_apply]
    refine Prod.ext rfl ?_
    dsimp only
    rw [mul_assoc ((uEnum r i).2 * sectionSign r B₁ (uEnum r i).1)
      (sectionSign r B₁ (τ₂ (uEnum r i).1)) (sectionSign r B₁ (τ₂ (uEnum r i).1)),
      units_int_sq_one, mul_one]

/-- Computable lift of `gη : List (Perm (Fin dη))` to `List (Perm (Fin dU))` along `B₁`. -/
def liftSectionList (r : ℕ) (B₁ : List (Fin (r * 2))) {dη dU : ℕ}
    (hη : dη = r) (hU : dU = r * 2) (gη : List (Perm (Fin dη))) :
    List (Perm (Fin dU)) :=
  gη.map fun τ => Equiv.permCongr (finCongr hU).symm
    (liftSectionHom r B₁ (Equiv.permCongr (finCongr hη) τ))

#assert_computable validSectionB1
#assert_computable sectionSign
#assert_computable liftSectionHom
#assert_computable liftSectionList

end SectionLift

section Programs

/-- Polynomial-time replacement for `CameronGalois.structProg` on a single `ProductStructure Γ`. -/
def structPolyProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (progT : TupProg) (progR : ResProg) (progL : LanProg)
    {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (a : List (ℚ × ℚ)) : GProg (Option (List (Perm (Fin f.natDegree)))) :=
  optBind (firstSomeM (fun c₀ => tagSome c₀ (progR f a (S.r * S.m) (thetaSLP S c₀)))
    (List.range (2 * f.natDegree * (S.r * S.m).choose 2 + 2))) fun ⟨c₀, H, b⟩ =>
  optBind (firstSomeM (fun c₁ => tagSome c₁ (progR f a S.r (etaSLP S c₀ c₁)))
    (List.range (2 * S.m * S.r.choose 2 + 2))) fun ⟨c₁, Hη, bη⟩ =>
  askFactorQ H >>= fun fH =>
  askFactorQ Hη >>= fun fHη =>
  progT H b (tA S.m) >>= fun T =>
  progT H b 5 >>= fun T5 =>
  if fH.length = 1 ∧ fHη.length = 1 ∧
      TestA S H (tA S.m) T ∧ TestB S H T5 then
    if S.r ≤ 1 then
      progL H b 1 >>= fun oC =>
      match oC with
      | none =>
        optBind (firstSomeM (fun l : ℕ => progR f a (S.r * 2) (uSLP S c₀ c₁ l))
          (List.range ((2 * S.r) ^ 2 + 1))) fun ⟨U, bU⟩ =>
        optBind (progL U bU 2) fun gU => pure (some (outGens S U gU))
      | some _ => pure none
    else
      optBind (firstSomeM (fun l : ℕ => progR f a (S.r * 2) (uSLP S c₀ c₁ l))
        (List.range ((2 * S.r) ^ 2 + 1))) fun ⟨U, bU⟩ =>
      askFactorQ U >>= fun fU =>
      if hguard : U.natDegree = S.r * 2 ∧ 2 ^ S.r ≤ f.natDegree then
        if fU.length = 1 then
          optBind (ops.c2TopGalP stage nf U bU (2 * S.r)) fun gU =>
            pure (some (outGens S U gU))
        else if hη : Hη.natDegree = S.r then
          CartProdCore.resFactorWithOrbitsP U bU (S.r * 2) >>= fun resU =>
          match resU.head? with
          | none => pure none
          | some ⟨_, B₁⟩ => do
            stepsLinP (S.r * (B₁.length + 1) + 1)
            if validSectionB1 S.r B₁ then
              optBind (ops.singleExpGalP stage nf Hη bη S.r) fun gη =>
                pure (some (outGens S U (liftSectionList S.r B₁ hη hguard.1 gη)))
            else pure none
        else pure none
      else pure none
  else pure none

#assert_computable structPolyProgWith

/-- Polynomial-time replacement for `CameronGalois.cameronProg`, searching candidate structures
over orbital graphs and calling `structPolyProgWith`. -/
def cameronPolyProgWith (ops : PAWreathLiftOps) (stage : RootStageProg) (nf : NFSubProg)
    (progT : TupProg) (progR : ResProg) (progL : LanProg) : BranchProg := fun f a => do
  let O2 ← progT f a 2
  let L ← structList O2
  let candidates := sortByR L
  firstSomeM (fun S => structPolyProgWith ops stage nf progT progR progL S.2 a) candidates

#assert_computable cameronPolyProgWith

end Programs

section CondCBypass

/-- When `2 ≤ S.r`, any primitive Galois group preserving `Γ` automatically satisfies
`CondC (S.pull (GalLab f ℓ))` via `PrimitiveLiterature.bpsSocleInBase` on a minimal normal
subgroup of `GalLab f ℓ`. -/
theorem condC_of_prim_two_le_r (hPrimLit : PrimitiveLiterature) (hIM : ImrichMillerPower)
    {f : ℤ[X]} {ℓ : Labelling f} {Γ : SimpleGraph (Fin f.natDegree)}
    (S : ProductStructure Γ) (hinj : Function.Injective S.toPerm)
    (hle : GalLab f ℓ ≤ S.toPerm.range)
    (hprim : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    (hG : ∀ g ∈ GalLab f ℓ, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω')
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (hr2 : 2 ≤ S.r) :
    CondC (S.pull (GalLab f ℓ)) := by
  classical
  let Δ := {A : Finset (Fin S.m) // A.card = S.k}
  have hSk1 : S.k + 1 ≤ S.m := by omega
  let A₀ : Δ := ⟨(Finset.univ : Finset (Fin S.k)).map
    ⟨fun (i : Fin S.k) => (⟨i.1, by omega⟩ : Fin S.m), fun _ _ h => Fin.ext (Fin.mk.inj h)⟩, by simp⟩
  let A₁ : Δ := ⟨(Finset.univ : Finset (Fin S.k)).map
    ⟨fun (i : Fin S.k) => (⟨i.1 + 1, by omega⟩ : Fin S.m), fun _ _ h => Fin.ext (by have := Fin.mk.inj h; omega)⟩, by simp⟩
  have hA01 : A₀ ≠ A₁ := fun heq => by
    have hx0 : (⟨0, by omega⟩ : Fin S.m) ∈ A₀.1 := by
      simp only [A₀, Finset.mem_map]
      exact ⟨⟨0, hk⟩, Finset.mem_univ _, rfl⟩
    rw [heq] at hx0
    simp only [A₁, Finset.mem_map, Finset.mem_univ, true_and] at hx0
    obtain ⟨i, hi⟩ := hx0
    have := congrArg Fin.val hi; simp at this
  have hΔ2 : 2 ≤ Fintype.card Δ := by
    have := Fintype.one_lt_card_iff.2 ⟨A₀, A₁, hA01⟩
    omega
  let e : Fin f.natDegree ≃ (Fin S.r → Δ) := S.ι.toEquiv
  let G' : Subgroup (Perm (Fin S.r → Δ)) := (GalLab f ℓ).map (permCongrHom e).toMonoidHom
  have hG'_top : G' ≤ productGroup (⊤ : Subgroup (Perm Δ)) S.r := by
    rintro _ ⟨g, hgG, rfl⟩
    let φ : Γ ≃g Γ := ⟨g, fun {u v} => hG g hgG u v⟩
    obtain ⟨π, σ, hφ⟩ := S.aut_eq_wreath (imrichMiller_of_E2E hIM) hk hm φ
    let τ : Perm (Fin S.r) := π⁻¹
    let σΔ : Fin S.r → Perm Δ := fun c =>
      { toFun := fun A => ⟨A.1.map (σ (τ c)).toEmbedding, by simp [A.2]⟩
        invFun := fun A => ⟨A.1.map (σ (τ c))⁻¹.toEmbedding, by simp [A.2]⟩
        left_inv := fun A => Subtype.ext <| by
          ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            rw [show (σ (τ c))⁻¹ (σ (τ c) z) = z from (σ (τ c)).symm_apply_apply z]; exact hz
          · intro hx; exact ⟨σ (τ c) x, ⟨x, hx, rfl⟩, by rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩
        right_inv := fun A => Subtype.ext <| by
          ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            rw [show (σ (τ c)) ((σ (τ c))⁻¹ z) = z from (σ (τ c)).apply_symm_apply z]; exact hz
          · intro hx; exact ⟨(σ (τ c))⁻¹ x, ⟨x, hx, rfl⟩, by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩ }
    refine mem_productGroup.2 ⟨τ, σΔ, fun _ => trivial, fun z c => ?_⟩
    apply Subtype.ext
    have h1 := hφ (e.symm z) (τ c)
    change (S.ι (g (e.symm z)) (τ c)).1 = _ at h1
    change (e (g (e.symm z)) (τ c)).1 = (z c).1.map (σ (τ c)).toEmbedding
    have hact : (e (g (e.symm z)) (τ c)).1 = (S.ι (g (e.symm z)) (τ c)).1 := rfl
    rw [hact, h1, show π (τ c) = c by rw [show τ = π⁻¹ from rfl, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]]
    have hez : S.ι (e.symm z) c = z c := congrFun (e.apply_symm_apply z) c
    rw [hez]
  have hdeg2 : 2 ≤ f.natDegree := by
    have hcard : f.natDegree = Fintype.card Δ ^ S.r := by
      simpa [Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e
    calc 2 ≤ 2 ^ 2 := by norm_num
      _ ≤ Fintype.card Δ ^ S.r := (Nat.pow_le_pow_left hΔ2 2).trans (Nat.pow_le_pow_right (by omega) hr2)
      _ = f.natDegree := hcard.symm
  haveI : Nontrivial (Fin f.natDegree) := Fin.nontrivial_iff_two_le.2 hdeg2
  have hntG : Nontrivial (GalLab f ℓ) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (Fin f.natDegree)
    obtain ⟨g, hg⟩ := hprim.exists_smul_eq x y
    exact ⟨⟨1, g, fun h => hxy (by simpa [← h] using hg)⟩⟩
  obtain ⟨N₀, hN₀_min⟩ := exists_minimalNormal_of_nontrivial (G := GalLab f ℓ)
  have hN₀_tr : MulAction.IsPretransitive (N₀.map (GalLab f ℓ).subtype) (Fin f.natDegree) :=
    isPretransitive_of_minimalNormal hprim hN₀_min
  let φG : GalLab f ℓ ≃* G' := (permCongrHom e).subgroupMap (GalLab f ℓ)
  let N₀' : Subgroup G' := N₀.map φG.toMonoidHom
  have hN₀'_min : IsMinimalNormal N₀' := by
    refine ⟨hN₀_min.1.map φG.toMonoidHom φG.surjective, fun hbot => hN₀_min.2.1 ?_, fun M hM hMN => ?_⟩
    · exact eq_bot_iff.2 fun x hx => by
        have hx' : φG x ∈ N₀' := Subgroup.mem_map.2 ⟨x, hx, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hx'
        exact Subgroup.mem_bot.2 (φG.injective (by simpa using hx'))
    · let M' := M.comap φG.toMonoidHom
      have hM'_norm : M'.Normal := hM.comap φG.toMonoidHom
      have hM'_le : M' ≤ N₀ := fun x hx => by
        obtain ⟨y, hyN, hyx⟩ := Subgroup.mem_map.1 (hMN hx)
        exact (φG.injective hyx) ▸ hyN
      rcases hN₀_min.2.2 M' hM'_norm hM'_le with hbot | htop
      · left; exact eq_bot_iff.2 fun y hy => by
          obtain ⟨x, rfl⟩ := φG.surjective y
          have hx : x ∈ M' := hy
          rw [hbot, Subgroup.mem_bot] at hx
          simp [hx]
      · right; exact le_antisymm hMN fun y hy => by
          obtain ⟨x, hxN, rfl⟩ := Subgroup.mem_map.1 hy
          have hxM' : x ∈ M' := htop.symm ▸ hxN
          exact hxM'
  have hN₀'_tr : MulAction.IsPretransitive (N₀'.map G'.subtype) (Fin S.r → Δ) := by
    have hmap : N₀'.map G'.subtype = (N₀.map (GalLab f ℓ).subtype).map (permCongrHom e).toMonoidHom := by
      ext g; simp only [Subgroup.mem_map, Subgroup.coe_subtype]
      constructor
      · rintro ⟨⟨x, hxG⟩, hxN, rfl⟩
        obtain ⟨y, hyN, hyx⟩ := Subgroup.mem_map.1 hxN
        refine ⟨y.1, ⟨y, hyN, rfl⟩, ?_⟩
        have hy' : (φG y).1 = permCongrHom e y.1 := rfl
        exact hy'.symm.trans (congrArg Subtype.val hyx)
      · rintro ⟨x, ⟨⟨y, hyG⟩, hyN, rfl⟩, rfl⟩
        exact ⟨φG ⟨y, hyG⟩, Subgroup.mem_map.2 ⟨⟨y, hyG⟩, hyN, rfl⟩, rfl⟩
    rw [hmap]
    exact ⟨fun u v => by
      obtain ⟨⟨g, hg⟩, hguv⟩ := hN₀_tr.exists_smul_eq (e.symm u) (e.symm v)
      exact ⟨⟨permCongrHom e g, Subgroup.mem_map.2 ⟨g, hg, rfl⟩⟩, by
        change g (e.symm u) = e.symm v at hguv
        change e (g (e.symm u)) = v
        rw [hguv, e.apply_symm_apply]⟩⟩
  have hN₀'_base := hPrimLit.bpsSocleInBase Δ ⊤ S.r G' hΔ2 hr2 hG'_top N₀' hN₀'_min hN₀'_tr
  obtain ⟨⟨m₀, hm₀N⟩, hm₀1_sub⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hN₀_min.2.1
  have hm₀1 : m₀ ≠ 1 := fun h => hm₀1_sub (Subtype.ext h)
  have hm₀_mem : m₀.1 ∈ GalLab f ℓ := m₀.2
  obtain ⟨w, hw_eq⟩ := hle hm₀_mem
  have hw_pull : w ∈ S.pull (GalLab f ℓ) := by
    change S.toPerm w ∈ GalLab f ℓ
    rw [hw_eq]; exact hm₀_mem
  have hw_ne : w ≠ 1 := fun hw1 => hm₀1 (Subtype.ext (by rw [← hw_eq, hw1, map_one]; rfl))
  have hm₀_base : permCongrHom e (S.toPerm w) ∈ baseGroup (⊤ : Subgroup (Perm Δ)) S.r := by
    apply hN₀'_base
    refine Subgroup.mem_map.2 ⟨φG m₀, Subgroup.mem_map.2 ⟨m₀, hm₀N, rfl⟩, ?_⟩
    change permCongrHom e m₀.1 = permCongrHom e (S.toPerm w)
    rw [hw_eq]
  obtain ⟨σb, -, hσb⟩ := mem_baseGroup.1 hm₀_base
  have hw_right : w.right = 1 := by
    by_contra hne
    have hex : ∃ c₀ : Fin S.r, w.right c₀ ≠ c₀ := by
      by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
    obtain ⟨c₀, hc₀⟩ := hex
    let c₁ : Fin S.r := w.right c₀
    let x₀ : Fin S.m := ⟨0, by omega⟩
    let y₀ : Fin S.m := w.left c₁ x₀
    let ω₁ : Fin f.natDegree := e.symm (fun _ => A₀)
    let ω₂ : Fin f.natDegree := e.symm (Function.update (fun _ => A₀) c₀ A₁)
    have hω1_in : ω₁ ∈ S.Wf (c₀, x₀) := by
      rw [S.mem_Wf]
      change x₀ ∈ (e ω₁ c₀).1
      simp only [ω₁, Equiv.apply_symm_apply, A₀, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨⟨0, hk⟩, rfl⟩
    have hω2_out : ω₂ ∉ S.Wf (c₀, x₀) := by
      rw [S.mem_Wf]
      change ¬ x₀ ∈ (e ω₂ c₀).1
      simp only [ω₂, Equiv.apply_symm_apply, Function.update_self, A₁, Finset.mem_map,
        Finset.mem_univ, true_and, not_exists]
      intro i hi
      have := congrArg Fin.val hi; simp [x₀] at this
    have himg : (S.Wf (c₀, x₀)).image (S.toPerm w) = S.Wf (c₁, y₀) :=
      ProductStructure.image_toPerm_Wf S w (c₀, x₀)
    have h1 : S.toPerm w ω₁ ∈ S.Wf (c₁, y₀) := by
      rw [← himg]; exact Finset.mem_image_of_mem _ hω1_in
    have h2 : S.toPerm w ω₂ ∉ S.Wf (c₁, y₀) := by
      rw [← himg, Finset.mem_image]
      rintro ⟨u, hu, huw⟩
      exact hω2_out ((S.toPerm w).injective huw ▸ hu)
    have heq12 : e (S.toPerm w ω₁) c₁ = e (S.toPerm w ω₂) c₁ := by
      have hAct : ∀ ω, e (S.toPerm w ω) c₁ = σb c₁ (e ω c₁) := fun ω => by
        have h := congrFun (congrArg (fun f => f (e ω)) hσb) c₁
        change σb c₁ (e ω c₁) = e (S.toPerm w (e.symm (e ω))) c₁ at h
        rw [e.symm_apply_apply] at h
        exact h.symm
      rw [hAct ω₁, hAct ω₂]
      dsimp only [ω₁, ω₂]
      simp only [Equiv.apply_symm_apply]
      rw [Function.update_of_ne (hc₀ : c₁ ≠ c₀)]
    rw [S.mem_Wf] at h1 h2
    change y₀ ∈ (e (S.toPerm w ω₁) c₁).1 at h1
    change y₀ ∉ (e (S.toPerm w ω₂) c₁).1 at h2
    rw [heq12] at h1
    exact h2 h1
  exact ⟨w, hw_pull, hw_right, hw_ne⟩

end CondCBypass

section Soundness

private lemma validSectionB1_mem_find {r : ℕ} {B₁ : List (Fin (r * 2))}
    (hB1 : validSectionB1 r B₁ = true) (c : Fin r) :
    ∃ j ∈ B₁, (uEnum r j).1 = c ∧ (uEnum r j).2 = sectionSign r B₁ c ∧
      ∀ j' ∈ B₁, (uEnum r j').1 = c → j' = j := by
  have hc : (B₁.filter fun j => (uEnum r j).1 == c).length = 1 :=
    beq_iff_eq.1 (List.all_eq_true.1 hB1 c (List.mem_finRange c))
  obtain ⟨j, hj⟩ := List.length_eq_one_iff.1 hc
  obtain ⟨hjB, hjc⟩ := List.mem_filter.1 (hj ▸ List.mem_singleton_self j)
  have hj_uniq : ∀ j' ∈ B₁, (uEnum r j').1 = c → j' = j := fun j' hj'B hj'c => by
    have hmem : j' ∈ B₁.filter fun x => (uEnum r x).1 == c := List.mem_filter.2 ⟨hj'B, beq_iff_eq.2 hj'c⟩
    rw [hj, List.mem_singleton] at hmem; exact hmem
  have hfind : B₁.find? (fun x => (uEnum r x).1 == c) = some j := by
    cases hf : B₁.find? (fun x => (uEnum r x).1 == c) with
    | none => exact absurd (List.find?_eq_none.1 hf j hjB) (by simpa using hjc)
    | some j₀ =>
      have hj₀ := List.find?_some hf
      have hj₀m := List.mem_of_find?_eq_some hf
      exact congrArg some (hj_uniq j₀ hj₀m (beq_iff_eq.1 hj₀))
  refine ⟨j, hjB, beq_iff_eq.1 hjc, ?_, hj_uniq⟩
  simp [sectionSign, hfind]

private lemma validSectionB1_of_orbit {r : ℕ} (B₁ : List (Fin (r * 2)))
    (hnd : B₁.Nodup)
    (hcov : ∀ c : Fin r, ∃ j ∈ B₁, (uEnum r j).1 = c)
    (huniq : ∀ c : Fin r, ∀ j₁ ∈ B₁, (uEnum r j₁).1 = c → ∀ j₂ ∈ B₁, (uEnum r j₂).1 = c → j₁ = j₂) :
    validSectionB1 r B₁ = true := by
  rw [validSectionB1, List.all_eq_true]
  intro c _
  rw [beq_iff_eq]
  obtain ⟨j, hjB, hjc⟩ := hcov c
  set F := B₁.filter fun x => (uEnum r x).1 == c
  have hndF : F.Nodup := hnd.filter _
  have hjF : j ∈ F := List.mem_filter.2 ⟨hjB, beq_iff_eq.2 hjc⟩
  have hsub : ∀ x ∈ F, x = j := fun x hx => by
    obtain ⟨hxB, hxc⟩ := List.mem_filter.1 hx
    exact huniq c x hxB (beq_iff_eq.1 hxc) j hjB hjc
  cases hF : F with
  | nil => rw [hF] at hjF; simp at hjF
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      exfalso
      have ha : a = j := hsub a (hF ▸ List.mem_cons_self)
      have hb : b = j := hsub b (hF ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      rw [hF, ha, hb, List.nodup_cons] at hndF
      exact hndF.1 List.mem_cons_self

open Classical in
private noncomputable def uActEquiv {f : ℤ[X]} (ℓ : Labelling f)
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hinj : Function.Injective S.toPerm) (hle : galPermGroup (fQ f) ℂ ℓ ≤ S.toPerm.range)
    {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀))
    (hc₁ : Function.Injective (etaOf (fQ f) ℂ ℓ S c₀ c₁)) :
    Perm (Fin f.natDegree) → Fin (S.r * 2) → Fin (S.r * 2) := fun π i =>
  if hπ : π ∈ galPermGroup (fQ f) ℂ ℓ then
    (uEnum S.r).symm (SWr.symHom S.r (Wr.signHom S.m S.r
      ((coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁).ρ hπ.choose)) (uEnum S.r i))
  else i

private lemma uSLP_equivariant {f : ℤ[X]} (ℓ : Labelling f)
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hinj : Function.Injective S.toPerm) (hle : galPermGroup (fQ f) ℂ ℓ ≤ S.toPerm.range)
    {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀))
    (hc₁ : Function.Injective (etaOf (fQ f) ℂ ℓ S c₀ c₁)) (l : ℤ) :
    Core.Equivariant ℓ (uActEquiv ℓ S hinj hle hc₀ hc₁)
      fun j => (uSLP S c₀ c₁ l j).toMvPolynomial := by
  rintro _ ⟨σ, rfl⟩ j
  have hπ : galPerm (fQ f) ℂ ℓ σ ∈ galPermGroup (fQ f) ℂ ℓ := ⟨σ, rfl⟩
  have hρ : (coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁).ρ hπ.choose =
      (coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁).ρ σ :=
    congrArg _ (galPerm_injective (fQ f) ℂ ℓ hπ.choose_spec)
  dsimp only
  rw [toMvPolynomial_uSLP, toMvPolynomial_uSLP, uFun, uFun, exprVal_eq, aeval_rename_galPerm,
    aeval_uExpr ℓ S hinj hle hc₀ hc₁, exprVal_eq, aeval_uExpr ℓ S hinj hle hc₀ hc₁]
  congr 1
  refine ((coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁).u_smul l σ (uEnum S.r j)).trans ?_
  congr 1
  simp only [uActEquiv, dite_eq_left hπ, Equiv.apply_symm_apply, SWr.symHom_apply, hρ]

private lemma uActEquiv_orbit_iff {f : ℤ[X]} (ℓ : Labelling f)
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hinj : Function.Injective S.toPerm) (hle : galPermGroup (fQ f) ℂ ℓ ≤ S.toPerm.range)
    {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀))
    (hc₁ : Function.Injective (etaOf (fQ f) ℂ ℓ S c₀ c₁)) (i j : Fin (S.r * 2)) :
    (∃ π ∈ GalLab f ℓ, uActEquiv ℓ S hinj hle hc₀ hc₁ π i = j) ↔
      ∃ w ∈ S.pull (galPermGroup (fQ f) ℂ ℓ),
        SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r i) = uEnum S.r j := by
  constructor
  · rintro ⟨π, hπ, rfl⟩
    have hπ' : π ∈ galPermGroup (fQ f) ℂ ℓ := hπ
    refine ⟨(coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁).ρ hπ'.choose,
      (coordSetting_G (fQ f) ℂ ℓ S hinj hle hc₀ hc₁).symm ▸ ⟨hπ'.choose, rfl⟩, ?_⟩
    simp [uActEquiv, dite_eq_left hπ', SWr.symHom_apply]
  · rintro ⟨w, hw, hij⟩
    have hπ : S.toPerm w ∈ galPermGroup (fQ f) ℂ ℓ := hw
    refine ⟨S.toPerm w, hπ, ?_⟩
    have hw_eq : (coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁).ρ hπ.choose = w :=
      hinj ((toPerm_rhoOf (fQ f) ℂ ℓ S hinj hle hπ.choose).trans hπ.choose_spec)
    simp only [uActEquiv, dite_eq_left hπ, hw_eq, SWr.symHom_apply]
    exact (uEnum S.r).symm_apply_eq.2 hij

private lemma genGroup_liftSectionList {f : ℤ[X]} (ℓ : Labelling f)
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hinj : Function.Injective S.toPerm) (hle : galPermGroup (fQ f) ℂ ℓ ≤ S.toPerm.range)
    (hsep : (fQ f).Separable)
    {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf (fQ f) ℂ ℓ S c₀))
    (hc₁ : Function.Injective (etaOf (fQ f) ℂ ℓ S c₀ c₁))
    {Hη : ℤ[X]} (hHη : Hη.map (Int.castRingHom ℂ) = ∏ c, (X - C (exprVal ℓ (etaFun S c₀ c₁ c))))
    (l : ℤ) {U : ℤ[X]} (hU : U.map (Int.castRingHom ℂ) = ∏ j, (X - C (exprVal ℓ (uFun S c₀ c₁ l j))))
    (hvu : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ l j))
    {B₁ : List (Fin (S.r * 2))} (hB1 : validSectionB1 S.r B₁ = true)
    (hB1_orb : ∀ x ∈ B₁, ∀ y : Fin (S.r * 2),
      y ∈ B₁ ↔ ∃ π ∈ GalLab f ℓ, uActEquiv ℓ S hinj hle hc₀ hc₁ π x = y)
    (hη : Hη.natDegree = S.r) (hUdeg : U.natDegree = S.r * 2)
    {gη : List (Perm (Fin Hη.natDegree))}
    (hgη : genGroup gη = GalLab Hη (etaLab ℓ S hc₀ hc₁ hHη)) :
    genGroup (liftSectionList S.r B₁ hη hUdeg gη) = GalLab U (uLab ℓ S l hU hvu) := by
  have hsign_w : ∀ w ∈ S.pull (galPermGroup (fQ f) ℂ ℓ), ∀ c : Fin S.r,
      Perm.sign (w.left (w.right c)) = sectionSign S.r B₁ (w.right c) * sectionSign S.r B₁ c := by
    intro w hw c
    obtain ⟨j, hjB, hjc, hjs, _⟩ := validSectionB1_mem_find hB1 c
    obtain ⟨j', hj'B, hj'c, hj's, huniq⟩ := validSectionB1_mem_find hB1 (w.right c)
    let y : Fin (S.r * 2) := (uEnum S.r).symm (SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r j))
    have hyB : y ∈ B₁ := (hB1_orb j hjB y).2 ((uActEquiv_orbit_iff ℓ S hinj hle hc₀ hc₁ j y).2 ⟨w, hw, by simp [y]⟩)
    have hy_fst : (uEnum S.r y).1 = w.right c := by
      simp only [y, Equiv.apply_symm_apply]
      rw [show uEnum S.r j = (c, sectionSign S.r B₁ c) from Prod.ext hjc hjs, Wr.symAct_signHom]
    have hy_eq : y = j' := huniq y hyB hy_fst
    have hsnd := congrArg (fun z : Fin (S.r * 2) => (uEnum S.r z).2) hy_eq
    simp only [y, Equiv.apply_symm_apply] at hsnd
    rw [show uEnum S.r j = (c, sectionSign S.r B₁ c) from Prod.ext hjc hjs, Wr.symAct_signHom] at hsnd
    dsimp only at hsnd
    rw [hj's] at hsnd
    have hmul := congrArg (· * sectionSign S.r B₁ c) hsnd
    simpa [mul_assoc, units_int_sq_one] using hmul
  have hact_eq : ∀ w ∈ S.pull (galPermGroup (fQ f) ℂ ℓ),
      ∀ i : Fin (S.r * 2),
        SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r i) =
          uEnum S.r (liftSectionHom S.r B₁ w.right i) := by
    intro w hw i
    have hi : uEnum S.r i = ((uEnum S.r i).1, (uEnum S.r i).2) := Prod.mk.eta.symm
    rw [hi, Wr.symAct_signHom, hsign_w w hw (uEnum S.r i).1]
    simp only [liftSectionHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.permCongr_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.coe_fn_mk]
    refine Prod.ext rfl ?_
    ac_rfl
  let φ : Perm (Fin Hη.natDegree) →* Perm (Fin U.natDegree) :=
    (Equiv.permCongrHom (finCongr hUdeg).symm).toMonoidHom.comp
      ((liftSectionHom S.r B₁).comp (Equiv.permCongrHom (finCongr hη)).toMonoidHom)
  have hgen_map : genGroup (liftSectionList S.r B₁ hη hUdeg gη) = (genGroup gη).map φ := by
    unfold liftSectionList genGroup
    rw [MonoidHom.map_closure]
    congr 1; ext g; simp [φ, Equiv.permCongrHom]
  rw [hgen_map, hgη]
  ext π; simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨w, hw, hw_eq⟩ := (mem_galLab_Heta ℓ S hinj hle hc₀ hc₁ hHη hsep τ).1 hτ
    refine (mem_galLab_U ℓ S hinj hle hc₀ hc₁ l hU hvu hsep _).2 ⟨w, hw, fun i => ?_⟩
    have hw_r : w.right = Equiv.permCongr (finCongr (natDegree_of_prod hHη)) τ := Equiv.ext fun c => by
      have h1 := hw_eq ((finCongr (natDegree_of_prod hHη)).symm c)
      simpa [Equiv.permCongr_apply] using h1
    have hη_sub : hη = natDegree_of_prod hHη := Subsingleton.elim _ _
    have hU_sub : hUdeg = natDegree_of_prod hU := Subsingleton.elim _ _
    subst hη_sub; subst hU_sub
    change SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r (finCongr (natDegree_of_prod hU) i)) =
      uEnum S.r (finCongr (natDegree_of_prod hU) (φ τ i))
    rw [hact_eq w hw, hw_r]; simp [φ, Equiv.permCongr_apply, Equiv.permCongrHom]
  · intro hπ
    obtain ⟨w, hw, hwU⟩ := (mem_galLab_U ℓ S hinj hle hc₀ hc₁ l hU hvu hsep π).1 hπ
    let τ : Perm (Fin Hη.natDegree) := Equiv.permCongr (finCongr hη).symm w.right
    refine ⟨τ, (mem_galLab_Heta ℓ S hinj hle hc₀ hc₁ hHη hsep τ).2 ⟨w, hw, fun j => ?_⟩, ?_⟩
    · have hη_sub : hη = natDegree_of_prod hHη := Subsingleton.elim _ _
      subst hη_sub; simp [τ, Equiv.permCongr_apply]
    · apply Equiv.ext; intro i
      apply (uEnumU ℓ S l hU).injective
      have h1 := hwU i
      have hU_sub : hUdeg = natDegree_of_prod hU := Subsingleton.elim _ _
      subst hU_sub
      have hη_sub : hη = natDegree_of_prod hHη := Subsingleton.elim _ _
      have hτ_eq : (finCongr hη).permCongr τ = w.right := by
        ext c; simp [τ, Equiv.permCongr_apply]
      rw [← h1]
      change uEnum S.r (finCongr (natDegree_of_prod hU) ((finCongr (natDegree_of_prod hU)).symm.permCongr
        (liftSectionHom S.r B₁ ((finCongr hη).permCongr τ)) i)) =
        SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r (finCongr (natDegree_of_prod hU) i))
      rw [hτ_eq, hact_eq w hw]
      simp [Equiv.permCongr_apply]

/-- Correctness-only top-quotient contract needed by `CameronPolyLift` (without requiring `AnsSizeBound`). -/
structure CameronWreathSpec (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (ops : PAWreathLiftOps) : Prop where
  singleExp_sound :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∀ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens → genGroup gens = GalLab g ℓ_g
  singleExp_complete :
    ∀ {g : ℤ[X]} {a_g : List (ℚ × ℚ)} {ℓ_g : Labelling g} {r : ℕ},
      GoodInput g a_g ℓ_g → g.natDegree = r →
      ∃ gens, (ops.singleExpGalP stage nf g a_g r).run O = some gens ∧ genGroup gens = GalLab g ℓ_g
  c2Top_sound :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∀ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens → genGroup gens = GalLab U ℓ_U
  c2Top_complete :
    ∀ {U : ℤ[X]} {a_U : List (ℚ × ℚ)} {ℓ_U : Labelling U} {r : ℕ},
      GoodInput U a_U ℓ_U → U.natDegree = r →
      ∃ gens, (ops.c2TopGalP stage nf U a_U r).run O = some gens ∧ genGroup gens = GalLab U ℓ_U

/-- Extract `CameronWreathSpec` from a full `PAWreathLiftSpec`. -/
theorem paWreathLiftSpec_toCameron {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops) :
    CameronWreathSpec O stage nf ops :=
  ⟨hops.singleExp_sound, hops.singleExp_complete, hops.c2Top_sound, hops.c2Top_complete⟩

/-- Runtime-cost-only top-quotient contract needed by `CameronPolyLift`. -/
structure CameronWreathCostSpec (O : GOracle) (stage : RootStageProg) (nf : NFSubProg)
    (ops : PAWreathLiftOps) : Prop where
  singleExp_cost :
    ∃ K : ℕ, ∀ (g : ℤ[X]) (a_g : List (ℚ × ℚ)) (r : ℕ), r ≤ g.natDegree →
      (ops.singleExpGalP stage nf g a_g r).cost O ≤ K * (2 ^ r + inSize g a_g + 2) ^ K
  c2Top_cost :
    ∃ K : ℕ, ∀ (U : ℤ[X]) (a_U : List (ℚ × ℚ)) (r : ℕ), r ≤ U.natDegree →
      (ops.c2TopGalP stage nf U a_U r).cost O ≤ K * (2 ^ r + inSize U a_U + 2) ^ K

/-- Extract `CameronWreathCostSpec` from a full `PAWreathLiftSpec`. -/
theorem paWreathLiftSpec_toCameronCost {O : GOracle} {stage : RootStageProg} {nf : NFSubProg}
    {ops : PAWreathLiftOps} (hops : PAWreathLiftSpec O stage nf ops) :
    CameronWreathCostSpec O stage nf ops :=
  ⟨hops.singleExp_cost, hops.c2Top_cost⟩

theorem structPolyProgWith_sound {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : CameronWreathSpec O stage nf ops)
    {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree))
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hG : ∀ g ∈ GalLab f ℓ, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω')
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r)
    {gens : List (Perm (Fin f.natDegree))}
    (h : (structPolyProgWith ops stage nf progT progR progL S a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have hinj := S.toPerm_injective hk (by omega)
  have hle := S.le_range_toPerm (imrichMiller_of_E2E hLit.imrichMiller) hk hm _ hG
  have hsep : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
  have hLLL := hO.lll
  have hm0 : 0 < S.m := by omega
  unfold structPolyProgWith at h
  rw [run_optBind_eq_some] at h
  obtain ⟨⟨c₀, H, b⟩, h0, h⟩ := h
  obtain ⟨c₀', -, h0'⟩ := firstSomeM_eq_some h0
  obtain ⟨hc, hRrun⟩ := tagSome_eq_some h0'
  subst hc
  have hRθ := resSpec_of_poly hR hg (thetaSLP S c₀) (thetaFun S c₀)
    (toMvPolynomial_thetaSLP S c₀) (thetaFun_stable ℓ S hinj hle c₀)
  have hvθ : Function.Injective fun j => exprVal ℓ (thetaFun S c₀ j) := by
    by_contra hni
    rw [← hRθ.1] at hni
    rw [hni] at hRrun
    exact absurd hRrun (by simp)
  obtain ⟨hH, hb⟩ := hRθ.2 H b hRrun
  have hc₀ := thetaOf_injective_of_vals ℓ S hvθ
  have hHmon : H.Monic := monic_of_prod hH
  rw [run_optBind_eq_some] at h
  obtain ⟨⟨c₁, Hη, bη⟩, h1, h⟩ := h
  obtain ⟨c₁', -, h1'⟩ := firstSomeM_eq_some h1
  obtain ⟨hc1, hRrun1⟩ := tagSome_eq_some h1'
  subst hc1
  have hRη := resSpec_of_poly hR hg (etaSLP S c₀ c₁) (etaFun S c₀ c₁)
    (toMvPolynomial_etaSLP S c₀ c₁) (etaFun_stable (c₁ := c₁) ℓ S hinj hle hc₀)
  have hvη : Function.Injective fun c => exprVal ℓ (etaFun S c₀ c₁ c) := by
    by_contra hni
    rw [← hRη.1] at hni
    rw [hni] at hRrun1
    exact absurd hRrun1 (by simp)
  obtain ⟨hHη, hbη⟩ := hRη.2 Hη bη hRrun1
  have hc₁ := etaOf_injective_of_vals ℓ S hc₀ hvη
  have hHηmon : Hη.Monic := monic_of_prod hHη
  simp only [Prog.run_bind] at h
  by_cases hif : ((askFactorQ H).run O).length = 1 ∧ ((askFactorQ Hη).run O).length = 1 ∧
      TestA S H (tA S.m) ((progT H b (tA S.m)).run O) ∧ TestB S H ((progT H b 5).run O)
  swap
  · rw [ite_eq_right hif] at h; cases h
  rw [ite_eq_left hif] at h
  rcases hif with ⟨hfH, hfHη, hTestA, hTestB⟩
  rw [run_askFactorQ] at hfH hfHη
  have hHirr : Irreducible H := irreducible_of_factorQ hLLL hHmon hfH
  have hHηirr : Irreducible Hη := irreducible_of_factorQ hLLL hHηmon hfHη
  have hgoodH : GoodInput H b (hLab ℓ S hc₀ hH) :=
    ⟨hHmon, hHirr, labelledBy_of_approx hvθ hH hb⟩
  have hgoodHη : GoodInput Hη bη (etaLab ℓ S hc₀ hc₁ hHη) :=
    ⟨hHηmon, hHηirr, labelledBy_of_approx hvη hHη hbη⟩
  have htop : TopTransitive (S.pull (galPermGroup (fQ f) ℂ ℓ)) := by
    intro c c'
    set eη := finCongr (natDegree_of_prod hHη)
    obtain ⟨⟨π, hπ⟩, hπc⟩ := (galLab_isPretransitive hHηmon hHηirr
      (etaLab ℓ S hc₀ hc₁ hHη)).exists_smul_eq (eη.symm c) (eη.symm c')
    obtain ⟨w, hw, hw_eq⟩ := (mem_galLab_Heta ℓ S hinj hle hc₀ hc₁ hHη hsep π).1 hπ
    refine ⟨w, hw, ?_⟩
    change π (eη.symm c) = eη.symm c' at hπc
    have := hw_eq (eη.symm c)
    change w.right (eη (eη.symm c)) = eη (π (eη.symm c)) at this
    rw [eη.apply_symm_apply, hπc, eη.apply_symm_apply] at this
    exact this
  have hA : CondA (S.pull (galPermGroup (fQ f) ℂ ℓ)) := by
    obtain ⟨hdegH, hA'⟩ := (testA_iff S H (tA S.m) _).1 hTestA
    have hAt : ∀ K : Subgroup (Perm (Fin S.m)), alternatingGroup (Fin S.m) ≤ K ↔ TupleTrans K (tA S.m) := by
      intro K; unfold tA; split_ifs with h8
      · exact alternating_le_iff_six hLit.sixTransitive h8 K
      · exact alternating_le_iff_tupleTrans K
    refine (condA_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0 hAt).2 fun c x y => ?_
    exact (hT H b (hLab ℓ S hc₀ hH) (tA S.m) hgoodH (blockTup S hdegH c x) (blockTup S hdegH c y)).1
      (hA' c x y) |>.imp fun π hπ => ⟨hπ.1, by simpa [blockTup_eq ℓ S hc₀ hH] using hπ.2⟩
  have hB : CondB (S.pull (galPermGroup (fQ f) ℂ ℓ)) := by
    obtain ⟨hdegH, hB'⟩ := (testB_iff S H _).1 hTestB
    refine (condB_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0).2 fun c c' hcc' x y y' => ?_
    exact (hT H b (hLab ℓ S hc₀ hH) 5 hgoodH (blockTup5 S hdegH hcc' x y) (blockTup5 S hdegH hcc' x y')).1
      (hB' c c' hcc' x y y') |>.imp fun π hπ => ⟨hπ.1, by simpa [blockTup5_eq ℓ S hc₀ hH] using hπ.2⟩
  have hC : CondC (S.pull (galPermGroup (fQ f) ℂ ℓ)) := by
    by_cases hr1 : S.r ≤ 1
    · rw [ite_eq_left hr1, Prog.run_bind] at h
      have hr_eq : S.r = 1 := by omega
      cases hoC : (progL H b 1).run O with
      | some _ => rw [hoC] at h; cases h
      | none =>
        have hsepH : (fQ H).Separable := separable_of_prod hvθ hH
        have hspec := hL H b (hLab ℓ S hc₀ hH) 1 hHmon hsepH (labelledBy_of_approx hvθ hH hb) le_rfl
        have hlt1 : 1 < Nat.card (GalLab H (hLab ℓ S hc₀ hH)) := by
          by_contra hle1; rw [not_lt] at hle1
          obtain ⟨els, hels, -⟩ := hspec.1 hle1
          rw [hoC] at hels; cases hels
        have hη1 : Nat.card (GalLab Hη (etaLab ℓ S hc₀ hc₁ hHη)) ≤ 1 := by
          have := card_galLab_eta_le ℓ S hc₀ hc₁ hHη
          rw [hr_eq, Nat.factorial_one] at this; exact this
        exact (condC_iff_cards ℓ S hinj hle hc₀ hc₁ hH hHη hsep hm0).2 (lt_of_le_of_lt hη1 hlt1)
    · exact condC_of_prim_two_le_r hPrimLit hLit.imrichMiller S hinj hle hprim hG hk hm (by omega)
  have hbase : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (fQ f) ℂ ℓ) :=
    altBase_le_of_conds (autAlternating_of_E2E hAut) h5 htop hA hB hC
  by_cases hr1 : S.r ≤ 1
  · rw [ite_eq_left hr1, Prog.run_bind] at h
    cases hoC : (progL H b 1).run O with
    | some _ => rw [hoC] at h; cases h
    | none =>
      rw [hoC] at h; dsimp only at h
      rw [run_optBind_eq_some] at h; obtain ⟨⟨U, bU⟩, hU_run, h⟩ := h
      obtain ⟨l, -, hU_run⟩ := firstSomeM_eq_some hU_run
      rw [run_optBind_eq_some] at h; obtain ⟨gU, hgU_run, hgU_eq⟩ := h
      simp only [Prog.run_pure', Option.some.injEq] at hgU_eq
      subst hgU_eq
      have hRu := resSpec_of_poly hR hg (uSLP S c₀ c₁ l) (uFun S c₀ c₁ l)
        (toMvPolynomial_uSLP S c₀ c₁ l) (uFun_stable ℓ S hinj hle hc₀ hc₁ l)
      have hvu : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ l j) := by
        by_contra hni; rw [← hRu.1] at hni; rw [hni] at hU_run; exact absurd hU_run (by simp)
      obtain ⟨hU, hbU⟩ := hRu.2 U bU hU_run
      have hle2 : Nat.card (GalLab U (uLab ℓ S l hU hvu)) ≤ 2 := by
        have := card_galLab_U_le ℓ S hinj hle hc₀ hc₁ l hU hvu hsep
        have hr_eq : S.r = 1 := by omega
        rw [hr_eq, Nat.factorial_one] at this; exact this
      have hgU_gen : genGroup gU = GalLab U (uLab ℓ S l hU hvu) :=
        (lanSep_elements hL (monic_of_prod hU) (separable_of_prod hvu hU)
          (labelledBy_of_approx hvu hU hbU) (by omega) hle2).elim fun els hels => by
            rw [hgU_run] at hels; cases hels.1; exact hels.2.1
      exact galLab_eq_genGroup_outGens ℓ S hinj hle hc₀ hc₁ l hU hvu hsep (by omega) hbase gU hgU_gen
  · rw [ite_eq_right hr1] at h
    rw [run_optBind_eq_some] at h; obtain ⟨⟨U, bU⟩, hU_run, h⟩ := h
    obtain ⟨l, -, hU_run⟩ := firstSomeM_eq_some hU_run
    rw [Prog.run_bind] at h; dsimp only at h
    by_cases hguard : U.natDegree = S.r * 2 ∧ 2 ^ S.r ≤ f.natDegree
    swap; · rw [dite_eq_right hguard, Prog.run_pure'] at h; cases h
    rw [dite_eq_left hguard] at h
    have hRu := resSpec_of_poly hR hg (uSLP S c₀ c₁ l) (uFun S c₀ c₁ l)
      (toMvPolynomial_uSLP S c₀ c₁ l) (uFun_stable ℓ S hinj hle hc₀ hc₁ l)
    have hvu : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ l j) := by
      by_contra hni; rw [← hRu.1] at hni; rw [hni] at hU_run; exact absurd hU_run (by simp)
    obtain ⟨hU, hbU⟩ := hRu.2 U bU hU_run
    have hUmon : U.Monic := monic_of_prod hU
    have hUlab : LabelledBy (fQ U) bU (uLab ℓ S l hU hvu) := labelledBy_of_approx hvu hU hbU
    by_cases hfU : ((askFactorQ U).run O).length = 1
    · rw [ite_eq_left hfU] at h
      rw [run_askFactorQ] at hfU
      have hgoodU : GoodInput U bU (uLab ℓ S l hU hvu) :=
        ⟨hUmon, irreducible_of_factorQ hLLL hUmon hfU, hUlab⟩
      rw [run_optBind_eq_some] at h; obtain ⟨gU, hgU_run, hgU_eq⟩ := h
      simp only [Prog.run_pure', Option.some.injEq] at hgU_eq; subst hgU_eq
      exact galLab_eq_genGroup_outGens ℓ S hinj hle hc₀ hc₁ l hU hvu hsep (by omega) hbase gU
        (hops.c2Top_sound hgoodU (by omega) gU hgU_run)
    · rw [ite_eq_right hfU] at h
      by_cases hη : Hη.natDegree = S.r
      swap; · rw [dite_eq_right hη, Prog.run_pure'] at h; cases h
      rw [dite_eq_left hη, Prog.run_bind] at h
      set resU := (CartProdCore.resFactorWithOrbitsP U bU (S.r * 2)).run O
      cases hhd : resU.head? with
      | none => rw [hhd] at h; cases h
      | some p =>
        rw [hhd] at h; rcases p with ⟨U₁, B₁⟩
        rw [Prog.run_bind] at h
        split_ifs at h with hB1; swap; · cases h
        rw [run_optBind_eq_some] at h; obtain ⟨gη, hgη_run, hgη_eq⟩ := h
        simp only [Prog.run_pure', Option.some.injEq] at hgη_eq; subst hgη_eq
        have hspecU := CartProdCore.resFactorWithOrbitsP_spec hO (uSLP S c₀ c₁ l)
          (uActEquiv ℓ S hinj hle hc₀ hc₁) (uSLP_equivariant ℓ S hinj hle hc₀ hc₁ l)
          (by simpa [slpVal_eq_exprVal, toMvPolynomial_uSLP] using hvu)
          (by simpa [slpVal_eq_exprVal, toMvPolynomial_uSLP] using hU)
          (by simpa [slpVal_eq_exprVal, toMvPolynomial_uSLP] using hbU)
        have hp_mem : (U₁, B₁) ∈ resU := List.mem_of_head? hhd
        have hB1_orb := hspecU.2.2.2 (U₁, B₁) hp_mem
        have hgU_gen := genGroup_liftSectionList ℓ S hinj hle hsep hc₀ hc₁ hHη l hU hvu hB1 hB1_orb hη hguard.1
          (hops.singleExp_sound hgoodHη hη gη hgη_run)
        exact galLab_eq_genGroup_outGens ℓ S hinj hle hc₀ hc₁ l hU hvu hsep (by omega) hbase _ hgU_gen

theorem cameronPolyProgWith_sound {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : CameronWreathSpec O stage nf ops)
    {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {gens : List (Perm (Fin f.natDegree))}
    (hrun : (cameronPolyProgWith ops stage nf progT progR progL f a).run O = some gens) :
    genGroup gens = GalLab f ℓ := by
  have hprim_gal : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) :=
    (isPrimitiveGal_iff ℓ).1 hprim
  unfold cameronPolyProgWith at hrun
  simp only [Prog.run_bind] at hrun
  obtain ⟨⟨x, S⟩, hmem, hSrun⟩ := firstSomeM_eq_some hrun
  rw [sortByR, List.mem_mergeSort] at hmem
  have hS' := mem_structList hmem
  obtain ⟨hm, hk, h5, -, hr⟩ := structOfC_sound hS'
  have hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω',
      (orbitGraphData ((progT f a 2).run O) x).toGraph.Adj (g ω) (g ω') ↔
        (orbitGraphData ((progT f a 2).run O) x).toGraph.Adj ω ω' :=
    fun g hg_mem ω ω' => orbitGraph_invariant (G := GalLab f ℓ) (hT f a ℓ 2 hg) x g hg_mem ω ω'
  exact structPolyProgWith_sound hO hAut hLit hPrimLit hops hT hR hL hg hprim_gal S hG hk hm h5 hr hSrun

end Soundness

section Completeness

theorem structPolyProgWith_complete {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : CameronWreathSpec O stage nf ops)
    {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    [MulAction.IsPreprimitive (galPermGroup (fQ f) ℂ ℓ) (Fin f.natDegree)]
    {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ)
    (hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω', Γ.Adj (g ω) (g ω') ↔ Γ.Adj ω ω')
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r)
    (hbase : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (fQ f) ℂ ℓ)) :
    ∃ gens, (structPolyProgWith ops stage nf progT progR progL S a).run O = some gens := by
  have hIM := imrichMiller_of_E2E hLit.imrichMiller
  have hinj := S.toPerm_injective hk (by omega)
  have hle := S.le_range_toPerm hIM hk hm _ hG
  have hsep : (fQ f).Separable := (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable
  have hm0 : 0 < S.m := by omega
  have htop := S.topTransitive_pull hIM hk hm _ hG
  obtain ⟨hCA, hCB, hCC⟩ := conds_of_altBase_le _ (by omega : 4 ≤ S.m) hr hbase
  unfold structPolyProgWith
  obtain ⟨c₀g, -, hc₀g, hθg⟩ := exists_c0 (fQ f) ℂ ℓ S hk (by omega) hr
  have hvg : Function.Injective fun j => exprVal ℓ (thetaFun S c₀g j) := fun i j hij => by
    simp only [exprVal_thetaFun] at hij
    exact (blockEnum S).injective (hθg ((algebraMap _ ℂ).injective hij))
  obtain ⟨x₀, hx₀⟩ := run_ne_none_iff.1 fun hnone =>
    ((resSpec_of_poly hR hg (thetaSLP S c₀g) (thetaFun S c₀g) (toMvPolynomial_thetaSLP S c₀g)
      (thetaFun_stable ℓ S hinj hle c₀g)).1.1 hnone) hvg
  obtain ⟨⟨c₀, H, b⟩, h0⟩ := firstSomeM_isSome
    (g := fun c₀ => tagSome c₀ (progR f a (S.r * S.m) (thetaSLP S c₀)))
    (List.mem_range.2 (by omega : c₀g < 2 * f.natDegree * (S.r * S.m).choose 2 + 2))
    (by rw [run_tagSome, hx₀]; rfl)
  obtain ⟨c₀', -, h0'⟩ := firstSomeM_eq_some h0
  obtain ⟨hc, hRrun⟩ := tagSome_eq_some h0'; subst hc
  have hRθ := resSpec_of_poly hR hg (thetaSLP S c₀) (thetaFun S c₀)
    (toMvPolynomial_thetaSLP S c₀) (thetaFun_stable ℓ S hinj hle c₀)
  have hvθ : Function.Injective fun j => exprVal ℓ (thetaFun S c₀ j) := by
    by_contra hni; rw [← hRθ.1] at hni; rw [hni] at hRrun; exact absurd hRrun (by simp)
  obtain ⟨hH, hb⟩ := hRθ.2 H b hRrun
  have hc₀ := thetaOf_injective_of_vals ℓ S hvθ
  rw [run_optBind_of_eq_some h0]; dsimp only
  obtain ⟨c₁g, -, hc₁g, hηg⟩ := exists_c1 (fQ f) ℂ ℓ S hc₀ hm0
  have hvηg : Function.Injective fun c => exprVal ℓ (etaFun S c₀ c₁g c) := fun i j hij => by
    simp only [exprVal_etaFun ℓ S hc₀] at hij
    exact hηg ((algebraMap _ ℂ).injective hij)
  obtain ⟨x₁, hx₁⟩ := run_ne_none_iff.1 fun hnone =>
    ((resSpec_of_poly hR hg (etaSLP S c₀ c₁g) (etaFun S c₀ c₁g) (toMvPolynomial_etaSLP S c₀ c₁g)
      (etaFun_stable (c₁ := c₁g) ℓ S hinj hle hc₀)).1.1 hnone) hvηg
  obtain ⟨⟨c₁, Hη, bη⟩, h1⟩ := firstSomeM_isSome
    (g := fun c₁ => tagSome c₁ (progR f a S.r (etaSLP S c₀ c₁)))
    (List.mem_range.2 (by omega : c₁g < 2 * S.m * S.r.choose 2 + 2))
    (by rw [run_tagSome, hx₁]; rfl)
  obtain ⟨c₁', -, h1'⟩ := firstSomeM_eq_some h1
  obtain ⟨hc', hRrun'⟩ := tagSome_eq_some h1'; subst hc'
  have hRη := resSpec_of_poly hR hg (etaSLP S c₀ c₁) (etaFun S c₀ c₁)
    (toMvPolynomial_etaSLP S c₀ c₁) (etaFun_stable (c₁ := c₁) ℓ S hinj hle hc₀)
  have hvη : Function.Injective fun c => exprVal ℓ (etaFun S c₀ c₁ c) := by
    by_contra hni; rw [← hRη.1] at hni; rw [hni] at hRrun'; exact absurd hRrun' (by simp)
  obtain ⟨hHη, hbη⟩ := hRη.2 Hη bη hRrun'
  have hc₁ := etaOf_injective_of_vals ℓ S hc₀ hvη
  rw [run_optBind_of_eq_some h1]; dsimp only; simp only [Prog.run_bind]
  have hirrH := irreducible_H ℓ S hinj hle hc₀ hH hsep (by omega) hr htop hCA
  have hirrHη := irreducible_Heta ℓ S hinj hle hc₀ hc₁ hHη hsep hr htop
  have hgoodH : GoodInput H b (hLab ℓ S hc₀ hH) :=
    ⟨monic_of_prod hH, hirrH, labelledBy_of_approx hvθ hH hb⟩
  have hgoodHη : GoodInput Hη bη (etaLab ℓ S hc₀ hc₁ hHη) :=
    ⟨monic_of_prod hHη, hirrHη, labelledBy_of_approx hvη hHη hbη⟩
  have hAt : ∀ K : Subgroup (Perm (Fin S.m)), alternatingGroup (Fin S.m) ≤ K ↔ TupleTrans K (tA S.m) := by
    intro K; unfold tA; split_ifs with h8
    · exact alternating_le_iff_six hLit.sixTransitive h8 K
    · exact alternating_le_iff_tupleTrans K
  have hdeg := natDegree_of_prod hH
  have hcond : ((askFactorQ H).run O).length = 1 ∧ ((askFactorQ Hη).run O).length = 1 ∧
      TestA S H (tA S.m) ((progT H b (tA S.m)).run O) ∧ TestB S H ((progT H b 5).run O) := by
    refine ⟨?_, ?_, (testA_iff S _ _ _).2 ⟨hdeg, fun c x y => ?_⟩,
      (testB_iff S _ _).2 ⟨hdeg, fun c c' hcc' x y y' => ?_⟩⟩
    · rw [run_askFactorQ]; exact factorQ_length_eq_one hO.lll (monic_of_prod hH) hirrH
    · rw [run_askFactorQ]; exact factorQ_length_eq_one hO.lll (monic_of_prod hHη) hirrHη
    · refine (hT H b _ _ hgoodH _ _).2 ?_
      rw [blockTup_eq ℓ S hc₀ hH, blockTup_eq ℓ S hc₀ hH]
      exact (condA_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0 hAt).1 hCA c x y
    · refine (hT H b _ _ hgoodH _ _).2 ?_
      rw [blockTup5_eq ℓ S hc₀ hH, blockTup5_eq ℓ S hc₀ hH]
      exact (condB_iff_orbits ℓ S hinj hle hc₀ hH hsep hm0).1 hCB c c' hcc' x y y'
  rw [ite_eq_left hcond]
  by_cases hr1 : S.r ≤ 1
  · rw [ite_eq_left hr1]
    have hr_eq : S.r = 1 := by omega
    have hlt : 1 < Nat.card (GalLab H (hLab ℓ S hc₀ hH)) := by
      have h1 := (condC_iff_cards ℓ S hinj hle hc₀ hc₁ hH hHη hsep hm0).1 hCC
      have h2 := card_galLab_eta_le ℓ S hc₀ hc₁ hHη
      have hpos : 0 < Nat.card (GalLab Hη (etaLab ℓ S hc₀ hc₁ hHη)) := Nat.card_pos
      rw [hr_eq, Nat.factorial_one] at h2; omega
    have hoC : (progL H b 1).run O = none :=
      (hL H b (hLab ℓ S hc₀ hH) 1 (monic_of_prod hH) (separable_of_prod hvθ hH)
        (labelledBy_of_approx hvθ hH hb) le_rfl).2 hlt
    rw [Prog.run_bind, hoC]; dsimp only
    set D := coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁
    obtain ⟨lg, hlg, hug⟩ := exists_lambda_le D.η D.η_inj D.sqrtDc D.sqrtDc_ne_zero
    have hvUg : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ (lg : ℤ) j) := fun i j hij => by
      simp only [exprVal_uFun ℓ S hinj hle hc₀ hc₁] at hij
      exact (uEnum S.r).injective (hug ((algebraMap _ ℂ).injective hij))
    obtain ⟨x₂, hx₂⟩ := run_ne_none_iff.1 fun hnone =>
      ((resSpec_of_poly hR hg (uSLP S c₀ c₁ (lg : ℤ)) (uFun S c₀ c₁ (lg : ℤ))
        (toMvPolynomial_uSLP S c₀ c₁ _) (uFun_stable ℓ S hinj hle hc₀ hc₁ (lg : ℤ))).1.1 hnone) hvUg
    obtain ⟨⟨U, bU⟩, hU0⟩ := firstSomeM_isSome
      (g := fun l : ℕ => progR f a (S.r * 2) (uSLP S c₀ c₁ l))
      (List.mem_range.2 (by omega : lg < (2 * S.r) ^ 2 + 1)) hx₂
    obtain ⟨l, -, hUrun⟩ := firstSomeM_eq_some hU0
    have hRU := resSpec_of_poly hR hg (uSLP S c₀ c₁ l) (uFun S c₀ c₁ l)
      (toMvPolynomial_uSLP S c₀ c₁ l) (uFun_stable ℓ S hinj hle hc₀ hc₁ l)
    have hvU : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ l j) := by
      by_contra hni; rw [← hRU.1] at hni; rw [hni] at hUrun; exact absurd hUrun (by simp)
    obtain ⟨hU, hbU⟩ := hRU.2 U bU hUrun
    rw [run_optBind_of_eq_some hU0]; dsimp only
    have hle2 : Nat.card (GalLab U (uLab ℓ S l hU hvU)) ≤ 2 := by
      have := card_galLab_U_le ℓ S hinj hle hc₀ hc₁ l hU hvU hsep
      rw [hr_eq, Nat.factorial_one] at this; exact this
    obtain ⟨gU, hgU, -⟩ := lanSep_elements hL (ℓ := uLab ℓ S l hU hvU) (monic_of_prod hU)
      (separable_of_prod hvU hU) (labelledBy_of_approx hvU hU hbU) (by omega) hle2
    rw [run_optBind_of_eq_some hgU]; exact ⟨_, rfl⟩
  · rw [ite_eq_right hr1]
    set D := coordSetting (fQ f) ℂ ℓ S hinj hle hc₀ hc₁
    obtain ⟨lg, hlg, hug⟩ := exists_lambda_le D.η D.η_inj D.sqrtDc D.sqrtDc_ne_zero
    have hvUg : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ (lg : ℤ) j) := fun i j hij => by
      simp only [exprVal_uFun ℓ S hinj hle hc₀ hc₁] at hij
      exact (uEnum S.r).injective (hug ((algebraMap _ ℂ).injective hij))
    obtain ⟨x₂, hx₂⟩ := run_ne_none_iff.1 fun hnone =>
      ((resSpec_of_poly hR hg (uSLP S c₀ c₁ (lg : ℤ)) (uFun S c₀ c₁ (lg : ℤ))
        (toMvPolynomial_uSLP S c₀ c₁ _) (uFun_stable ℓ S hinj hle hc₀ hc₁ (lg : ℤ))).1.1 hnone) hvUg
    obtain ⟨⟨U, bU⟩, hU0⟩ := firstSomeM_isSome
      (g := fun l : ℕ => progR f a (S.r * 2) (uSLP S c₀ c₁ l))
      (List.mem_range.2 (by omega : lg < (2 * S.r) ^ 2 + 1)) hx₂
    obtain ⟨l, -, hUrun⟩ := firstSomeM_eq_some hU0
    have hRU := resSpec_of_poly hR hg (uSLP S c₀ c₁ l) (uFun S c₀ c₁ l)
      (toMvPolynomial_uSLP S c₀ c₁ l) (uFun_stable ℓ S hinj hle hc₀ hc₁ l)
    have hvU : Function.Injective fun j => exprVal ℓ (uFun S c₀ c₁ l j) := by
      by_contra hni; rw [← hRU.1] at hni; rw [hni] at hUrun; exact absurd hUrun (by simp)
    obtain ⟨hU, hbU⟩ := hRU.2 U bU hUrun
    rw [run_optBind_of_eq_some hU0]; dsimp only
    rw [Prog.run_bind]
    have hdegU : U.natDegree = S.r * 2 := natDegree_of_prod hU
    have h2r : 2 ^ S.r ≤ f.natDegree := two_pow_r_le_deg_of_struct S hk hm h5
    have hguard : U.natDegree = S.r * 2 ∧ 2 ^ S.r ≤ f.natDegree := ⟨hdegU, h2r⟩
    rw [dite_eq_left hguard]
    by_cases hfU : ((askFactorQ U).run O).length = 1
    · rw [ite_eq_left hfU]
      rw [run_askFactorQ] at hfU
      have hUirr := irreducible_of_factorQ hO.lll (monic_of_prod hU) hfU
      have hgoodU : GoodInput U bU (uLab ℓ S l hU hvU) :=
        ⟨monic_of_prod hU, hUirr, labelledBy_of_approx hvU hU hbU⟩
      obtain ⟨gU, hgU, -⟩ := hops.c2Top_complete hgoodU (by omega : U.natDegree = 2 * S.r)
      rw [run_optBind_of_eq_some hgU]; exact ⟨_, rfl⟩
    · rw [ite_eq_right hfU]
      have hηdeg : Hη.natDegree = S.r := natDegree_of_prod hHη
      rw [dite_eq_left hηdeg, Prog.run_bind]
      have hspecU := CartProdCore.resFactorWithOrbitsP_spec hO (uSLP S c₀ c₁ l)
        (uActEquiv ℓ S hinj hle hc₀ hc₁) (uSLP_equivariant ℓ S hinj hle hc₀ hc₁ l)
        (by simpa [slpVal_eq_exprVal, toMvPolynomial_uSLP] using hvU)
        (by simpa [slpVal_eq_exprVal, toMvPolynomial_uSLP] using hU)
        (by simpa [slpVal_eq_exprVal, toMvPolynomial_uSLP] using hbU)
      set resU := (CartProdCore.resFactorWithOrbitsP U bU (S.r * 2)).run O
      have hnonempty : resU ≠ [] := fun hemp => by
        obtain ⟨p, hp, -⟩ := hspecU.2.1 ⟨0, by omega⟩
        rw [hemp] at hp; cases hp
      cases hhd : resU with
      | nil => exact absurd hhd hnonempty
      | cons p tail =>
        rcases p with ⟨U₁, B₁⟩
        have hp_mem : (U₁, B₁) ∈ resU := hhd ▸ List.mem_cons_self
        obtain ⟨hU1_mon, hU1_irr, hU1_dvd, hB1_nd, hB1_len, -⟩ := hspecU.1 (U₁, B₁) hp_mem
        have hB1_ne : B₁ ≠ [] := fun hnil => by
          have hpos : 0 < U₁.natDegree :=
            (irreducible_map_rat hU1_mon.isPrimitive hU1_irr).natDegree_pos.trans_eq
              (hU1_mon.natDegree_map (Int.castRingHom ℚ))
          rw [hnil] at hB1_len; simp at hB1_len; omega
        have hB1_lt : B₁.length < S.r * 2 := by
          rw [hB1_len]
          by_contra hge
          have hle_deg := Polynomial.natDegree_le_of_dvd hU1_dvd (monic_of_prod hU).ne_zero
          have heq_deg : U₁.natDegree = U.natDegree :=
            le_antisymm hle_deg (by rw [hdegU]; exact not_lt.1 hge)
          have heqU : U₁ = U :=
            (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hU1_mon (monic_of_prod hU) hU1_dvd
              heq_deg.symm.le).symm
          rw [heqU] at hU1_irr
          exact hfU (by rw [run_askFactorQ]; exact factorQ_length_eq_one hO.lll (monic_of_prod hU) hU1_irr)
        have hB1_orb := hspecU.2.2.2 (U₁, B₁) hp_mem
        obtain ⟨x₀, hx₀B⟩ := List.exists_mem_of_ne_nil B₁ hB1_ne
        have hcovB1 : ∀ c : Fin S.r, ∃ j ∈ B₁, (uEnum S.r j).1 = c := fun c => by
          obtain ⟨w, hw, hwc⟩ := htop (uEnum S.r x₀).1 c
          let j := (uEnum S.r).symm (SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r x₀))
          have hjB : j ∈ B₁ := (hB1_orb x₀ hx₀B j).2
            ((uActEquiv_orbit_iff ℓ S hinj hle hc₀ hc₁ x₀ j).2 ⟨w, hw, by simp [j]⟩)
          refine ⟨j, hjB, ?_⟩
          simp only [j, Equiv.apply_symm_apply]
          rw [show uEnum S.r x₀ = ((uEnum S.r x₀).1, (uEnum S.r x₀).2) from Prod.mk.eta.symm,
            Wr.symAct_signHom]
          exact hwc
        have huniqB1 : ∀ c : Fin S.r, ∀ j₁ ∈ B₁, (uEnum S.r j₁).1 = c →
            ∀ j₂ ∈ B₁, (uEnum S.r j₂).1 = c → j₁ = j₂ := fun c j₁ hj1B hj1c j₂ hj2B hj2c => by
          by_contra hne
          have hsnd : (uEnum S.r j₁).2 ≠ (uEnum S.r j₂).2 := fun h =>
            hne ((uEnum S.r).injective (Prod.ext (hj1c.trans hj2c.symm) h))
          have hpair : ∀ c' : Fin S.r, ∀ ε : ℤˣ, (uEnum S.r).symm (c', ε) ∈ B₁ := fun c' ε => by
            obtain ⟨w, hw, hwc⟩ := htop c c'
            let u₁ := (uEnum S.r).symm (SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r j₁))
            let u₂ := (uEnum S.r).symm (SWr.symAct (Wr.signHom S.m S.r w) (uEnum S.r j₂))
            have hu1B : u₁ ∈ B₁ := (hB1_orb j₁ hj1B u₁).2
              ((uActEquiv_orbit_iff ℓ S hinj hle hc₀ hc₁ j₁ u₁).2 ⟨w, hw, by simp [u₁]⟩)
            have hu2B : u₂ ∈ B₁ := (hB1_orb j₂ hj2B u₂).2
              ((uActEquiv_orbit_iff ℓ S hinj hle hc₀ hc₁ j₂ u₂).2 ⟨w, hw, by simp [u₂]⟩)
            have h1_c : (uEnum S.r u₁).1 = c' := by
              simp only [u₁, Equiv.apply_symm_apply]
              rw [show uEnum S.r j₁ = (c, (uEnum S.r j₁).2) from Prod.ext hj1c rfl, Wr.symAct_signHom]; exact hwc
            have h2_c : (uEnum S.r u₂).1 = c' := by
              simp only [u₂, Equiv.apply_symm_apply]
              rw [show uEnum S.r j₂ = (c, (uEnum S.r j₂).2) from Prod.ext hj2c rfl, Wr.symAct_signHom]; exact hwc
            have h12_ne : u₁ ≠ u₂ := fun heq => hsnd <| by
              have hc1 := congrArg (fun z : Fin (S.r * 2) => (uEnum S.r z).2) heq
              simp only [u₁, u₂, Equiv.apply_symm_apply] at hc1
              rw [show uEnum S.r j₁ = (c, (uEnum S.r j₁).2) from Prod.ext hj1c rfl,
                  show uEnum S.r j₂ = (c, (uEnum S.r j₂).2) from Prod.ext hj2c rfl,
                  Wr.symAct_signHom, Wr.symAct_signHom] at hc1
              exact mul_left_cancel hc1
            rcases Int.units_eq_one_or (uEnum S.r u₁).2 with h1 | h1 <;>
              rcases Int.units_eq_one_or (uEnum S.r u₂).2 with h2 | h2
            · exact absurd ((uEnum S.r).injective (Prod.ext (h1_c.trans h2_c.symm) (h1.trans h2.symm))) h12_ne
            · rcases Int.units_eq_one_or ε with rfl | rfl
              · exact (show u₁ = (uEnum S.r).symm (c', 1) from (uEnum S.r).eq_symm_apply.2 (Prod.ext h1_c h1)) ▸ hu1B
              · exact (show u₂ = (uEnum S.r).symm (c', -1) from (uEnum S.r).eq_symm_apply.2 (Prod.ext h2_c h2)) ▸ hu2B
            · rcases Int.units_eq_one_or ε with rfl | rfl
              · exact (show u₂ = (uEnum S.r).symm (c', 1) from (uEnum S.r).eq_symm_apply.2 (Prod.ext h2_c h2)) ▸ hu2B
              · exact (show u₁ = (uEnum S.r).symm (c', -1) from (uEnum S.r).eq_symm_apply.2 (Prod.ext h1_c h1)) ▸ hu1B
            · exact absurd ((uEnum S.r).injective (Prod.ext (h1_c.trans h2_c.symm) (h1.trans h2.symm))) h12_ne
          have hcard_le : Fintype.card (Fin (S.r * 2)) ≤ B₁.length :=
            (Fintype.card_le_of_injective (fun j => ⟨j, List.mem_toFinset.2 (by
              have h := hpair (uEnum S.r j).1 (uEnum S.r j).2
              rwa [← Prod.mk.eta (p := uEnum S.r j), Equiv.symm_apply_apply] at h)⟩)
              fun _ _ h => Subtype.ext_iff.1 h).trans_eq
              ((Fintype.card_coe B₁.toFinset).trans (List.toFinset_card_of_nodup hB1_nd))
          simp [Fintype.card_fin] at hcard_le; omega
        have hB1_ok : validSectionB1 S.r B₁ = true := validSectionB1_of_orbit B₁ hB1_nd hcovB1 huniqB1
        obtain ⟨gη, hgη, -⟩ := hops.singleExp_complete hgoodHη hηdeg
        simp only [List.head?_cons]
        rw [Prog.run_bind]
        rw [ite_eq_left hB1_ok, run_optBind_of_eq_some hgη]
        exact ⟨_, rfl⟩

theorem cameronPolyProgWith_complete {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : CameronWreathSpec O stage nf ops)
    {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) {m k r : ℕ} (hCam : E2E.IsCameron (GalLab f ℓ) m k r) (h5 : 5 ≤ m) :
    ∃ gens, (cameronPolyProgWith ops stage nf progT progR progL f a).run O = some gens ∧
      genGroup gens = GalLab f ℓ := by
  have : MulAction.IsPreprimitive (GalLab f ℓ) (Fin f.natDegree) := (isPrimitiveGal_iff ℓ).1 hprim
  have : MulAction.IsPreprimitive (galPermGroup (fQ f) ℂ ℓ) (Fin f.natDegree) :=
    (isPrimitiveGal_iff ℓ).1 hprim
  have hIM := imrichMiller_of_E2E hLit.imrichMiller
  have hSab := sabidussi_of_E2E hLit.sabidussi
  have hr : 1 ≤ r := hCam.2.2.1
  obtain ⟨hk, hm, h11, ι₀, hbase0, htop0⟩ := isCameron_of_E2E hCam
  have haut := actVia_mem_aut ι₀ htop0
  have htt : ∀ c c' : Fin r, ∃ w : Wr m r, actVia ι₀ w ∈ GalLab f ℓ ∧ w.right c = c' := fun c c' => by
    obtain ⟨w, hw, hwc⟩ := (ProductStructure.topTransitive_pull (Γ := gammaJ ι₀)
      ⟨m, k, r, gammaJIso ι₀⟩ hIM hk hm (GalLab f ℓ) haut) c c'
    exact ⟨w, hw, hwc⟩
  obtain ⟨x, y, -, -, -, -, hxy, -⟩ := johnsonPow_edge_nonedge hk hm hr h11
  have hω : (gammaJ ι₀).Adj (ι₀.symm x) (ι₀.symm y) := by
    change (johnsonPow (Fin m) k r).Adj (ι₀ (ι₀.symm x)) (ι₀ (ι₀.symm y))
    simpa using hxy
  set orb := (progT f a 2).run O
  set x₀ := pairEmb _ _ hω.ne
  have hsame : SameBlock orb x₀ x₀ :=
    (hT f a ℓ 2 hg x₀ x₀).2 ⟨1, (GalLab f ℓ).one_mem, Function.Embedding.ext fun _ => rfl⟩
  have hΓ := orbitGraph_eq_gammaJ (hT f a ℓ 2 hg) ι₀ hk hm h5 hbase0 htop0 htt hω hsame
  have hconn : (orbitGraphData orb x₀).toGraph.Connected := by rw [hΓ]; exact gammaJ_connected ι₀ (by omega)
  obtain ⟨hprime, e, he⟩ := hO.fhs (orbitGraphData orb x₀) hconn
  obtain ⟨S, hSsome, hSm, hSk, hSr⟩ := structOfC_complete hSab hconn hprime he
    ((isoOfEq hΓ).trans (gammaJIso ι₀)) hk hm h5 h11 (by omega)
  have hpass : Wr.altBase S.m S.r ≤ S.pull (galPermGroup (fQ f) ℂ ℓ) := by
    obtain ⟨m', k', r', ιS⟩ := S; dsimp only at hSm hSk hSr ⊢; subst hSm hSk hSr
    exact cameronBranch_passes hIM hk hm hbase0 ((isoOfEq hΓ).symm.trans ιS)
  have hG : ∀ g ∈ galPermGroup (fQ f) ℂ ℓ, ∀ ω ω',
      (orbitGraphData orb x₀).toGraph.Adj (g ω) (g ω') ↔ (orbitGraphData orb x₀).toGraph.Adj ω ω' :=
    fun g hg_mem ω ω' => orbitGraph_invariant (G := GalLab f ℓ) (hT f a ℓ 2 hg) x₀ g hg_mem ω ω'
  obtain ⟨gens₀, hgens₀⟩ := structPolyProgWith_complete hO hAut hLit hPrimLit hops hT hR hL hg S hG
    (hSk ▸ hk) (by rw [hSk, hSm]; exact hm) (hSm ▸ h5) (by rw [hSr]; omega) hpass
  have hp_mem : (⟨x₀, S⟩ : Σ x : Fin 2 ↪ Fin f.natDegree, ProductStructure (orbitGraphData orb x).toGraph) ∈
      sortByR ((structList orb).run O) := by
    rw [sortByR, List.mem_mergeSort]; exact mem_structList_iff.2 hSsome
  obtain ⟨gens, hrun_out⟩ := firstSomeM_isSome
    (g := fun p => structPolyProgWith ops stage nf progT progR progL p.2 a) hp_mem hgens₀
  have hrun_cam : (cameronPolyProgWith ops stage nf progT progR progL f a).run O = some gens := by
    unfold cameronPolyProgWith; simp only [Prog.run_bind]; exact hrun_out
  exact ⟨gens, hrun_cam, cameronPolyProgWith_sound hO hAut hLit hPrimLit hops hT hR hL hg hprim hrun_cam⟩

theorem cameronPolyProgWith_complete_pa {O : GOracle} (hO : Level0Spec O)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : CameronWreathSpec O stage nf ops)
    {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : TupSpecO O progT) (hR : ResSpecO O progR) (hL : LanSepSpecO O progL)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    (hprim : IsPrimitiveGal f) (hPA : IsPAType (GalLab f ℓ)) (hCam : IsCameronGroup (GalLab f ℓ)) :
    ∃ gens, (cameronPolyProgWith ops stage nf progT progR progL f a).run O = some gens := by
  obtain ⟨m, k, r, hC⟩ := hCam
  have h5 : 5 ≤ m := five_le_m_of_isPAType_isCameron hPA hC
  exact ⟨_, (cameronPolyProgWith_complete hO hAut hLit hPrimLit hops hT hR hL hg hprim hC h5).choose_spec.1⟩

end Completeness

section Cost

private noncomputable def PhiSPoly (KR KL KT K0 Kc2 Kse Kres T : ℕ) : ℕ :=
  (2 * T ^ 5 + 2) * cbd KR (Aθ T) + ((2 * T ^ 3 + 2) * cbd KR (Aη T) +
  (cbd K0 (cbd KR (Aθ T)) + (cbd K0 (cbd KR (Aη T)) +
  (cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) +
  (cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) +
  (cbd KL (1 + cbd KR (Aθ T)) + ((4 * T ^ 2 + 1) * cbd KR (Au T) +
  (cbd KL (2 + cbd KR (Au T)) + cbd K0 (cbd KR (Au T)) +
  cbd Kc2 (T ^ 2 + cbd KR (Au T)) + cbd Kres (cbd KR (Au T)) +
  (T * (cbd Kres (cbd KR (Au T)) + 1) + 1) * (K0 * 3 ^ K0) +
  cbd Kse (T + cbd KR (Aη T))))))))))

private lemma isPolyB_PhiSPoly (KR KL KT K0 Kc2 Kse Kres : ℕ) :
    IsPolyB (PhiSPoly KR KL KT K0 Kc2 Kse Kres) := by
  have hB : IsPolyB Bp := ((IsPolyB.const 4).mul (IsPolyB.id.pow 5)).of_le fun _ _ => le_rfl
  have hAθ : IsPolyB Aθ := ((((IsPolyB.id.add IsPolyB.id).add (IsPolyB.id.mul IsPolyB.id)).add
    ((IsPolyB.id.mul IsPolyB.id).mul ((IsPolyB.const 54).mul (hB.pow 4))))).of_le fun _ _ => le_rfl
  have hAη : IsPolyB Aη := (((IsPolyB.id.add IsPolyB.id).add IsPolyB.id).add
    (IsPolyB.id.mul ((IsPolyB.const 260).mul (hB.pow 7)))).of_le fun _ _ => le_rfl
  have hAu : IsPolyB Au := (((IsPolyB.id.add IsPolyB.id).add (IsPolyB.id.mul (IsPolyB.const 2))).add
    ((IsPolyB.id.mul (IsPolyB.const 2)).mul ((IsPolyB.const 400).mul (hB.pow 7)))).of_le fun _ _ => le_rfl
  have hRθ := hAθ.cbd KR; have hRη := hAη.cbd KR; have hRu := hAu.cbd KR
  have hP5 : IsPolyB fun T => 2 * T ^ 5 + 2 := ((IsPolyB.const 2).mul (IsPolyB.id.pow 5)).add (IsPolyB.const 2)
  have hP3 : IsPolyB fun T => 2 * T ^ 3 + 2 := ((IsPolyB.const 2).mul (IsPolyB.id.pow 3)).add (IsPolyB.const 2)
  have hP2 : IsPolyB fun T => 4 * T ^ 2 + 1 := ((IsPolyB.const 4).mul (IsPolyB.id.pow 2)).add (IsPolyB.const 1)
  have hTθ : IsPolyB fun T => cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) :=
    (((hRθ.add (IsPolyB.const 1)).pow 6).add hRθ).cbd KT
  have hL1 : IsPolyB fun T => cbd KL (1 + cbd KR (Aθ T)) := ((IsPolyB.const 1).add hRθ).cbd KL
  have hL2 : IsPolyB fun T => cbd KL (2 + cbd KR (Au T)) := ((IsPolyB.const 2).add hRu).cbd KL
  have hFU : IsPolyB fun T => cbd K0 (cbd KR (Au T)) := hRu.cbd K0
  have hC2 : IsPolyB fun T => cbd Kc2 (T ^ 2 + cbd KR (Au T)) := ((IsPolyB.id.pow 2).add hRu).cbd Kc2
  have hRes : IsPolyB fun T => cbd Kres (cbd KR (Au T)) := hRu.cbd Kres
  have hLin : IsPolyB fun T => (T * (cbd Kres (cbd KR (Au T)) + 1) + 1) * (K0 * 3 ^ K0) :=
    (((IsPolyB.id.mul (hRes.add (IsPolyB.const 1))).add (IsPolyB.const 1)).mul (IsPolyB.const (K0 * 3 ^ K0)))
  have hSE : IsPolyB fun T => cbd Kse (T + cbd KR (Aη T)) := (IsPolyB.id.add hRη).cbd Kse
  exact ((hP5.mul hRθ).add ((hP3.mul hRη).add ((hRθ.cbd K0).add ((hRη.cbd K0).add (hTθ.add
    (hTθ.add (hL1.add ((hP2.mul hRu).add (hL2.add hFU |>.add hC2 |>.add hRes |>.add hLin |>.add hSE)))))))))
    |>.of_le fun _ _ => le_rfl

private lemma cost_structPolyProgWith_le {O : GOracle}
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    {progT : TupProg} {progR : ResProg} {progL : LanProg}
    {KR KL KT K0 Kc2 Kse Kres : ℕ}
    (hRK : ∀ (g : ℤ[X]) b N (E : Fin N → SLP g.natDegree) H c, (progR g b N E).run O = some (H, c) →
      polySize H + approxListSize c ≤ KR * (g.natDegree + inSize g b + N + ∑ j, slpMeasure (E j) + 2) ^ KR)
    (hRc : ∀ (g : ℤ[X]) b N (E : Fin N → SLP g.natDegree), (progR g b N E).cost O ≤
      KR * (g.natDegree + inSize g b + N + ∑ j, slpMeasure (E j) + 2) ^ KR)
    (hLc : ∀ g b c, (progL g b c).cost O ≤ KL * (c + inSize g b + 2) ^ KL)
    (hTc : ∀ t ≤ 6, ∀ g b, (progT g b t).cost O ≤ KT * (g.natDegree ^ t + inSize g b + 2) ^ KT)
    (h0 : ∀ q, O.cost q ≤ K0 * (q.size + 2) ^ K0)
    (hc2c : ∀ (U : ℤ[X]) bU r, r ≤ U.natDegree →
      (ops.c2TopGalP stage nf U bU r).cost O ≤ Kc2 * (2 ^ r + inSize U bU + 2) ^ Kc2)
    (hsec : ∀ (g : ℤ[X]) bg r, r ≤ g.natDegree →
      (ops.singleExpGalP stage nf g bg r).cost O ≤ Kse * (2 ^ r + inSize g bg + 2) ^ Kse)
    (hresc : ∀ (H : ℤ[X]) b N,
      (CartProdCore.resFactorWithOrbitsP H b N).cost O ≤ cbd Kres (inSize H b) ∧
      (((CartProdCore.resFactorWithOrbitsP H b N).run O).map fun p => p.2.length).sum +
        ((CartProdCore.resFactorWithOrbitsP H b N).run O).length +
        (((CartProdCore.resFactorWithOrbitsP H b N).run O).map fun p => polySize p.1).sum ≤ cbd Kres (inSize H b))
    {f : ℤ[X]} {Γ : SimpleGraph (Fin f.natDegree)} (S : ProductStructure Γ) (a : List (ℚ × ℚ))
    (hk : 1 ≤ S.k) (hm : 2 * S.k < S.m) (h5 : 5 ≤ S.m) (hr : 0 < S.r) :
    (structPolyProgWith ops stage nf progT progR progL S a).cost O ≤
      PhiSPoly KR KL KT K0 Kc2 Kse Kres (inSize f a + 2) := by
  set T := inSize f a + 2 with hT
  have hin := inSize_ge f a
  have hrn := r_le_card hk hm h5 hr
  have hmn := m_le_card hk hm h5 hr
  have hT1 : 1 ≤ T := by omega
  have hT2 : 2 ≤ T := by omega
  have hnT : f.natDegree ≤ T := by omega
  have hrT : S.r ≤ T := by omega
  have hmT : S.m ≤ T := by omega
  have hT5 : T ≤ T ^ 5 := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT35 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hT25 : 4 * T ^ 2 + 1 ≤ 4 * T ^ 5 := by
    have h4T3 : 4 ≤ T ^ 3 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ T ^ 2 := Nat.pow_le_pow_left hT2 2
        _ = T ^ 2 * 1 := (mul_one _).symm
        _ ≤ T ^ 2 * T := Nat.mul_le_mul_left _ hT1
        _ = T ^ 3 := by ring
    have h4T2 : 4 * T ^ 2 ≤ T ^ 5 := by
      calc 4 * T ^ 2 = T ^ 2 * 4 := mul_comm _ _
        _ ≤ T ^ 2 * T ^ 3 := Nat.mul_le_mul_left _ h4T3
        _ = T ^ 5 := by ring
    have h1T5 : 1 ≤ T ^ 5 := Nat.one_le_pow 5 T hT1
    omega
  have hB1 : 1 ≤ Bp T := by unfold Bp; omega
  have hBn : f.natDegree ≤ Bp T := by unfold Bp; omega
  have hBm : S.m ≤ Bp T := by unfold Bp; omega
  have hL0 : 2 * f.natDegree * (S.r * S.m).choose 2 + 2 ≤ 2 * T ^ 5 + 2 := by
    have h1 : (S.r * S.m).choose 2 ≤ (T * T) ^ 2 :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.mul_le_mul hrT hmT) 2)
    have h2 : 2 * f.natDegree * (S.r * S.m).choose 2 ≤ 2 * T * (T * T) ^ 2 := Nat.mul_le_mul (by omega) h1
    have h3 : 2 * T * (T * T) ^ 2 = 2 * T ^ 5 := by ring
    omega
  have hL1 : 2 * S.m * S.r.choose 2 + 2 ≤ 2 * T ^ 3 + 2 := by
    have h1 : S.r.choose 2 ≤ T ^ 2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hrT 2)
    have h2 : 2 * S.m * S.r.choose 2 ≤ 2 * T * T ^ 2 := Nat.mul_le_mul (by omega) h1
    have h3 : 2 * T * T ^ 2 = 2 * T ^ 3 := by ring
    omega
  have hL2 : (2 * S.r) ^ 2 + 1 ≤ 4 * T ^ 2 + 1 := by
    have h1 : (2 * S.r) ^ 2 ≤ (2 * T) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (2 * T) ^ 2 = 4 * T ^ 2 := by ring
    omega
  have hθarg : ∀ c₀, c₀ ≤ Bp T → f.natDegree + inSize f a + S.r * S.m +
      ∑ j, slpMeasure (thetaSLP S c₀ j) ≤ Aθ T := fun c₀ hc => by
    have h1 := sum_slpMeasure_thetaSLP_le S hB1 hBn hc
    have h2 : S.r * S.m ≤ T * T := Nat.mul_le_mul hrT hmT
    have h3 := Nat.mul_le_mul_right (54 * Bp T ^ 4) h2
    unfold Aθ; omega
  have hηarg : ∀ c₀ c₁, c₀ ≤ Bp T → c₁ ≤ Bp T → f.natDegree + inSize f a + S.r +
      ∑ c, slpMeasure (etaSLP S c₀ c₁ c) ≤ Aη T := fun c₀ c₁ hc hc' => by
    have h1 := sum_slpMeasure_etaSLP_le S hB1 hBn hc hc' hBm
    have h3 := Nat.mul_le_mul_right (260 * Bp T ^ 7) hrT
    unfold Aη; omega
  have huarg : ∀ c₀ c₁ (l : ℕ), c₀ ≤ Bp T → c₁ ≤ Bp T → l ≤ Bp T →
      f.natDegree + inSize f a + S.r * 2 + ∑ j, slpMeasure (uSLP S c₀ c₁ l j) ≤ Au T := fun c₀ c₁ l hc hc' hl => by
    have h1 := sum_slpMeasure_uSLP_le S hB1 hBn hc hc' (l := (l : ℤ))
      (by rw [Int.natAbs_natCast]; exact hl) hBm
    have h2 : S.r * 2 ≤ T * 2 := Nat.mul_le_mul_right 2 hrT
    have h3 := Nat.mul_le_mul_right (400 * Bp T ^ 7) h2
    unfold Au; omega
  have hθrun : ∀ c₀ H b, (thetaLoop S progR a).run O = some (c₀, H, b) →
      c₀ ≤ Bp T ∧ polySize H + approxListSize b ≤ cbd KR (Aθ T) := fun c₀ H b h => by
    obtain ⟨c₀', hmem, h'⟩ := firstSomeM_eq_some h
    obtain ⟨rfl, hrun⟩ := tagSome_eq_some h'
    have hc : c₀ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
    exact ⟨hc, (hRK _ _ _ _ _ _ hrun).trans (cbd_mono KR (hθarg c₀ hc))⟩
  have hηrun : ∀ c₀, c₀ ≤ Bp T → ∀ c₁ Hη bη, (etaLoop S progR a c₀).run O = some (c₁, Hη, bη) →
      c₁ ≤ Bp T ∧ polySize Hη + approxListSize bη ≤ cbd KR (Aη T) := fun c₀ hc₀ c₁ Hη bη h => by
    obtain ⟨c₁', hmem, h'⟩ := firstSomeM_eq_some h
    obtain ⟨rfl, hrun⟩ := tagSome_eq_some h'
    have hc : c₁ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
    exact ⟨hc, (hRK _ _ _ _ _ _ hrun).trans (cbd_mono KR (hηarg c₀ c₁ hc₀ hc))⟩
  have hUrun : ∀ c₀ c₁, c₀ ≤ Bp T → c₁ ≤ Bp T → ∀ U bU,
      (uLoop S progR a c₀ c₁).run O = some (U, bU) → polySize U + approxListSize bU ≤ cbd KR (Au T) :=
    fun c₀ c₁ hc₀ hc₁ U bU h => by
      obtain ⟨l, hmem, hrun⟩ := firstSomeM_eq_some h
      have hl : l ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
      exact (hRK _ _ _ _ _ _ hrun).trans (cbd_mono KR (huarg c₀ c₁ l hc₀ hc₁ hl))
  have hcθ : (thetaLoop S progR a).cost O ≤ (2 * T ^ 5 + 2) * cbd KR (Aθ T) := by
    refine (cost_firstSomeM_le O _ _ (c := cbd KR (Aθ T)) fun c₀ hmem => ?_).trans ?_
    · rw [cost_tagSome]; have hc : c₀ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
      exact (hRc _ _ _ _).trans (cbd_mono KR (hθarg c₀ hc))
    · rw [List.length_range]; exact Nat.mul_le_mul_right _ hL0
  have hcη : ∀ c₀, c₀ ≤ Bp T → (etaLoop S progR a c₀).cost O ≤ (2 * T ^ 3 + 2) * cbd KR (Aη T) :=
    fun c₀ hc₀ => (cost_firstSomeM_le O _ _ (c := cbd KR (Aη T)) fun c₁ hmem => by
      rw [cost_tagSome]; have hc : c₁ ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
      exact (hRc _ _ _ _).trans (cbd_mono KR (hηarg c₀ c₁ hc₀ hc))).trans
      (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hL1)
  have hcU : ∀ c₀ c₁, c₀ ≤ Bp T → c₁ ≤ Bp T →
      (uLoop S progR a c₀ c₁).cost O ≤ (4 * T ^ 2 + 1) * cbd KR (Au T) :=
    fun c₀ c₁ hc₀ hc₁ => (cost_firstSomeM_le O _ _ (c := cbd KR (Au T)) fun l hmem => by
      have hl : l ≤ Bp T := by have := List.mem_range.1 hmem; unfold Bp; omega
      exact (hRc _ _ _ _).trans (cbd_mono KR (huarg c₀ c₁ l hc₀ hc₁ hl))).trans
      (by rw [List.length_range]; exact Nat.mul_le_mul_right _ hL2)
  unfold structPolyProgWith PhiSPoly
  refine cost_optBind_le hcθ fun ⟨c₀, H, b⟩ hθ => ?_
  obtain ⟨hc₀, hHsz⟩ := hθrun c₀ H b hθ
  have hpH := polySize_ge H
  dsimp only
  refine (cost_optBind_le (hcη c₀ hc₀) fun ⟨c₁, Hη, bη⟩ hη => ?_)
  obtain ⟨hc₁, hHηsz⟩ := hηrun c₀ hc₀ c₁ Hη bη hη
  have hFθ : O.cost (.factorQ H) ≤ cbd K0 (cbd KR (Aθ T)) :=
    (h0 _).trans (cbd_mono K0 (by show polySize H ≤ _; omega))
  have hFη : O.cost (.factorQ Hη) ≤ cbd K0 (cbd KR (Aη T)) :=
    (h0 _).trans (cbd_mono K0 (by show polySize Hη ≤ _; omega))
  have hT1c : (progT H b (tA S.m)).cost O ≤ cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) := by
    refine (hTc _ (tA_le S.m) H b).trans (cbd_mono KT ?_)
    have := pow_le_succ_pow_six (tA_le S.m) (show H.natDegree ≤ cbd KR (Aθ T) by omega)
    unfold inSize; omega
  have hT2c : (progT H b 5).cost O ≤ cbd KT ((cbd KR (Aθ T) + 1) ^ 6 + cbd KR (Aθ T)) := by
    refine (hTc 5 (by norm_num) H b).trans (cbd_mono KT ?_)
    have := pow_le_succ_pow_six (by norm_num : 5 ≤ 6) (show H.natDegree ≤ cbd KR (Aθ T) by omega)
    unfold inSize; omega
  dsimp only
  refine cost_bind_le (by rw [cost_askFactorQ]; exact hFθ) ?_
  refine cost_bind_le (by rw [cost_askFactorQ]; exact hFη) ?_
  refine cost_bind_le hT1c ?_
  refine cost_bind_le hT2c ?_
  by_cases hif : ((askFactorQ H).run O).length = 1 ∧ ((askFactorQ Hη).run O).length = 1 ∧
      TestA S H (tA S.m) ((progT H b (tA S.m)).run O) ∧ TestB S H ((progT H b 5).run O)
  · rw [ite_eq_left hif]
    by_cases hr1 : S.r ≤ 1
    · rw [ite_eq_left hr1]
      refine cost_bind_le ((hLc H b 1).trans
        (cbd_mono KL (show 1 + inSize H b ≤ 1 + cbd KR (Aθ T) by unfold inSize; omega))) ?_
      split
      · refine (cost_optBind_le (c₂ := cbd KL (2 + cbd KR (Au T))) (hcU c₀ c₁ hc₀ hc₁)
          fun ⟨U, bU⟩ hU => ?_).trans (by omega)
        have hUsz := hUrun c₀ c₁ hc₀ hc₁ U bU hU
        exact (cost_optBind_le (c₂ := 0)
          ((hLc U bU 2).trans (cbd_mono KL
            (show 2 + inSize U bU ≤ 2 + cbd KR (Au T) by unfold inSize; omega)))
          fun _ _ => by simp).trans (by omega)
      · simp
    · rw [ite_eq_right hr1]
      refine (cost_optBind_le (c₂ := cbd K0 (cbd KR (Au T)) + (cbd Kc2 (T ^ 2 + cbd KR (Au T)) +
          (cbd Kres (cbd KR (Au T)) + ((T * (cbd Kres (cbd KR (Au T)) + 1) + 1) * (K0 * 3 ^ K0) +
            cbd Kse (T + cbd KR (Aη T)))))) (hcU c₀ c₁ hc₀ hc₁)
          fun ⟨U, bU⟩ hU => ?_).trans (by omega)
      have hUsz := hUrun c₀ c₁ hc₀ hc₁ U bU hU
      have hfU0 : (askFactorQ U).cost O ≤ cbd K0 (cbd KR (Au T)) := by
        rw [cost_askFactorQ]
        exact (h0 _).trans (cbd_mono K0 (by show polySize U ≤ _; omega))
      refine cost_bind_le hfU0 ?_
      by_cases hguard : U.natDegree = S.r * 2 ∧ 2 ^ S.r ≤ f.natDegree
      · rw [dite_eq_left hguard]
        have h2r_le : 2 ^ S.r ≤ T := hguard.2.trans hnT
        by_cases hfU : ((askFactorQ U).run O).length = 1
        · rw [ite_eq_left hfU]
          have hc2 : (ops.c2TopGalP stage nf U bU (2 * S.r)).cost O ≤
              cbd Kc2 (T ^ 2 + cbd KR (Au T)) := by
            refine (hc2c U bU (2 * S.r) (by omega)).trans ?_
            have h22 : 2 ^ (2 * S.r) ≤ T ^ 2 := by
              have : 2 ^ (2 * S.r) = (2 ^ S.r) ^ 2 := by rw [Nat.mul_comm 2 S.r, pow_mul]
              rw [this]; exact Nat.pow_le_pow_left h2r_le 2
            exact cbd_mono Kc2 (by unfold inSize; omega)
          exact (cost_optBind_le (c₂ := 0) hc2 (fun _ _ => by simp)).trans (by omega)
        · rw [ite_eq_right hfU]
          by_cases hηdeg : Hη.natDegree = S.r
          · rw [dite_eq_left hηdeg]
            have hresInner : cbd Kres (inSize U bU) ≤ cbd Kres (cbd KR (Au T)) :=
              cbd_mono Kres (by unfold inSize; omega)
            refine le_trans (cost_bind_le (c₁ := cbd Kres (cbd KR (Au T)))
              (c₂ := (T * (cbd Kres (cbd KR (Au T)) + 1) + 1) * (K0 * 3 ^ K0) +
                cbd Kse (T + cbd KR (Aη T)))
              ((hresc U bU (S.r * 2)).1.trans hresInner) ?_) (by omega)
            cases hhd : ((CartProdCore.resFactorWithOrbitsP U bU (S.r * 2)).run O).head? with
            | none => simp
            | some p =>
              dsimp only
              rw [Prog.cost_bind]
              have hp_mem : p ∈ (CartProdCore.resFactorWithOrbitsP U bU (S.r * 2)).run O :=
                List.mem_of_head? hhd
              have hp_len : p.2.length ≤ cbd Kres (cbd KR (Au T)) :=
                (List.le_sum_of_mem (List.mem_map_of_mem hp_mem)).trans
                  (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _)
                    (Nat.le_trans (Nat.le_add_right _ _) (hresc U bU (S.r * 2)).2)) hresInner)
              have hmul : S.r * (p.2.length + 1) ≤ T * (cbd Kres (cbd KR (Au T)) + 1) :=
                Nat.mul_le_mul hrT (by omega)
              have hlin : (stepsLinP (S.r * (p.2.length + 1) + 1)).cost O ≤
                  (T * (cbd Kres (cbd KR (Au T)) + 1) + 1) * (K0 * 3 ^ K0) :=
                (cost_stepsLinP h0 _).trans (Nat.mul_le_mul_right _ (by omega))
              have htail : (if validSectionB1 S.r p.2 then
                  optBind (ops.singleExpGalP stage nf Hη bη S.r) (fun gη =>
                    pure (some (outGens S U (liftSectionList S.r p.2 hηdeg hguard.1 gη))))
                  else pure none).cost O ≤ cbd Kse (T + cbd KR (Aη T)) := by
                split_ifs
                · have hse : (ops.singleExpGalP stage nf Hη bη S.r).cost O ≤
                      cbd Kse (T + cbd KR (Aη T)) :=
                    (hsec Hη bη S.r (by omega)).trans (cbd_mono Kse (by unfold inSize; omega))
                  exact (cost_optBind_le (c₂ := 0) hse (fun _ _ => by simp)).trans (by omega)
                · simp
              exact Nat.add_le_add hlin htail
          · rw [dite_eq_right hηdeg]; simp
      · rw [dite_eq_right hguard]; simp
  · rw [ite_eq_right hif]; simp

theorem cameronPolyProgWith_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    {stage : RootStageProg} {nf : NFSubProg} {ops : PAWreathLiftOps}
    (hops : CameronWreathCostSpec O stage nf ops)
    {progT : TupProg} {progR : ResProg} {progL : LanProg}
    (hT : IsResolventTupleOrbitsAlg progT)
    (hR : IsLabelledResolventAlg progR)
    (hL : IsLandauLabSepAlg progL) :
    ∃ K : ℕ, ∀ f a, (cameronPolyProgWith ops stage nf progT progR progL f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨KR, hRK, hRc⟩ := (hR O hO).2 hA
  obtain ⟨KL, -, hLc⟩ := (hL O hO).2 hA
  choose KTf hKTf using (hT O hO).2 hA
  set KT := ∑ t ∈ Finset.range 7, KTf t
  have hTc : ∀ t ≤ 6, ∀ g b, (progT g b t).cost O ≤ KT * (g.natDegree ^ t + inSize g b + 2) ^ KT :=
    fun t ht g b => (hKTf t g b).trans (cbd_le_cbd (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (by omega))))
  obtain ⟨K0, h0⟩ := hO.cost
  obtain ⟨Kc2, hc2c⟩ := hops.c2Top_cost
  obtain ⟨Kse, hsec⟩ := hops.singleExp_cost
  obtain ⟨Kres, hresc⟩ := CartProdCore.resFactorWithOrbitsP_cost hO hA
  obtain ⟨Kφ, hφ⟩ := isPolyB_PhiSPoly KR KL KT K0 Kc2 Kse Kres
  obtain ⟨P, hP⟩ : IsPolyB fun X => cbd KT (X ^ 2 + X) + X * X * cbd K0 (X * X + 1) :=
    ((IsPolyB.id.pow 2).add IsPolyB.id |>.cbd KT).add
      ((IsPolyB.id.mul IsPolyB.id).mul (((IsPolyB.id.mul IsPolyB.id).add (IsPolyB.const 1)).cbd K0))
  let Q : ℕ → ℕ := fun X => P * X ^ P + X * X * (Kφ * X ^ Kφ)
  have hQ : IsPolyB Q := ((IsPolyB.const P).mul (IsPolyB.id.pow P)).add
    ((IsPolyB.id.mul IsPolyB.id).mul ((IsPolyB.const Kφ).mul (IsPolyB.id.pow Kφ)))
  obtain ⟨K, hK⟩ := hQ
  refine ⟨K, fun f a => ?_⟩
  set X := inSize f a + 2
  have hn := inSize_ge f a
  have hX1 : 1 ≤ X := by omega
  have hnX : f.natDegree ≤ X := by omega
  have h1 : (progT f a 2).cost O ≤ cbd KT (f.natDegree ^ 2 + inSize f a) := hTc 2 (by norm_num) f a
  have h2 := cost_structList_le h0 ((progT f a 2).run O)
  have he1 : cbd KT (f.natDegree ^ 2 + inSize f a) ≤ cbd KT (X ^ 2 + X) :=
    cbd_mono KT (by have := Nat.pow_le_pow_left hnX 2; omega)
  have he2 : f.natDegree * f.natDegree * cbd K0 (f.natDegree * f.natDegree + 1) ≤
      X * X * cbd K0 (X * X + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul hnX hnX) (cbd_mono K0 (by have := Nat.mul_le_mul hnX hnX; omega))
  have hfix : (progT f a 2).cost O + (structList ((progT f a 2).run O)).cost O ≤ P * X ^ P :=
    (Nat.add_le_add (h1.trans he1) (h2.trans he2)).trans (hP X hX1)
  have hfs : (firstSomeM (fun S => structPolyProgWith ops stage nf progT progR progL S.2 a)
      (sortByR ((structList ((progT f a 2).run O)).run O))).cost O ≤ X * X * (Kφ * X ^ Kφ) := by
    refine (cost_firstSomeM_le O _ _ (c := Kφ * X ^ Kφ) fun p hp => ?_).trans
      (Nat.mul_le_mul_right _ ((length_sortByR_le O _).trans (Nat.mul_le_mul hnX hnX)))
    obtain ⟨hm, hk, h5, -, hr⟩ := mem_sortByR hp
    exact (cost_structPolyProgWith_le hRK hRc hLc hTc h0 hc2c hsec hresc p.2 a hk hm h5 hr).trans
      (hφ X hX1)
  unfold cameronPolyProgWith
  rw [Prog.cost_bind, Prog.cost_bind, ← add_assoc]
  exact (Nat.add_le_add hfix hfs).trans (hK X hX1)

/-- `IsPABranchAlg (fun f ℓ => IsCameronGroup (GalLab f ℓ))` contract for `cameronPolyProgWith`. -/
theorem cameronPolyProgWith_isPABranchAlg (ops : PAWreathLiftOps)
    (stage : RootStageProg) (nf : NFSubProg)
    (hcor : ∀ O, Level0Spec O → PrimitiveLiterature → CameronWreathSpec O stage nf ops)
    (hcost : ∀ O, Level0Spec O → AnsSizeBound O → CameronWreathCostSpec O stage nf ops)
    (progT : TupProg) (progR : ResProg) (progL : LanProg)
    (hT : IsResolventTupleOrbitsAlg progT)
    (hR : IsLabelledResolventAlg progR)
    (hL : IsLandauLabSepAlg progL) :
    IsPABranchAlg (fun f ℓ => IsCameronGroup (GalLab f ℓ))
      (cameronPolyProgWith ops stage nf progT progR progL) := by
  intro O hO
  have hTO : TupSpecO O progT := fun f a ℓ t hg => ((hT O hO).1 f a ℓ t hg).2
  have hRO : ResSpecO O progR := (hR O hO).1
  have hLO : LanSepSpecO O progL := (hL O hO).1
  refine ⟨fun hAut hLit hPrimLit f a ℓ hg hprim =>
    ⟨fun gens hrun => cameronPolyProgWith_sound hO hAut hLit hPrimLit (hcor O hO hPrimLit)
        hTO hRO hLO hg hprim hrun,
     fun hPA hCam => cameronPolyProgWith_complete_pa hO hAut hLit hPrimLit (hcor O hO hPrimLit)
        hTO hRO hLO hg hprim hPA hCam⟩,
    fun hA => cameronPolyProgWith_cost hO hA (hcost O hO hA) hT hR hL⟩

end Cost

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvRecHelpers
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPLeaf
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvSLPStep1

/-!
# Branch Specifications and Helpers for `ConstructInv` (`SubgroupInvSLPBranch`)

Provides:
1. `ConstructInvPerfInput`: bundled invariant at the perfect-core level `(G, M₁, pts)`.
2. `branch_Kblk_giant_idx`, `step2_Mamb_invariant`, `step2_rec_meas_le`: algebraic and
   measure/index preservation lemmas for the leaf (`K_blk ≤ M₁`) and Step-2 (`K_blk ≰ M₁`) branches.
3. `constructInvStep2BodyP`, `constructInvLeafBranch_mb_none`, `constructInvLeafBranch_kblk_le`,
   and `constructInvStep2Branch_spec`: branch correctness and cost theorems consumed by the fueled
   recursion in `SubgroupInvSLP`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators SimpleQuotients Polynomial
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core
open GaloisGroups.E2E.Primitive.OuterShared
open scoped commutatorElement

section InputAndArithmetic

/-- Input invariant for the fueled recursive engine `constructInvPerfAuxP` on `(gGens, m1Gens, pts)`:
- `gGens, m1Gens` generate `M₁ ≤ G ≤ GalLab f ℓ` with `[G : M₁] = m ≥ 5`, length `≤ n ^ 2`;
- `pts` is a `Nodup` `G`-invariant subset of `Fin n` with `m ≤ |pts|`;
- `M₁.relIndex (GalLab f ℓ) * 6 ^ (2 * pts.length) ≤ M_amb`;
- there exists `M ≤ M₁` normal in `G` with `G ⊓ fixKer (.star pts) ≤ M` and a surjective
  homomorphism `φ : G →* alternatingGroup (Fin m)` with `φ.ker = M.subgroupOf G`. -/
def ConstructInvPerfInput (f : ℤ[X]) (ℓ : Labelling f) (M_amb m : ℕ)
    (gGens m1Gens : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree)) : Prop :=
  let G := genGroup gGens
  let M₁ := genGroup m1Gens
  pts.Nodup ∧ 5 ≤ m ∧ m ≤ pts.length ∧
  gGens.length ≤ f.natDegree * f.natDegree ∧
  m1Gens.length ≤ f.natDegree * f.natDegree ∧
  G ≤ GalLab f ℓ ∧ M₁ ≤ G ∧ M₁.relIndex G = m ∧
  (∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts) ∧
  M₁.relIndex (GalLab f ℓ) * 6 ^ (2 * pts.length) ≤ M_amb ∧
  ∃ M : Subgroup (Perm (Fin f.natDegree)),
    M ≤ M₁ ∧
    (∀ a ∈ G, ∀ x ∈ M, a * x * a⁻¹ ∈ M) ∧
    G ⊓ fixKer (.star pts) ≤ M ∧
    ∃ φ : G →* alternatingGroup (Fin m),
      Function.Surjective φ ∧ φ.ker = M.subgroupOf G

lemma constructInvPerfInput_n_pos {f : ℤ[X]} {ℓ : Labelling f} {M_amb m : ℕ}
    {gGens m1Gens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (h : ConstructInvPerfInput f ℓ M_amb m gGens m1Gens pts) :
    5 ≤ pts.length ∧ pts.length ≤ f.natDegree ∧ 0 < f.natDegree := by
  have hm : 5 ≤ pts.length := h.2.1.trans h.2.2.1
  have hn : pts.length ≤ f.natDegree := by
    simpa [Fintype.card_fin] using h.1.length_le_card
  exact ⟨hm, hn, by omega⟩

lemma constructInvPerfInput_M1_gal_le {f : ℤ[X]} {ℓ : Labelling f} {M_amb m : ℕ}
    {gGens m1Gens : List (Perm (Fin f.natDegree))} {pts : List (Fin f.natDegree)}
    (h : ConstructInvPerfInput f ℓ M_amb m gGens m1Gens pts) :
    (genGroup m1Gens).relIndex (GalLab f ℓ) ≤ M_amb := by
  have h1 : 1 ≤ 6 ^ (2 * pts.length) := Nat.one_le_pow _ _ (by omega)
  exact (Nat.le_mul_of_pos_right _ h1).trans h.2.2.2.2.2.2.2.2.2.1

private lemma nat_factorial_injective_of_pos {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (h : a.factorial = b.factorial) : a = b := by
  have hlt : ∀ {x y : ℕ}, 1 ≤ x → x < y → x.factorial < y.factorial := by
    intro x y hx hxy
    have hx1 : 1 ≤ x.factorial := Nat.factorial_pos x
    have hsucc : x.factorial < (x + 1).factorial := by
      rw [Nat.factorial_succ]
      nlinarith only [hx, hx1]
    exact lt_of_lt_of_le hsucc (Nat.factorial_le hxy)
  rcases Nat.lt_trichotomy a b with hab | rfl | hba
  · exact absurd h (hlt ha hab).ne
  · rfl
  · exact absurd h.symm (hlt hb hba).ne

/-- When `K_blk ≤ M`, if the primitive block action `G_B ≤ Perm (Fin d)` contains `A_d`,
simplicity of `A_d` and `A_m` forces `d = m` and `[G_B : M₁_B] = d`. -/
theorem branch_Kblk_giant_idx {n m : ℕ} (hm : 5 ≤ m)
    {pts : List (Fin n)} {B : List (List (Fin n))} (_hd : 2 ≤ B.length)
    {G M₁ M : Subgroup (Perm (Fin n))} (hB : IsPtsBlockSystem pts B G)
    (hGpts : ∀ g ∈ G, ∀ x ∈ pts, g x ∈ pts)
    (_hM₁G : M₁ ≤ G) (hMM₁ : M ≤ M₁) (hM₁_idx : M₁.relIndex G = m)
    (φ : G →* alternatingGroup (Fin m)) (hφ_surj : Function.Surjective φ)
    (hφ_ker : φ.ker = M.subgroupOf G)
    {gBGens m1BGens : List (Perm (Fin B.length))}
    (hBG : genGroup gBGens = (⊤ : Subgroup G).map (induceOnPtsBlocksHom pts B G hB hGpts))
    (hBU : genGroup m1BGens = (M₁.subgroupOf G).map (induceOnPtsBlocksHom pts B G hB hGpts))
    (hK_le_M : (induceOnPtsBlocksHom pts B G hB hGpts).ker.map G.subtype ≤ M)
    (hAG : alternatingGroup (Fin B.length) ≤ genGroup gBGens) :
    (genGroup m1BGens).relIndex (genGroup gBGens) = B.length := by
  classical
  let φ_top := induceOnPtsBlocksHom pts B G hB hGpts
  let G_B := genGroup gBGens
  let M₁_B := genGroup m1BGens
  have hM₁B_idx_m : M₁_B.relIndex G_B = m := by
    let f : G ⧸ M₁.subgroupOf G → G_B ⧸ M₁_B.subgroupOf G_B :=
      Quotient.lift (fun g : G => QuotientGroup.mk (⟨φ_top g, by
        dsimp only [G_B]; rw [hBG]; exact ⟨g, Subgroup.mem_top _, rfl⟩⟩ : G_B)) fun a b hab => by
        apply Quotient.sound'
        rw [QuotientGroup.leftRel_apply]
        have hab' : a⁻¹ * b ∈ M₁.subgroupOf G := QuotientGroup.leftRel_apply.1 hab
        change (φ_top a)⁻¹ * φ_top b ∈ M₁_B
        rw [← map_inv, ← map_mul]
        dsimp only [M₁_B]; rw [hBU]
        exact ⟨a⁻¹ * b, hab', rfl⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun q₁ q₂ h => ?_, fun q => ?_⟩
      · induction q₁ using Quotient.inductionOn' with | _ a =>
        induction q₂ using Quotient.inductionOn' with | _ b =>
        dsimp only [f] at h
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        have h1 : (φ_top a)⁻¹ * φ_top b ∈ M₁_B := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 h)
        dsimp only [M₁_B] at h1; rw [hBU] at h1
        obtain ⟨u, huM₁, hue⟩ := h1
        have hue' : φ_top u = φ_top (a⁻¹ * b) := by
          simpa [map_mul, map_inv] using hue
        have hker : u⁻¹ * (a⁻¹ * b) ∈ φ_top.ker := by
          change φ_top (u⁻¹ * (a⁻¹ * b)) = 1
          rw [map_mul, map_inv, hue', inv_mul_cancel]
        have hM : (u⁻¹ * (a⁻¹ * b)).1 ∈ M := hK_le_M ⟨u⁻¹ * (a⁻¹ * b), hker, rfl⟩
        have heq : a⁻¹ * b = u * (u⁻¹ * (a⁻¹ * b)) := by group
        rw [heq]
        exact (M₁.subgroupOf G).mul_mem huM₁ (hMM₁ hM)
      · induction q using Quotient.inductionOn' with | _ y =>
        have hy : y.1 ∈ (⊤ : Subgroup G).map φ_top := hBG ▸ y.2
        obtain ⟨g, _, hgy⟩ := hy
        exact ⟨QuotientGroup.mk g, congrArg QuotientGroup.mk (Subtype.ext hgy)⟩
    exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm.trans hM₁_idx
  have hK_le_φ : φ_top.ker ≤ φ.ker := fun x hx => by
    rw [hφ_ker]; exact hK_le_M ⟨x, hx, rfl⟩
  have : Nontrivial (Fin m) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  have h2A_m := two_mul_nat_card_alternatingGroup (α := Fin m)
  have hperm_m : Nat.card (Perm (Fin m)) = m.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have h120 : 120 ≤ m.factorial := (by decide : 120 ≤ Nat.factorial 5).trans (Nat.factorial_le hm)
  have hd5 : 5 ≤ B.length := by
    let fQ : G ⧸ φ_top.ker → G ⧸ φ.ker :=
      Quotient.lift (fun g : G => QuotientGroup.mk g) fun a b hab => by
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        exact hK_le_φ (QuotientGroup.leftRel_apply.1 hab)
    have hfQ_surj : Function.Surjective fQ := fun q => by
      induction q using Quotient.inductionOn' with | _ g => exact ⟨QuotientGroup.mk g, rfl⟩
    have hc1 : Nat.card ↥(alternatingGroup (Fin m)) = Nat.card (G ⧸ φ.ker) :=
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv.symm
    have hc2 : Nat.card (G ⧸ φ.ker) ≤ Nat.card (G ⧸ φ_top.ker) :=
      Nat.card_le_card_of_surjective fQ hfQ_surj
    have hc3 : Nat.card (G ⧸ φ_top.ker) = Nat.card ↥φ_top.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange φ_top).toEquiv
    have hran : φ_top.range = G_B := by
      dsimp only [G_B]; rw [hBG]; ext y; simp [φ_top, Subgroup.mem_map]
    have hc4 : Nat.card ↥φ_top.range ≤ Nat.card (Perm (Fin B.length)) := by
      rw [hran]
      simpa [Subgroup.card_top] using Subgroup.card_le_of_le (le_top : G_B ≤ ⊤)
    have hperm : Nat.card (Perm (Fin B.length)) = B.length.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [hperm] at hc4
    have hfac_ge : 60 ≤ B.length.factorial := by omega
    by_contra hlt4
    have hle4 : B.length ≤ 4 := by omega
    have h24 : B.length.factorial ≤ 24 := (Nat.factorial_le hle4).trans (by decide)
    omega
  have : Nontrivial (Fin B.length) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩⟩
  let I : Subgroup G := (alternatingGroup (Fin B.length)).comap φ_top
  have hI_norm : I.Normal := ⟨fun x hx g => by
    change φ_top (g * x * g⁻¹) ∈ alternatingGroup (Fin B.length)
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
      Equiv.Perm.mem_alternatingGroup.1 hx]
    simp⟩
  have hIφ_norm : (I.map φ).Normal := ⟨fun y hy q => by
    rcases hy with ⟨x, hx, rfl⟩
    obtain ⟨g, rfl⟩ := hφ_surj q
    exact ⟨g * x * g⁻¹, hI_norm.conj_mem x hx g, by simp [map_mul, map_inv]⟩⟩
  have hsimp_m := alternatingGroup.isSimpleGroup (by simpa using hm : 5 ≤ Nat.card (Fin m))
  rcases hsimp_m.eq_bot_or_eq_top_of_normal (I.map φ) with hbot | htop
  · exfalso
    have hAd_le_M₁B : alternatingGroup (Fin B.length) ≤ M₁_B := fun σ hσ => by
      obtain ⟨g, _, hgp⟩ := hBG ▸ (hAG hσ)
      have hgI : g ∈ I := by
        change φ_top g ∈ alternatingGroup (Fin B.length)
        rw [hgp]; exact hσ
      have hgm : φ g ∈ I.map φ := ⟨g, hgI, rfl⟩
      rw [hbot, Subgroup.mem_bot] at hgm
      have hgM : g ∈ M.subgroupOf G := hφ_ker ▸ hgm
      rw [← hgp]; dsimp only [M₁_B]; rw [hBU]
      exact ⟨g, hMM₁ hgM, rfl⟩
    let Ad_GB : Subgroup G_B := (alternatingGroup (Fin B.length)).subgroupOf G_B
    let fQ : G_B ⧸ Ad_GB → G_B ⧸ M₁_B.subgroupOf G_B :=
      Quotient.lift QuotientGroup.mk fun a b hab => by
        apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
        change (QuotientGroup.leftRel Ad_GB) a b at hab
        have ha : a⁻¹ * b ∈ Ad_GB := (QuotientGroup.leftRel_apply (s := Ad_GB)).1 hab
        exact hAd_le_M₁B ha
    have hfQ_surj : Function.Surjective fQ := fun q => by
      induction q using Quotient.inductionOn' with | _ a => exact ⟨QuotientGroup.mk a, rfl⟩
    let fSign : G_B ⧸ Ad_GB → ℤˣ :=
      Quotient.lift (fun a : G_B => Equiv.Perm.sign a.1) fun a b hab => by
        change (QuotientGroup.leftRel Ad_GB) a b at hab
        have ha : a⁻¹ * b ∈ Ad_GB := (QuotientGroup.leftRel_apply (s := Ad_GB)).1 hab
        have h1 : Equiv.Perm.sign (a.1⁻¹ * b.1) = 1 := Equiv.Perm.mem_alternatingGroup.1 ha
        rw [map_mul, map_inv] at h1
        exact inv_mul_eq_one.1 h1
    have hfSign_inj : Function.Injective fSign := by
      intro q₁ q₂ hEq
      induction q₁ using Quotient.inductionOn' with | _ a =>
      induction q₂ using Quotient.inductionOn' with | _ b =>
      apply Quotient.sound'; rw [QuotientGroup.leftRel_apply]
      change Equiv.Perm.sign a.1 = Equiv.Perm.sign b.1 at hEq
      change (a.1⁻¹ * b.1) ∈ alternatingGroup (Fin B.length)
      rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hEq, inv_mul_cancel]
    have hidx_le2 : M₁_B.relIndex G_B ≤ 2 := by
      calc M₁_B.relIndex G_B = Nat.card (G_B ⧸ M₁_B.subgroupOf G_B) := rfl
        _ ≤ Nat.card (G_B ⧸ Ad_GB) := Nat.card_le_card_of_surjective fQ hfQ_surj
        _ ≤ Nat.card ℤˣ := Nat.card_le_card_of_injective fSign hfSign_inj
        _ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    omega
  · let φ_I : I →* alternatingGroup (Fin m) := φ.comp I.subtype
    let ψ_I : I →* alternatingGroup (Fin B.length) :=
      { toFun := fun g => ⟨φ_top g.1, g.2⟩
        map_one' := Subtype.ext (map_one φ_top)
        map_mul' := fun a b => Subtype.ext (map_mul φ_top a.1 b.1) }
    have hφI_surj : Function.Surjective φ_I := fun q => by
      obtain ⟨g, hgI, hgq⟩ := htop ▸ Subgroup.mem_top q
      exact ⟨⟨g, hgI⟩, hgq⟩
    have hψI_surj : Function.Surjective ψ_I := fun σ => by
      obtain ⟨g, _, hgp⟩ := hBG ▸ (hAG σ.2)
      exact ⟨⟨g, by change φ_top g ∈ alternatingGroup (Fin B.length); rw [hgp]; exact σ.2⟩,
        Subtype.ext hgp⟩
    have hker_le : ψ_I.ker ≤ φ_I.ker := fun g hg => by
      have hg1 : φ_top g.1 = 1 := congrArg Subtype.val hg
      exact hK_le_φ hg1
    have hmap_norm : (φ_I.ker.map ψ_I).Normal := ⟨fun y hy q => by
      rcases hy with ⟨x, hx, rfl⟩
      obtain ⟨g, rfl⟩ := hψI_surj q
      exact ⟨g * x * g⁻¹, (MonoidHom.normal_ker φ_I).conj_mem x hx g, by simp [map_mul, map_inv]⟩⟩
    have hsimp_d := alternatingGroup.isSimpleGroup (by simpa using hd5 : 5 ≤ Nat.card (Fin B.length))
    have hker_eq : φ_I.ker = ψ_I.ker := by
      rcases hsimp_d.eq_bot_or_eq_top_of_normal (φ_I.ker.map ψ_I) with hbot | htop_ker
      · apply le_antisymm _ hker_le
        intro x hx
        have hx1 : ψ_I x ∈ φ_I.ker.map ψ_I := ⟨x, hx, rfl⟩
        rwa [hbot, Subgroup.mem_bot] at hx1
      · exfalso
        have hker_top : φ_I.ker = ⊤ := by
          ext g; simp only [Subgroup.mem_top, iff_true]
          obtain ⟨k, hk, hkg⟩ := htop_ker ▸ Subgroup.mem_top (ψ_I g)
          have hdiff : k⁻¹ * g ∈ ψ_I.ker := by
            change ψ_I (k⁻¹ * g) = 1; rw [map_mul, map_inv, hkg, inv_mul_cancel]
          have hmul := φ_I.ker.mul_mem hk (hker_le hdiff)
          simpa using hmul
        have hsub : Subsingleton (↥I ⧸ φ_I.ker) := ⟨fun a b => by
          induction a using Quotient.inductionOn' with | _ x =>
          induction b using Quotient.inductionOn' with | _ y =>
          apply Quotient.sound'; rw [QuotientGroup.leftRel_apply, hker_top]; exact Subgroup.mem_top _⟩
        have hcard1 : Nat.card ↥(alternatingGroup (Fin m)) = 1 :=
          (Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ_I hφI_surj).toEquiv.symm).trans
            (@Nat.card_unique _ _ hsub)
        omega
    have hcard_eq : Nat.card ↥(alternatingGroup (Fin B.length)) = Nat.card ↥(alternatingGroup (Fin m)) := by
      have e1 := QuotientGroup.quotientKerEquivOfSurjective ψ_I hψI_surj
      have e2 := QuotientGroup.quotientKerEquivOfSurjective φ_I hφI_surj
      have hidx : Nat.card (↥I ⧸ ψ_I.ker) = Nat.card (↥I ⧸ φ_I.ker) := by
        change ψ_I.ker.index = φ_I.ker.index; rw [hker_eq]
      exact (Nat.card_congr e1.toEquiv.symm).trans (hidx.trans (Nat.card_congr e2.toEquiv))
    have h2A_d := two_mul_nat_card_alternatingGroup (α := Fin B.length)
    have hperm_d : Nat.card (Perm (Fin B.length)) = B.length.factorial := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rw [hperm_d] at h2A_d
    rw [hperm_m] at h2A_m
    have hfac_eq : B.length.factorial = m.factorial := by omega
    have hdm : B.length = m := nat_factorial_injective_of_pos (by omega) (by omega) hfac_eq
    rw [hM₁B_idx_m, hdm]

/-- Preservation of `M₁.relIndex (GalLab f ℓ) * 6 ^ (2 * |pts|) ≤ M_amb` under Step-2 descent. -/
theorem step2_Mamb_invariant {n d b r M_amb : ℕ} (hd : 2 ≤ d) (hb : 5 ≤ b) (hdbr : d * b = r)
    {Gal M₁_orig M₁B0 M'₁ : Subgroup (Perm (Fin n))}
    (hM₁G : M₁_orig ≤ Gal) (hB0_le : M₁B0 ≤ M₁_orig) (hM'₁_le : M'₁ ≤ M₁B0)
    (hIdx : M₁_orig.relIndex Gal * 6 ^ (2 * r) ≤ M_amb)
    (hRelB0 : M₁B0.relIndex M₁_orig = d)
    (hRelM'₁ : M'₁.relIndex M₁B0 ≤ 6 ^ (b - 1)) :
    M₁B0.relIndex Gal ≤ M_amb ∧ M'₁.relIndex Gal * 6 ^ (2 * b) ≤ M_amb := by
  have hd_pow : d ≤ 6 ^ d := (Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (by decide) d)
  have hexp_d : d ≤ 2 * r := by nlinarith only [hd, hb, hdbr]
  have hd_le_62r : d ≤ 6 ^ (2 * r) := hd_pow.trans (Nat.pow_le_pow_right (by omega) hexp_d)
  have hB0_gal : M₁B0.relIndex Gal = d * M₁_orig.relIndex Gal := by
    rw [← Subgroup.relIndex_mul_relIndex M₁B0 M₁_orig Gal hB0_le hM₁G, hRelB0]
  have hM'₁_gal : M'₁.relIndex Gal ≤ 6 ^ (b - 1) * d * M₁_orig.relIndex Gal := by
    rw [← Subgroup.relIndex_mul_relIndex M'₁ M₁B0 Gal hM'₁_le (hB0_le.trans hM₁G), hB0_gal]
    calc M'₁.relIndex M₁B0 * (d * M₁_orig.relIndex Gal)
        ≤ 6 ^ (b - 1) * (d * M₁_orig.relIndex Gal) := Nat.mul_le_mul_right _ hRelM'₁
      _ = 6 ^ (b - 1) * d * M₁_orig.relIndex Gal := by ring
  have hB0_le_M : M₁B0.relIndex Gal ≤ M_amb := by
    calc M₁B0.relIndex Gal = M₁_orig.relIndex Gal * d := by rw [hB0_gal, mul_comm]
      _ ≤ M₁_orig.relIndex Gal * 6 ^ (2 * r) := Nat.mul_le_mul_left _ hd_le_62r
      _ ≤ M_amb := hIdx
  have hb1 : (b - 1) + d + 2 * b ≤ d + 3 * b := by omega
  have h2db : d + 3 * b ≤ 2 * (d * b) := by nlinarith only [hd, hb]
  have hexp_all : (b - 1) + d + 2 * b ≤ 2 * r := by omega
  have h6_all : 6 ^ (b - 1) * d * 6 ^ (2 * b) ≤ 6 ^ (2 * r) := by
    calc 6 ^ (b - 1) * d * 6 ^ (2 * b)
        ≤ 6 ^ (b - 1) * 6 ^ d * 6 ^ (2 * b) := by gcongr
      _ = 6 ^ ((b - 1) + d + 2 * b) := by rw [← pow_add, ← pow_add]
      _ ≤ 6 ^ (2 * r) := Nat.pow_le_pow_right (by omega) hexp_all
  refine ⟨hB0_le_M, ?_⟩
  calc M'₁.relIndex Gal * 6 ^ (2 * b)
      ≤ (6 ^ (b - 1) * d * M₁_orig.relIndex Gal) * 6 ^ (2 * b) := Nat.mul_le_mul_right _ hM'₁_gal
    _ = M₁_orig.relIndex Gal * (6 ^ (b - 1) * d * 6 ^ (2 * b)) := by ring
    _ ≤ M₁_orig.relIndex Gal * 6 ^ (2 * r) := Nat.mul_le_mul_left _ h6_all
    _ ≤ M_amb := hIdx

/-- Gate-count & degree measure preservation for the Step-2 branch (matching
`slpAddConstMul` + `blockProdAtSLP` and `subcase4b_symm_zW'_spec`). -/
lemma step2_rec_meas_le {r d b n kts wpg wpd : ℕ}
    (hd2 : 2 ≤ d) (hb5 : 5 ≤ b) (hdbr : d * b = r) (hkts : kts ≤ 6 ^ (b - 1))
    (hwpg : wpg + 3 ≤ 100 * b * 6 ^ b * (n + 2)) (hwpd : wpd ≤ 100 * b * 6 ^ b * (n + 2)) :
    let w1g := 2 + kts * (wpg + 2)
    let w1d := 1 + kts * (max wpd 1 + 1)
    let w1'g := w1g + (2 + 3 * b) + 3
    let w1'd := max w1d (1 + 2 * b) + 2
    let wg := d * (w1'g + 2) + 2
    let wd := max 1 (max w1'd 1 + 1) + d * (max w1'd 1 + 1)
    wg + 3 ≤ 100 * r * 6 ^ r * (n + 2) ∧ wd ≤ 100 * r * 6 ^ r * (n + 2) := by
  intro w1g w1d w1'g w1'd wg wd
  have hb6_1 : 1 ≤ 6 ^ (b - 1) := Nat.one_le_pow (b - 1) 6 (by omega)
  have h6b : 1 ≤ 6 ^ b := Nat.one_le_pow b 6 (by omega)
  have h2b_r : 2 * b ≤ r := by nlinarith only [hd2, hdbr]
  have h6_split : 6 ^ (b - 1) * 6 ^ b = 6 ^ (2 * b - 1) := by rw [← pow_add]; congr 1; omega
  have h6p : 1 ≤ 6 ^ (2 * b - 1) := Nat.one_le_pow _ 6 (by omega)
  have hpow_drop : 6 * 6 ^ (2 * b - 1) ≤ 6 ^ r := by
    rw [show 6 * 6 ^ (2 * b - 1) = 6 ^ (2 * b) from by
      conv_rhs => rw [show 2 * b = (2 * b - 1) + 1 by omega, pow_succ']]
    exact Nat.pow_le_pow_right (by omega) h2b_r
  have hmain_bound : d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) =
      100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    calc d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2))
        = 100 * (d * b) * (6 ^ (b - 1) * 6 ^ b) * (n + 2) := by ring
      _ = 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by rw [hdbr, h6_split]
  have hslack : 100 * r * 6 ^ (2 * b - 1) * (n + 2) * 6 ≤ 100 * r * 6 ^ r * (n + 2) := by
    calc 100 * r * 6 ^ (2 * b - 1) * (n + 2) * 6 = 100 * r * (6 * 6 ^ (2 * b - 1)) * (n + 2) := by ring
      _ ≤ 100 * r * 6 ^ r * (n + 2) := by gcongr
  have hbase_r : 1 ≤ r := by nlinarith only [hd2, hb5, hdbr]
  have hdr : d ≤ r := by nlinarith only [hb5, hdbr]
  have h6b1_r : 6 ^ (b - 1) ≤ 6 ^ (2 * b - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hw1g_le : w1g + (3 * b + 11) ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 3 * b + 13 := by
    dsimp only [w1g]; have := Nat.mul_le_mul hkts (show wpg + 2 ≤ 100 * b * 6 ^ b * (n + 2) by omega); omega
  have hg_final : wg + 3 ≤ d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + (3 * r + 13 * d + 5) := by
    dsimp only [wg, w1'g]
    have hmul := Nat.mul_le_mul_left d hw1g_le
    have h3db : d * (3 * b + 13) = 3 * r + 13 * d := by rw [← hdbr]; ring
    linarith only [hmul, h3db]
  have hadd_g : 3 * r + 13 * d + 5 ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    calc 3 * r + 13 * d + 5 ≤ 3 * r + 13 * r + 5 * r := by gcongr; omega
      _ = 21 * r * 1 * 1 := by ring
      _ ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by gcongr; omega; omega
  refine ⟨by linarith only [hg_final, hmain_bound, hadd_g, hslack], ?_⟩
  have h1le : 1 ≤ 100 * b * 6 ^ b * (n + 2) := by
    calc 1 ≤ 100 * 5 * 1 * 2 := by norm_num
      _ ≤ 100 * b * 6 ^ b * (n + 2) := by gcongr; omega
  have hw1d_le : w1d ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 1 := by
    dsimp only [w1d]; have := Nat.mul_le_mul hkts (show max wpd 1 + 1 ≤ 100 * b * 6 ^ b * (n + 2) + 1 by omega)
    linarith only [this]
  have h2b_le : 1 + 2 * b ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 1 := by
    have h_b : 2 * b ≤ 100 * b * 6 ^ b * (n + 2) := by
      calc 2 * b = 2 * b * 1 * 1 := by ring
        _ ≤ 100 * b * 6 ^ b * (n + 2) := by gcongr; omega; omega
    have h2b_m := h_b.trans (Nat.le_mul_of_pos_left _ hb6_1); omega
  have hw1'd_le : max w1'd 1 + 1 ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4 := by
    dsimp only [w1'd]; omega
  have h100_pos : 1 ≤ 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4 := by omega
  have hwd_le : wd ≤ (d + 1) * (6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4) := by
    dsimp only [wd]
    have hmax1 : max 1 (max w1'd 1 + 1) = max w1'd 1 + 1 := max_eq_right (by omega)
    rw [hmax1]
    have hadd1 : (max w1'd 1 + 1) + d * (max w1'd 1 + 1) = (d + 1) * (max w1'd 1 + 1) := by ring
    rw [hadd1]
    exact Nat.mul_le_mul_left (d + 1) hw1'd_le
  have h_d1 : d + 1 ≤ 2 * d := by omega
  have hwd_2d : (d + 1) * (6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4) ≤
      2 * (d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2))) + (2 * r * 6 ^ (2 * b - 1) + 8 * r) := by
    calc (d + 1) * (6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4)
        ≤ (2 * d) * (6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2)) + 6 ^ (b - 1) + 4) :=
          Nat.mul_le_mul_right _ h_d1
      _ = 2 * (d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2))) + (2 * d * 6 ^ (b - 1) + 8 * d) := by ring
      _ ≤ 2 * (d * 6 ^ (b - 1) * (100 * b * 6 ^ b * (n + 2))) + (2 * r * 6 ^ (2 * b - 1) + 8 * r) := by
          have h2d : 2 * d * 6 ^ (b - 1) ≤ 2 * r * 6 ^ (2 * b - 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdr) h6b1_r
          have h8d : 8 * d ≤ 8 * r := Nat.mul_le_mul_left 8 hdr
          linarith only [h2d, h8d]
  have hadd_2r : 2 * r * 6 ^ (2 * b - 1) + 8 * r ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) := by
    have h8 : 8 * r ≤ 8 * r * 6 ^ (2 * b - 1) := Nat.le_mul_of_pos_right _ h6p
    calc 2 * r * 6 ^ (2 * b - 1) + 8 * r ≤ 2 * r * 6 ^ (2 * b - 1) + 8 * r * 6 ^ (2 * b - 1) := by omega
      _ = 10 * r * 6 ^ (2 * b - 1) * 1 := by ring
      _ ≤ 100 * r * 6 ^ (2 * b - 1) * (n + 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r (by decide : 10 ≤ 100))) (by omega)
  have h3_6 : 3 * (100 * r * 6 ^ (2 * b - 1) * (n + 2)) ≤ 100 * r * 6 ^ r * (n + 2) := by
    calc 3 * (100 * r * 6 ^ (2 * b - 1) * (n + 2))
        ≤ 6 * (100 * r * 6 ^ (2 * b - 1) * (n + 2)) := Nat.mul_le_mul_right _ (by decide)
      _ = 100 * r * 6 ^ (2 * b - 1) * (n + 2) * 6 := by ring
      _ ≤ 100 * r * 6 ^ r * (n + 2) := hslack
  linarith only [hwd_le, hwd_2d, hmain_bound, hadd_2r, h3_6]

lemma bits_Mamb_le_of_step1 {n r₀ M_amb : ℕ} (hr₀ : r₀ ≤ n) {t₁ t₂ : ℕ}
    (ht₁ : t₁ ≤ 6 ^ (r₀ - 1)) (ht₂ : t₂ ≤ r₀) :
    bitLen ((t₁ * t₂ : ℕ) : ℤ) ≤ 10 * n + 4 * Nat.size (M_amb + 2) + 20 := by
  have h6 : 6 ^ (r₀ - 1) ≤ 2 ^ (3 * n) := by
    calc 6 ^ (r₀ - 1) ≤ (2 ^ 3) ^ (r₀ - 1) := Nat.pow_le_pow_left (by decide) _
      _ = 2 ^ (3 * (r₀ - 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ (3 * n) := Nat.pow_le_pow_right (by omega) (by omega)
  have hr2 : t₂ ≤ 2 ^ n := ht₂.trans (hr₀.trans (Nat.lt_two_pow_self.le))
  have hlt : t₁ * t₂ < 2 ^ (4 * n + 1) := by
    calc t₁ * t₂ ≤ 2 ^ (3 * n) * 2 ^ n := Nat.mul_le_mul (ht₁.trans h6) hr2
      _ = 2 ^ (4 * n) := by rw [← pow_add, show 3 * n + n = 4 * n by ring]
      _ < 2 ^ (4 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  unfold bitLen
  rw [Int.natAbs_natCast]
  have hsz := Nat.size_le.2 hlt
  omega

lemma bits_Mamb_le_sep {n M_amb c : ℕ} (hc : c ≤ 1 + n * M_amb * M_amb) :
    bitLen (c : ℤ) ≤ 10 * n + 4 * Nat.size (M_amb + 2) + 20 := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have hM : M_amb + 2 < 2 ^ Nat.size (M_amb + 2) := Nat.size_le.1 le_rfl
  have hM' : M_amb < 2 ^ Nat.size (M_amb + 2) := by omega
  have hlt : c < 2 ^ (n + 2 * Nat.size (M_amb + 2) + 2) := by
    have hmul : n * M_amb * M_amb < 2 ^ n * 2 ^ Nat.size (M_amb + 2) * 2 ^ Nat.size (M_amb + 2) :=
      Nat.mul_lt_mul'' (Nat.mul_lt_mul'' hn hM') hM'
    have hpow : 2 ^ n * 2 ^ Nat.size (M_amb + 2) * 2 ^ Nat.size (M_amb + 2) =
        2 ^ (n + 2 * Nat.size (M_amb + 2)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_ge1 : 1 ≤ 2 ^ (n + 2 * Nat.size (M_amb + 2)) := Nat.one_le_pow _ _ (by omega)
    have hadd : c < 2 * 2 ^ (n + 2 * Nat.size (M_amb + 2)) := by omega
    calc c < 2 ^ (n + 2 * Nat.size (M_amb + 2)) * 2 := by linarith only [hadd]
      _ = 2 ^ (n + 2 * Nat.size (M_amb + 2) + 1) := (pow_succ 2 _).symm
      _ < 2 ^ (n + 2 * Nat.size (M_amb + 2) + 2) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
  unfold bitLen
  rw [Int.natAbs_natCast]
  have hsz := Nat.size_le.2 hlt
  omega

lemma bitLen_le_4N {N : ℕ} {z : ℤ} (hN2 : 2 ≤ N) (hz : z.natAbs ≤ 1 + N ^ 3) :
    bitLen z ≤ 4 * N := by
  have hlt : z.natAbs < 2 ^ (3 * N + 1) := by
    have h1 : 1 ≤ N ^ 3 := Nat.one_le_pow 3 N (by omega)
    calc z.natAbs ≤ 1 + N ^ 3 := hz
      _ ≤ 2 * N ^ 3 := by omega
      _ < 2 * (2 ^ N) ^ 3 := Nat.mul_lt_mul_of_pos_left
          (Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)) (by omega)
      _ = 2 ^ (3 * N + 1) := by rw [← pow_mul, pow_succ']; ring_nf
  unfold bitLen; have := Nat.size_le.2 hlt; omega

end InputAndArithmetic

section LeafBranches

/-- Primitive leaf branch (`mb = none`) correctness and cost for `constructInvPerfAuxP`. -/
theorem constructInvLeafBranch_mb_none {O : GOracle} (hO : Level0Spec O) (_hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980)
    {Kprim : ℕ}
    (hKprim : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree))) (gBGens m1BGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      (constructInvPrimLeafP f a M B gGens gBGens m1BGens).cost O ≤
        Kprim * 2 ^ (Kprim * B.length) *
          (M + gGens.length + gBGens.length + m1BGens.length + inSize f a + 2) ^ Kprim)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M_amb m : ℕ} {pts : List (Fin f.natDegree)}
    {gGens m1Gens : List (Perm (Fin f.natDegree))}
    (hIn : ConstructInvPerfInput f ℓ M_amb m gGens m1Gens pts)
    (hPrim0 : MulAction.IsPreprimitive (genGroup (gGens.map (restrictPerm pts))) (Fin pts.length)) :
    let B := pts.map fun x => [x]
    let prog := constructInvPrimLeafP f a M_amb B gGens
      (gGens.map (blockPermOf B)) (m1Gens.map (blockPermOf B))
    ConstructInvSpecOut 6 f ℓ M_amb gGens m1Gens pts (prog.run O) ∧
    prog.cost O ≤ (Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) *
      (M_amb + inSize f a + 2) ^ (2 * Kprim) := by
  intro B prog
  have hM₁_gal := constructInvPerfInput_M1_gal_le hIn
  obtain ⟨hr5, hrn, hn0⟩ := constructInvPerfInput_n_pos hIn
  obtain ⟨hnd, hm5, hmr, hglen, hmlen, hGGal, hM₁G, hM₁_idx, hGpts, _, M, hMM₁, _, hKer, φ, hφ_surj, hφ_ker⟩ := hIn
  have hB_sing := isPtsBlockSystem_singleton hnd hGpts
  have hB : IsPtsBlockSystem pts B (genGroup gGens) := hB_sing.1
  have hBall : ∀ b ∈ B, b.length ≤ f.natDegree := hB_sing.2.1
  have hBlen : B.length = pts.length := List.length_map _
  have hd2 : 2 ≤ B.length := by rw [hBlen]; omega
  have hK_le_M : (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts).ker.map
      (genGroup gGens).subtype ≤ M := by
    rintro _ ⟨⟨g, hgG⟩, hker, rfl⟩
    refine hKer ⟨hgG, fun x hx => ?_⟩
    rw [RootTree.leaves_star] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have h1 := hB_sing.2.2 g hgG ⟨i, hi⟩
    have hbp1 : blockPermOf B g = 1 := hker
    rw [hbp1, Perm.one_apply] at h1
    have hinv : ∀ y ∈ pts, g y ∈ pts ∧ g⁻¹ y ∈ pts :=
      fun y hy => ⟨hGpts g hgG y hy, hGpts g⁻¹ ((genGroup gGens).inv_mem hgG) y hy⟩
    have hr := restrictPerm_apply hnd hinv ⟨i, hi⟩
    have hri : restrictPerm pts g ⟨i, hi⟩ = ⟨i, hi⟩ := Fin.ext h1.symm
    exact hr.symm.trans (congrArg (fun p : Fin pts.length => pts[p]) hri)
  have hK_le_M₁ : ∀ g ∈ genGroup gGens, blockPermOf B g = 1 → g ∈ genGroup m1Gens :=
    fun g hg hbp1 => hMM₁ (hK_le_M ⟨⟨g, hg⟩, hbp1, rfl⟩)
  have hPrim : MulAction.IsPreprimitive (genGroup (gGens.map (blockPermOf B))) (Fin B.length) :=
    isPreprimitive_singleton_blocks hnd hGpts rfl hPrim0
  have hBG : genGroup (gGens.map (blockPermOf B)) =
      (⊤ : Subgroup (genGroup gGens)).map (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts) := by
    rw [← Subgroup.subgroupOf_self (genGroup gGens)]
    exact genGroup_map_blockPermOf_eq hB hGpts le_rfl rfl
  have hBU : genGroup (m1Gens.map (blockPermOf B)) =
      ((genGroup m1Gens).subgroupOf (genGroup gGens)).map
        (induceOnPtsBlocksHom pts B (genGroup gGens) hB hGpts) :=
    genGroup_map_blockPermOf_eq hB hGpts hM₁G rfl
  have hGiantIdx : alternatingGroup (Fin B.length) ≤ genGroup (gGens.map (blockPermOf B)) →
      (genGroup (m1Gens.map (blockPermOf B))).relIndex (genGroup (gGens.map (blockPermOf B))) = B.length :=
    branch_Kblk_giant_idx hm5 hd2 hB hGpts hM₁G hMM₁ hM₁_idx φ hφ_surj hφ_ker hBG hBU hK_le_M
  have hsp := constructInvPrimLeafP_spec hO hPS hg hd2 hB hGpts hGGal hM₁G hM₁_gal hK_le_M₁
    hPrim hBG hBU hGiantIdx
  have hmeas := constructInv_leaf_meas_le (hBlen.symm ▸ hr5) hsp.2.2.2.1 hsp.2.2.2.2.1
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, by simpa [hBlen] using hmeas.1,
    by simpa [hBlen] using hmeas.2, hsp.2.2.2.2.2⟩, ?_⟩
  set X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_in : f.natDegree ≤ inSize f a := natDegree_le_inSize f a
  have hnn : f.natDegree * f.natDegree ≤ X₀ ^ 2 := by
    have h : f.natDegree ≤ X₀ := hn_in.trans (by omega)
    exact (Nat.mul_le_mul h h).trans_eq (sq X₀).symm
  have hX_sq : X₀ ≤ X₀ ^ 2 := Nat.le_self_pow (by omega) X₀
  have harg : M_amb + gGens.length + (gGens.map (blockPermOf B)).length +
      (m1Gens.map (blockPermOf B)).length + inSize f a + 2 ≤ 4 * X₀ ^ 2 := by
    simp only [List.length_map]; omega
  calc prog.cost O
      ≤ Kprim * 2 ^ (Kprim * B.length) *
          (M_amb + gGens.length + (gGens.map (blockPermOf B)).length +
            (m1Gens.map (blockPermOf B)).length + inSize f a + 2) ^ Kprim :=
        hKprim f a M_amb B gGens (gGens.map (blockPermOf B)) (m1Gens.map (blockPermOf B))
          hBall (hBlen.le.trans hrn)
    _ ≤ Kprim * 2 ^ (Kprim * pts.length) * (4 * X₀ ^ 2) ^ Kprim :=
        Nat.mul_le_mul (by rw [hBlen]) (Nat.pow_le_pow_left harg Kprim)
    _ = (Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Kprim) := by
        rw [mul_pow, ← pow_mul]
        generalize (2 ^ (Kprim * pts.length)) = P2
        generalize (4 ^ Kprim) = P4
        generalize (X₀ ^ (2 * Kprim)) = PX
        ring

/-- Imprimitive leaf branch (`mb = some B0`, `bSurj = false`, so `K_blk ≤ M₁`)
correctness and cost for `constructInvPerfAuxP`. -/
theorem constructInvLeafBranch_kblk_le {O : GOracle} (hO : Level0Spec O) (_hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980)
    {Kprim Ksub : ℕ}
    (hKprim : ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (M : ℕ) (B : List (List (Fin f.natDegree)))
      (gGens : List (Perm (Fin f.natDegree))) (gBGens m1BGens : List (Perm (Fin B.length))),
      (∀ b ∈ B, b.length ≤ f.natDegree) → B.length ≤ f.natDegree →
      (constructInvPrimLeafP f a M B gGens gBGens m1BGens).cost O ≤
        Kprim * 2 ^ (Kprim * B.length) *
          (M + gGens.length + gBGens.length + m1BGens.length + inSize f a + 2) ^ Kprim)
    (hKsub : ∀ (d : ℕ) (hGens gGens : List (Perm (Fin d))),
      (isSubgroupGenP d hGens gGens).cost O ≤ Ksub * (d + hGens.length + gGens.length + 2) ^ Ksub)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {M_amb m : ℕ} {pts b0 : List (Fin f.natDegree)} {rest : List (List (Fin f.natDegree))}
    {gGens m1Gens : List (Perm (Fin f.natDegree))}
    (hIn : ConstructInvPerfInput f ℓ M_amb m gGens m1Gens pts)
    (hIs : IsPtsBlockSystem pts (b0 :: rest) (genGroup gGens))
    (h2B : 2 ≤ (b0 :: rest).length) (hB_lt : (b0 :: rest).length < pts.length)
    (hBall : ∀ b ∈ b0 :: rest, b.length ≤ f.natDegree)
    (hPrimB : MulAction.IsPreprimitive (genGroup (gGens.map (blockPermOf (b0 :: rest))))
      (Fin (b0 :: rest).length))
    (hbSurj : (isSubgroupGenP (b0 :: rest).length
      (gGens.map (blockPermOf (b0 :: rest))) (m1Gens.map (blockPermOf (b0 :: rest)))).run O = false) :
    let B := b0 :: rest
    let gBGens := gGens.map (blockPermOf B)
    let m1BGens := m1Gens.map (blockPermOf B)
    let prog := constructInvPrimLeafP f a M_amb B gGens gBGens m1BGens
    ConstructInvSpecOut 6 f ℓ M_amb gGens m1Gens pts (prog.run O) ∧
    (isSubgroupGenP B.length gBGens m1BGens).cost O + prog.cost O ≤
      (Ksub * 3 ^ Ksub + Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) *
        (M_amb + inSize f a + 2) ^ (2 * Ksub + 2 * Kprim) := by
  intro B gBGens m1BGens prog
  have hM₁_gal := constructInvPerfInput_M1_gal_le hIn
  obtain ⟨hr5, hrn, _⟩ := constructInvPerfInput_n_pos hIn
  obtain ⟨_, hm5, _, hglen, hmlen, hGGal, hM₁G, hM₁_idx, hGpts, _, M, hMM₁, _, _, φ, hφ_surj, hφ_ker⟩ := hIn
  let φ_top := induceOnPtsBlocksHom pts B (genGroup gGens) hIs hGpts
  have hBG : genGroup gBGens = (⊤ : Subgroup (genGroup gGens)).map φ_top := by
    rw [← Subgroup.subgroupOf_self (genGroup gGens)]
    exact genGroup_map_blockPermOf_eq hIs hGpts le_rfl rfl
  have hBU : genGroup m1BGens = ((genGroup m1Gens).subgroupOf (genGroup gGens)).map φ_top :=
    genGroup_map_blockPermOf_eq hIs hGpts hM₁G rfl
  have hnot_surj : ((genGroup m1Gens).subgroupOf (genGroup gGens)).map φ_top ≠
      (⊤ : Subgroup (genGroup gGens)).map φ_top := by
    intro heq
    have hle : genGroup gBGens ≤ genGroup m1BGens := by
      rw [hBG, hBU, heq]
    have htrue := (isSubgroupGenP_spec O B.length gBGens m1BGens).2 hle
    rw [htrue] at hbSurj
    cases hbSurj
  have himp := imprim_surj_iff_not_kblk_le hm5 (le_trans hMM₁ hM₁G) hM₁G hMM₁ hM₁_idx φ hφ_surj hφ_ker φ_top
  have hK_le_M₁ : φ_top.ker.map (genGroup gGens).subtype ≤ genGroup m1Gens := by
    by_contra hnot
    exact hnot_surj (himp.2.2 hnot)
  have hK_le_M : φ_top.ker.map (genGroup gGens).subtype ≤ M := himp.1.1 hK_le_M₁
  have hK_le_M₁' : ∀ g ∈ genGroup gGens, blockPermOf B g = 1 → g ∈ genGroup m1Gens := fun g hg hbp1 =>
    hK_le_M₁ ⟨⟨g, hg⟩, hbp1, rfl⟩
  have hGiantIdx : alternatingGroup (Fin B.length) ≤ genGroup gBGens →
      (genGroup m1BGens).relIndex (genGroup gBGens) = B.length :=
    branch_Kblk_giant_idx hm5 h2B hIs hGpts hM₁G hMM₁ hM₁_idx φ hφ_surj hφ_ker hBG hBU hK_le_M
  have hsp := constructInvPrimLeafP_spec hO hPS hg h2B hIs hGpts hGGal hM₁G hM₁_gal hK_le_M₁'
    hPrimB hBG hBU hGiantIdx
  have hd_le_r : B.length ≤ pts.length := hB_lt.le
  have h4dr : 4 ^ B.length * B.length ≤ 6 ^ pts.length * pts.length := by
    have h1 : 4 ^ B.length ≤ 6 ^ pts.length :=
      (Nat.pow_le_pow_left (by decide) B.length).trans (Nat.pow_le_pow_right (by omega) hd_le_r)
    exact Nat.mul_le_mul h1 hd_le_r
  have h60g : 40 * 4 ^ B.length * B.length * (f.natDegree + 2) ≤ 100 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by
    have h1 : 40 * 4 ^ B.length * B.length ≤ 40 * pts.length * 6 ^ pts.length := by
      calc 40 * 4 ^ B.length * B.length = 40 * (4 ^ B.length * B.length) := by ring
        _ ≤ 40 * (6 ^ pts.length * pts.length) := Nat.mul_le_mul_left 40 h4dr
        _ = 40 * pts.length * 6 ^ pts.length := by ring
    have h2 : 40 * pts.length * 6 ^ pts.length * (f.natDegree + 2) ≤
        100 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by gcongr; norm_num
    exact (Nat.mul_le_mul_right _ h1).trans h2
  have hg_out : (prog.run O).gates.length + 3 ≤ 100 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by
    have h40' : (prog.run O).gates.length ≤ 40 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by
      refine hsp.2.2.2.1.trans ?_
      calc 40 * 4 ^ B.length * B.length * (f.natDegree + 2)
          = 40 * (4 ^ B.length * B.length) * (f.natDegree + 2) := by ring
        _ ≤ 40 * (6 ^ pts.length * pts.length) * (f.natDegree + 2) := by gcongr
        _ = 40 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by ring
    have h3 : 3 ≤ 60 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by
      have h6p : 1 ≤ 6 ^ pts.length := Nat.one_le_pow _ _ (by omega)
      calc 3 ≤ 60 * 5 * 1 * 2 := by norm_num
        _ ≤ 60 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by gcongr; omega
    have hsum : 40 * pts.length * 6 ^ pts.length * (f.natDegree + 2) +
        60 * pts.length * 6 ^ pts.length * (f.natDegree + 2) =
        100 * pts.length * 6 ^ pts.length * (f.natDegree + 2) := by ring
    omega
  have hd_out : (prog.run O).deg ≤ 100 * pts.length * 6 ^ pts.length * (f.natDegree + 2) :=
    hsp.2.2.2.2.1.trans h60g
  refine ⟨⟨hsp.1, hsp.2.1, hsp.2.2.1, hg_out, hd_out, hsp.2.2.2.2.2⟩, ?_⟩
  set X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_in : f.natDegree ≤ inSize f a := natDegree_le_inSize f a
  have hnn : f.natDegree * f.natDegree ≤ X₀ ^ 2 := by
    have h : f.natDegree ≤ X₀ := hn_in.trans (by omega)
    exact (Nat.mul_le_mul h h).trans_eq (sq X₀).symm
  have hB_X2 : B.length + 2 ≤ X₀ ^ 2 := by
    have h1 : B.length ≤ f.natDegree := hd_le_r.trans hrn
    have h2 : f.natDegree + 2 ≤ X₀ := by omega
    exact (by omega : B.length + 2 ≤ X₀).trans (Nat.le_self_pow (by omega) X₀)
  have hsub_arg : B.length + gBGens.length + m1BGens.length + 2 ≤ 3 * X₀ ^ 2 := by
    simp only [gBGens, m1BGens, List.length_map]; omega
  have hpow2 : 1 ≤ 2 ^ (Kprim * pts.length) := Nat.one_le_pow _ _ (by omega)
  have hc_sub : (isSubgroupGenP B.length gBGens m1BGens).cost O ≤
      (Ksub * 3 ^ Ksub) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Ksub + 2 * Kprim) := by
    calc (isSubgroupGenP B.length gBGens m1BGens).cost O
        ≤ Ksub * (B.length + gBGens.length + m1BGens.length + 2) ^ Ksub :=
          hKsub B.length gBGens m1BGens
      _ ≤ Ksub * (3 * X₀ ^ 2) ^ Ksub := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsub_arg Ksub)
      _ = (Ksub * 3 ^ Ksub) * 1 * X₀ ^ (2 * Ksub) := by
          rw [mul_pow, ← pow_mul]; ring
      _ ≤ (Ksub * 3 ^ Ksub) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Ksub + 2 * Kprim) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hpow2) (Nat.pow_le_pow_right hX1 (by omega))
  have harg : M_amb + gGens.length + gBGens.length + m1BGens.length + inSize f a + 2 ≤ 4 * X₀ ^ 2 := by
    simp only [gBGens, m1BGens, List.length_map]
    have : M_amb + inSize f a + 2 ≤ X₀ ^ 2 := Nat.le_self_pow (by omega) X₀
    omega
  have hc_leaf : prog.cost O ≤
      (Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Ksub + 2 * Kprim) := by
    have h2r : 2 ^ (Kprim * B.length) ≤ 2 ^ (Kprim * pts.length) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left Kprim hd_le_r)
    calc prog.cost O
        ≤ Kprim * 2 ^ (Kprim * B.length) *
            (M_amb + gGens.length + gBGens.length + m1BGens.length + inSize f a + 2) ^ Kprim :=
          hKprim f a M_amb B gGens gBGens m1BGens hBall (hd_le_r.trans hrn)
      _ ≤ Kprim * 2 ^ (Kprim * pts.length) * (4 * X₀ ^ 2) ^ Kprim :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h2r) (Nat.pow_le_pow_left harg Kprim)
      _ = (Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Kprim) := by
          rw [mul_pow, ← pow_mul]
          generalize (2 ^ (Kprim * pts.length)) = P2
          generalize (4 ^ Kprim) = P4
          generalize (X₀ ^ (2 * Kprim)) = PX
          ring
      _ ≤ (Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Ksub + 2 * Kprim) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega))
  calc (isSubgroupGenP B.length gBGens m1BGens).cost O + prog.cost O
      ≤ (Ksub * 3 ^ Ksub) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Ksub + 2 * Kprim) +
          (Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) * X₀ ^ (2 * Ksub + 2 * Kprim) :=
        Nat.add_le_add hc_sub hc_leaf
    _ = (Ksub * 3 ^ Ksub + Kprim * 4 ^ Kprim) * 2 ^ (Kprim * pts.length) *
          X₀ ^ (2 * Ksub + 2 * Kprim) := by
        generalize (2 ^ (Kprim * pts.length)) = P2
        generalize (X₀ ^ (2 * Ksub + 2 * Kprim)) = PX
        ring

end LeafBranches

section Step2Branch

def bfsSubP (n M : ℕ) (gGens uGens : List (Perm (Fin n))) :
    GProg (List (Perm (Fin n)) × List (Perm (Fin n))) := do
  let uChain ← stabChainP n uGens
  cosetSubgroupBFSP n gGens (fun g => memChainP uChain g) M

#assert_computable bfsSubP

lemma prog_cost_bind_subst {O : GOracle} {α β : Type} (x : α)
    (p : GProg α) (k : α → GProg β) (hx : p.run O = x) :
    (p >>= k).cost O = p.cost O + (k x).cost O := by subst hx; rw [Prog.cost_bind]

lemma sum10_reassoc {a b c r d e f g h i : ℕ} :
    a + (b + (c + (r + (d + (e + (f + (g + (h + i)))))))) =
      (a + b + c + d + e + f + g + h + i) + r := by omega

/-- Recursive Step-2 branch program for `ConstructInv` (`bSurj = true`, `¬ K_blk ≤ M₁`). -/
def constructInvStep2BodyP (f : ℤ[X]) (a : List (ℚ × ℚ)) (M_amb : ℕ)
    (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
      List (Fin f.natDegree) → GProg (SLP f.natDegree))
    (b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
    (gGens m1Gens : List (Perm (Fin f.natDegree))) : GProg (SLP f.natDegree) := do
  let n := f.natDegree
  let B := b0 :: rest
  let idx0 : Fin B.length := ⟨0, Nat.zero_lt_succ _⟩
  let stG ← actionStabP (fun g i => blockPermOf B g i) gGens idx0 B.length
  let stM₁ ← actionStabP (fun g i => blockPermOf B g i) m1Gens idx0 B.length
  let red ← constructInvStep1ReduceP n b0 stG.1 stM₁.1
  let w_p ← rec red.gGens red.m1Gens b0
  let w₁ ← symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1
  let c₀ ← sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B
  let sb0 := blockProdAtSLP n c₀ b0
  let bfsB0 ← bfsSubP n M_amb stG.1 stM₁.1
  let tsB0 := bfsB0.2
  let uMoved := (stM₁.2.filter fun p => p.1 != idx0).map Prod.snd
  let pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
  let μ ← findSepIntP 1 pairList.length fun m =>
    sepPairsRelabelP f a (B.length * M_amb) (slpAddConstMul w₁ sb0 m) pairList
  let w'₁ := slpAddConstMul w₁ sb0 μ
  let bfsM₁ ← bfsSubP n M_amb gGens m1Gens
  let tsGM₁ := bfsM₁.2
  symmetrizeSLPP f a M_amb w'₁ (stM₁.2.map Prod.snd) tsGM₁

#assert_computable constructInvStep2BodyP

private lemma flatMap_length_le {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length ≤ k) : (l.flatMap f).length ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have hx := hf x List.mem_cons_self
    have hxs := ih fun y hy => hf y (List.mem_cons_of_mem _ hy)
    omega

lemma step2_local_cost_sum_le {C_s2 E_s2 F_s2 r X₀ Kst Ks1 Ksym Ksep Kbfs Ksp : ℕ}
    (hX1 : 1 ≤ X₀) (h12r : 1 ≤ 2 ^ (E_s2 * r))
    (hC : 2 * (Kst * 4 ^ Kst) + Ks1 * 4 ^ Ks1 + Ksym * 3000 ^ Ksym + Ksep * 4 ^ Ksep +
      2 * (Kbfs * 4 ^ Kbfs) + Ksp * 6000 ^ Ksp + Ksym * 6000 ^ Ksym ≤ C_s2)
    (hE : max Ks1 (max (2 * Ksym) (max (3 * Ksp) (3 * Ksym))) ≤ E_s2)
    (hF : max (2 * Kst) (max (2 * Ks1) (max (3 * Ksym)
      (max (3 * Ksep) (max (2 * Kbfs) (3 * Ksp + 4))))) ≤ F_s2)
    {c1 c2 c3 c4 c5 c6 c7 c8 : ℕ}
    (hc1 : c1 ≤ Kst * 4 ^ Kst * X₀ ^ (2 * Kst))
    (hc2 : c2 ≤ Kst * 4 ^ Kst * X₀ ^ (2 * Kst))
    (hc3 : c3 ≤ Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * r) * X₀ ^ (2 * Ks1))
    (hc4 : c4 ≤ Ksym * 3000 ^ Ksym * 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym))
    (hc5 : c5 ≤ Ksep * 4 ^ Ksep * X₀ ^ (3 * Ksep))
    (hc6 : c6 ≤ Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs))
    (hc7 : c7 ≤ Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp + 4))
    (hc8 : c8 ≤ Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs))
    (hc9 : ℕ)
    (hc9_le : hc9 ≤ Ksym * 6000 ^ Ksym * 2 ^ (3 * Ksym * r) * X₀ ^ (3 * Ksym)) :
    c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + hc9 ≤ C_s2 * 2 ^ (E_s2 * r) * X₀ ^ F_s2 := by
  have hEKs1 : Ks1 ≤ E_s2 := le_trans (le_max_left _ _) hE
  have hE2sym : 2 * Ksym ≤ E_s2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hE
  have hE3sp : 3 * Ksp ≤ E_s2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hE
  have hE3sym : 3 * Ksym ≤ E_s2 :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hE
  have hF2st : 2 * Kst ≤ F_s2 := le_trans (le_max_left _ _) hF
  have hF2s1 : 2 * Ks1 ≤ F_s2 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hF
  have hF3sym : 3 * Ksym ≤ F_s2 :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hF
  have hF3sep : 3 * Ksep ≤ F_s2 := le_trans (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hF
  have hF2bfs : 2 * Kbfs ≤ F_s2 := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hF
  have hF3sp4 : 3 * Ksp + 4 ≤ F_s2 := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
    (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) hF
  have lift0 : ∀ (A K : ℕ), K ≤ F_s2 → ∀ (c : ℕ), c ≤ A * X₀ ^ K →
      c ≤ A * 2 ^ (E_s2 * r) * X₀ ^ F_s2 := fun A K hF c hc =>
    (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 hF))).trans
      ((Nat.le_mul_of_pos_right _ h12r).trans_eq (by rw [Nat.mul_assoc, Nat.mul_comm (X₀ ^ F_s2), ← Nat.mul_assoc]))
  have liftR : ∀ (A E₀ K : ℕ), E₀ ≤ E_s2 → K ≤ F_s2 → ∀ (c : ℕ),
      c ≤ A * 2 ^ (E₀ * r) * X₀ ^ K → c ≤ A * 2 ^ (E_s2 * r) * X₀ ^ F_s2 := fun A E₀ K hEr hF c hc =>
    hc.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right r hEr))) (Nat.pow_le_pow_right hX1 hF))
  have h1 := lift0 _ _ hF2st _ hc1
  have h2 := lift0 _ _ hF2st _ hc2
  have h3 := liftR _ _ _ hEKs1 hF2s1 _ hc3
  have h4 := liftR _ _ _ hE2sym hF3sym _ hc4
  have h5 := lift0 _ _ hF3sep _ hc5
  have h6 := lift0 _ _ hF2bfs _ hc6
  have h7 := liftR _ _ _ hE3sp hF3sp4 _ hc7
  have h8 := lift0 _ _ hF2bfs _ hc8
  have h9 := liftR _ _ _ hE3sym hF3sym _ hc9_le
  calc c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + hc9
      ≤ (Kst * 4 ^ Kst) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 + (Kst * 4 ^ Kst) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 +
          (Ks1 * 4 ^ Ks1) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 + (Ksym * 3000 ^ Ksym) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 +
          (Ksep * 4 ^ Ksep) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 + (Kbfs * 4 ^ Kbfs) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 +
          (Ksp * 6000 ^ Ksp) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 + (Kbfs * 4 ^ Kbfs) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 +
          (Ksym * 6000 ^ Ksym) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 h2) h3) h4) h5) h6) h7) h8) h9
    _ = (2 * (Kst * 4 ^ Kst) + Ks1 * 4 ^ Ks1 + Ksym * 3000 ^ Ksym + Ksep * 4 ^ Ksep +
          2 * (Kbfs * 4 ^ Kbfs) + Ksp * 6000 ^ Ksp + Ksym * 6000 ^ Ksym) * 2 ^ (E_s2 * r) * X₀ ^ F_s2 := by
        generalize (2 ^ (E_s2 * r)) = P2; generalize (X₀ ^ F_s2) = PX; ring
    _ ≤ C_s2 * 2 ^ (E_s2 * r) * X₀ ^ F_s2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC)

lemma step2_E_meas_aux {b r n X₀ : ℕ} (_hX1 : 1 ≤ X₀) (hX2 : 2 ≤ X₀)
    (hb_X : b ≤ X₀) (h2r : 1 ≤ 2 ^ (3 * r))
    {w₁ sb0 : SLP n} (hw1_wf : w₁.WellFormed) (hsb0_wf : sb0.WellFormed)
    (hw1_sz : w₁.size ≤ 4000 * 2 ^ (3 * r) * X₀ ^ 3)
    (hw1_dg : w₁.deg ≤ 200 * 2 ^ (3 * r) * X₀ ^ 2)
    (hsb0_sz : sb0.size ≤ 10 * X₀) (hsb0_dg : sb0.deg ≤ 1 + 2 * b)
    (m₀ : ℤ) (hm₀ : bitLen m₀ ≤ 4 * X₀) :
    (slpAddConstMul w₁ sb0 m₀).size ≤ 4100 * 2 ^ (3 * r) * X₀ ^ 3 ∧
    (slpAddConstMul w₁ sb0 m₀).deg ≤ 250 * 2 ^ (3 * r) * X₀ ^ 2 := by
  have hsp := slpAddConstMul_spec.{0} hw1_wf hsb0_wf m₀
  have hX1 : 1 ≤ X₀ := by omega
  have hX3 : X₀ ≤ X₀ ^ 3 := Nat.le_self_pow (by omega) X₀
  have hX2p : X₀ ≤ X₀ ^ 2 := Nat.le_self_pow (by omega) X₀
  have hsz : (slpAddConstMul w₁ sb0 m₀).size ≤ 4100 * 2 ^ (3 * r) * X₀ ^ 3 := by
    rw [hsp.2.2.2.2]
    have hrest : sb0.size + bitLen m₀ + 3 ≤ 100 * 2 ^ (3 * r) * X₀ ^ 3 := by
      have h16 : sb0.size + bitLen m₀ + 3 ≤ 16 * X₀ := by omega
      calc sb0.size + bitLen m₀ + 3 ≤ 16 * X₀ := h16
        _ ≤ 100 * 1 * X₀ ^ 3 := by nlinarith only [hX3, hX1]
        _ ≤ 100 * 2 ^ (3 * r) * X₀ ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 100 h2r)
    have h41 : 4000 * 2 ^ (3 * r) * X₀ ^ 3 + 100 * 2 ^ (3 * r) * X₀ ^ 3 = 4100 * 2 ^ (3 * r) * X₀ ^ 3 := by
      rw [Nat.mul_assoc 4000, Nat.mul_assoc 100, ← Nat.add_mul, ← Nat.mul_assoc]
    rw [Nat.add_assoc, Nat.add_assoc]
    exact (Nat.add_le_add hw1_sz hrest).trans_eq h41
  have hdg : (slpAddConstMul w₁ sb0 m₀).deg ≤ 250 * 2 ^ (3 * r) * X₀ ^ 2 := by
    refine hsp.2.2.2.1.trans ?_
    have hrest : sb0.deg + 2 ≤ 50 * 2 ^ (3 * r) * X₀ ^ 2 := by
      have h1 : sb0.deg + 2 ≤ 5 * X₀ := by omega
      calc sb0.deg + 2 ≤ 5 * X₀ := h1
        _ ≤ 50 * 1 * X₀ ^ 2 := by nlinarith only [hX2p, hX1]
        _ ≤ 50 * 2 ^ (3 * r) * X₀ ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 50 h2r)
    have h250 : 200 * 2 ^ (3 * r) * X₀ ^ 2 + 50 * 2 ^ (3 * r) * X₀ ^ 2 = 250 * 2 ^ (3 * r) * X₀ ^ 2 := by
      rw [Nat.mul_assoc 200, Nat.mul_assoc 50, ← Nat.add_mul, ← Nat.mul_assoc]
    rcases le_total w₁.deg sb0.deg with hle | hle
    · rw [max_eq_right hle]; exact hrest.trans ((Nat.le_add_left _ _).trans_eq h250)
    · rw [max_eq_left hle]
      have h2 : 2 ≤ 50 * 2 ^ (3 * r) * X₀ ^ 2 := le_trans (by omega) hrest
      exact (Nat.add_le_add hw1_dg h2).trans_eq h250
  exact ⟨hsz, hdg⟩

lemma add4_le_4M {a b c d M : ℕ} (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    a + b + c + d ≤ 4 * M := by omega

lemma add5_mid_le_4M {a b c d e M : ℕ} (habe : a + b + e ≤ M) (hc : c ≤ M) (hd : d ≤ M) :
    a + b + c + d + e ≤ 4 * M := by omega

lemma add7_le_3000P {a b c d e f g P : ℕ} (hafg : a + f + g ≤ P) (hb : b ≤ 2000 * P)
    (hc : c ≤ 100 * P) (hd : d ≤ P) (he : e ≤ P) :
    a + b + c + d + e + f + g ≤ 3000 * P := by omega

lemma add6_nest_le_6000P {a b c d e f P : ℕ} (ha : a ≤ P) (hb : b ≤ 4100 * P)
    (hc : c ≤ 250 * P) (hd : d ≤ P) (hef : e + f ≤ P) :
    a + (b + c) + d + (e + f) ≤ 6000 * P := by omega

lemma add7_le_6000P {a b c d e f g P : ℕ} (hafg : a + f + g ≤ P) (hb : b ≤ 4100 * P)
    (hc : c ≤ 250 * P) (hd : d ≤ P) (he : e ≤ P) :
    a + b + c + d + e + f + g ≤ 6000 * P := by omega

set_option maxHeartbeats 800000 in
/-- Full specification and single-exponential cost bound for the Step-2 branch
`constructInvStep2BodyP` (`bSurj = true`, i.e., `¬ K_blk ≤ M₁`). -/
theorem constructInvStep2Branch_spec {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) :
    ∃ C_s2 E_s2 F_s2 : ℕ,
      ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb m : ℕ)
        (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
          List (Fin f.natDegree) → GProg (SLP f.natDegree))
        (pts b0 : List (Fin f.natDegree)) (rest : List (List (Fin f.natDegree)))
        (gGens m1Gens : List (Perm (Fin f.natDegree))),
        1 ≤ E →
        GoodInput f a ℓ →
        ConstructInvPerfInput f ℓ M_amb m gGens m1Gens pts →
        IsPtsBlockSystem pts (b0 :: rest) (genGroup gGens) →
        2 ≤ (b0 :: rest).length →
        2 ≤ b0.length →
        b0.length * (b0 :: rest).length = pts.length →
        (∀ b ∈ b0 :: rest, b.length ≤ f.natDegree) →
        (∀ i j : Fin (b0 :: rest).length, ∃ g ∈ genGroup gGens, blockPermOf (b0 :: rest) g i = j) →
        (isSubgroupGenP (b0 :: rest).length
          (gGens.map (blockPermOf (b0 :: rest))) (m1Gens.map (blockPermOf (b0 :: rest)))).run O = true →
        (∀ (g' m1' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
          pts'.length < pts.length →
          ConstructInvPerfInput f ℓ M_amb m g' m1' pts' →
          ConstructInvSpecOut 6 f ℓ M_amb g' m1' pts' ((rec g' m1' pts').run O) ∧
          (rec g' m1' pts').cost O ≤ C_rec * 2 ^ (E * pts'.length) * (M_amb + inSize f a + 2) ^ F) →
        let prog := constructInvStep2BodyP f a M_amb rec b0 rest gGens m1Gens
        ConstructInvSpecOut 6 f ℓ M_amb gGens m1Gens pts (prog.run O) ∧
        prog.cost O ≤ C_s2 * 2 ^ (E_s2 * pts.length) * (M_amb + inSize f a + 2) ^ F_s2 +
          C_rec * 2 ^ (E * (pts.length - 1)) * (M_amb + inSize f a + 2) ^ F := by
  obtain ⟨Kst, hKst⟩ := cost_actionStabP hO
  obtain ⟨Ks1, hKs1⟩ := cost_constructInvStep1ReduceP hO
  obtain ⟨Ksym, hKsym⟩ := cost_symmetrizeSLPP hO hA
  obtain ⟨Ksep, hKsep⟩ := cost_sepBlockProdsP hO hA
  obtain ⟨Kbfs, hKbfs⟩ := cost_stabChain_cosetBFS_memChain_le hO
  obtain ⟨Ksp, hKsp⟩ := cost_sepPairsRelabelP hO hA
  let C_s2 : ℕ :=
    2 * (Kst * 4 ^ Kst) + Ks1 * 4 ^ Ks1 + Ksym * 3000 ^ Ksym + Ksep * 4 ^ Ksep +
      2 * (Kbfs * 4 ^ Kbfs) + Ksp * 6000 ^ Ksp + Ksym * 6000 ^ Ksym + 1
  let E_s2 : ℕ := max Ks1 (max (2 * Ksym) (max (3 * Ksp) (3 * Ksym)))
  let F_s2 : ℕ := max (2 * Kst) (max (2 * Ks1) (max (3 * Ksym)
    (max (3 * Ksep) (max (2 * Kbfs) (3 * Ksp + 4)))))
  refine ⟨C_s2, E_s2, F_s2, fun C_rec E F f a ℓ M_amb m rec pts b0 rest gGens m1Gens
      hE hg hIn hIs h2B hb0_2 hB_mul hBall hB_trans hbSurj hrec => ?_⟩
  classical
  let n := f.natDegree
  let B := b0 :: rest
  let d := B.length
  let b := b0.length
  let r := pts.length
  let G := genGroup gGens
  let M₁ := genGroup m1Gens
  let idx0 : Fin B.length := ⟨0, Nat.zero_lt_succ _⟩
  let B_cb := 10 * n + 4 * Nat.size (M_amb + 2) + 20
  have hM₁_gal := constructInvPerfInput_M1_gal_le hIn
  obtain ⟨hr5, hrn, hn0⟩ := constructInvPerfInput_n_pos hIn
  obtain ⟨hnd, hm5, hmr, hglen, hmlen, hGGal, hM₁G, hM₁_idx, hGpts, hM₁_6, M, hMM₁, _hM_norm, hKer, φ, hφ_surj, hφ_ker⟩ := hIn
  have hb_2r : 2 * b ≤ r := by
    calc 2 * b ≤ d * b := Nat.mul_le_mul_right b h2B
      _ = b * d := mul_comm d b
      _ = r := hB_mul
  have hb_lt_r : b < r := by omega
  have hb_le_n : b ≤ n := (hBall b0 List.mem_cons_self)
  have hd_le_r : d ≤ r := by
    calc d = 1 * d := (one_mul d).symm
      _ ≤ b * d := Nat.mul_le_mul_right d (by omega)
      _ = r := hB_mul
  have hd_le_n : d ≤ n := hd_le_r.trans hrn
  let φ_top := induceOnPtsBlocksHom pts B G hIs hGpts
  have hBG : genGroup (gGens.map (blockPermOf B)) = (⊤ : Subgroup G).map φ_top := by
    rw [← Subgroup.subgroupOf_self G]
    exact genGroup_map_blockPermOf_eq hIs hGpts le_rfl rfl
  have hBU : genGroup (m1Gens.map (blockPermOf B)) = (M₁.subgroupOf G).map φ_top :=
    genGroup_map_blockPermOf_eq hIs hGpts hM₁G rfl
  have hG_B_le : genGroup (gGens.map (blockPermOf B)) ≤ genGroup (m1Gens.map (blockPermOf B)) :=
    (isSubgroupGenP_spec O B.length _ _).1 hbSurj
  have hM₁_B_eq : (M₁.subgroupOf G).map φ_top = (⊤ : Subgroup G).map φ_top :=
    le_antisymm (Subgroup.map_mono le_top) (by rw [← hBU, ← hBG]; exact hG_B_le)
  have himp := imprim_surj_iff_not_kblk_le hm5 (hMM₁.trans hM₁G) hM₁G hMM₁ hM₁_idx φ hφ_surj hφ_ker φ_top
  have hNotK : ¬ φ_top.ker.map G.subtype ≤ M := by
    intro hKM
    have hKM₁ : φ_top.ker.map G.subtype ≤ M₁ := himp.1.2 hKM
    exact himp.2.1 hM₁_B_eq hKM₁
  have hsubp := imprim_kblk_not_le_subprops hm5 (rfl : B = b0 :: rest) hIs hGpts hB_trans
    (hMM₁.trans hM₁G) hM₁G hMM₁ hM₁_idx hKer φ hφ_surj hφ_ker hNotK
  dsimp only at hsubp
  obtain ⟨hGB0_idx, hB0_norm, ⟨hφB0_surj, hφB0_ker⟩, hM₁B0_idx, hM₁B0_relM₁, hKerB0⟩ := hsubp
  let G_B0 : Subgroup (Perm (Fin n)) :=
    { carrier := { g | g ∈ G ∧ blockPermOf B g idx0 = idx0 }
      one_mem' := ⟨G.one_mem, by
        have := φ_top.map_one; change blockPermOf B 1 = 1 at this; simp [this]⟩
      mul_mem' := fun {x y} hx hy => ⟨G.mul_mem hx.1 hy.1, by
        have := φ_top.map_mul ⟨x, hx.1⟩ ⟨y, hy.1⟩
        change blockPermOf B (x * y) = blockPermOf B x * blockPermOf B y at this
        rw [this, Perm.mul_apply, hy.2, hx.2]⟩
      inv_mem' := fun {x} hx => ⟨G.inv_mem hx.1, by
        have := φ_top.map_inv ⟨x, hx.1⟩
        change blockPermOf B x⁻¹ = (blockPermOf B x)⁻¹ at this
        rw [this, Perm.inv_def, Equiv.symm_apply_eq]; exact hx.2.symm⟩ }
  let G_B0_le : G_B0 ≤ G := fun _ h => h.1
  have hb0_nd : b0.Nodup := (hIs.2.1 b0 List.mem_cons_self).2.1
  have hb0_pts : ∀ x ∈ b0, x ∈ pts := (hIs.2.1 b0 List.mem_cons_self).2.2
  have hGB0_b0 : ∀ g ∈ G_B0, ∀ x ∈ b0, g x ∈ b0 := fun g hg x hx => by
    have hm := blockPermOf_pts_spec hIs hGpts hg.1 idx0 x hx
    change g x ∈ B[blockPermOf B g idx0] at hm
    have hb_eq : B[blockPermOf B g idx0] = B[idx0] := congrArg (fun i : Fin B.length => B[i]) hg.2
    rw [hb_eq] at hm
    exact hm
  -- Step A: actionStabP for G and M₁
  have hactG := isLeftAction_blockPermOf hIs hGpts (le_rfl : G ≤ G)
  have hactM₁ := isLeftAction_blockPermOf hIs hGpts hM₁G
  have hfinG : ∃ S : Finset (Fin B.length), S.card ≤ B.length ∧
      ∀ g ∈ G, blockPermOf B g idx0 ∈ S :=
    ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
  have hfinM₁ : ∃ S : Finset (Fin B.length), S.card ≤ B.length ∧
      ∀ g ∈ M₁, blockPermOf B g idx0 ∈ S :=
    ⟨Finset.univ, by simp, fun _ _ => Finset.mem_univ _⟩
  set stG := (actionStabP (fun g i => blockPermOf B g i) gGens idx0 B.length).run O
  set stM₁ := (actionStabP (fun g i => blockPermOf B g i) m1Gens idx0 B.length).run O
  have hstG_sp := actionStabP_spec O (Nat.le_of_lt h2B) hactG hfinG
  have hstM₁_sp := actionStabP_spec O (Nat.le_of_lt h2B) hactM₁ hfinM₁
  have hstG_eq : genGroup stG.1 = G_B0 := by
    rw [hstG_sp.1]; ext g; rfl
  have hstM₁_eq : genGroup stM₁.1 = M₁ ⊓ G_B0 := by
    rw [hstM₁_sp.1]; ext g
    change (g ∈ M₁ ∧ blockPermOf B g idx0 = idx0) ↔ g ∈ M₁ ∧ g ∈ G ∧ blockPermOf B g idx0 = idx0
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hM₁G h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  -- Step B: Step-1 reduction on (b0, stG.1, stM₁.1)
  let φ_B0 : G_B0 →* alternatingGroup (Fin m) := φ.comp (Subgroup.inclusion G_B0_le)
  let inclA : alternatingGroup (Fin m) →* Perm (Fin m) := (alternatingGroup (Fin m)).subtype
  let φ_B0_perm : genGroup stG.1 →* Perm (Fin m) :=
    (inclA.comp φ_B0).comp (MulEquiv.subgroupCongr hstG_eq).toMonoidHom
  have hAlt_B0 : alternatingGroup (Fin m) ≤ φ_B0_perm.range := fun σ hσ => by
    obtain ⟨g, hg⟩ := hφB0_surj ⟨σ, hσ⟩
    exact ⟨⟨g.1, hstG_eq.symm ▸ g.2⟩, congrArg Subtype.val hg⟩
  have hφB0_ker' : φ_B0_perm.ker.map (genGroup stG.1).subtype ≤ genGroup stM₁.1 := by
    rintro _ ⟨⟨g, hg⟩, hker, rfl⟩
    have hgB0 : g ∈ G_B0 := hstG_eq ▸ hg
    have hg_ker : (⟨g, hgB0⟩ : G_B0) ∈ φ_B0.ker := Subtype.ext (by
      change inclA (φ_B0 ⟨g, hgB0⟩) = 1; exact hker)
    have hgM : g ∈ M ⊓ G_B0 := by
      have : (⟨g, hgB0⟩ : G_B0) ∈ (M ⊓ G_B0).subgroupOf G_B0 := hφB0_ker ▸ hg_ker
      exact this
    rw [hstM₁_eq]; exact ⟨hMM₁ hgM.1, hgM.2⟩
  have hK₁H_B0 : genGroup stM₁.1 ≤ genGroup stG.1 := by
    rw [hstM₁_eq, hstG_eq]; exact inf_le_right
  have hK₁idx_B0 : (genGroup stM₁.1).relIndex (genGroup stG.1) = m := by
    rw [hstM₁_eq, hstG_eq]; exact hM₁B0_idx
  have hGpts_B0 : ∀ g ∈ genGroup stG.1, ∀ x ∈ b0, g x ∈ b0 := fun g hg =>
    hGB0_b0 g (hstG_eq ▸ hg)
  have hKer_B0' : genGroup stG.1 ⊓ fixKer (.star b0) ≤ genGroup stM₁.1 := by
    rw [hstG_eq, hstM₁_eq]
    intro g hg
    have hgM := hKerB0 hg
    exact ⟨hMM₁ hgM.1, hgM.2⟩
  have hred_sp := constructInvStep1ReduceP_spec O hPS hm5 b0 hb0_nd stG.1 stM₁.1
    hK₁H_B0 hK₁idx_B0 hGpts_B0 hKer_B0' φ_B0_perm hAlt_B0 hφB0_ker'
  set red := (constructInvStep1ReduceP n b0 stG.1 stM₁.1).run O
  have hm_le_b : m ≤ b := hred_sp.1
  have hredG_le_GB0 : genGroup red.gGens ≤ G_B0 := hstG_eq ▸ hred_sp.2.2.2.1
  have hredG_gal : genGroup red.gGens ≤ GalLab f ℓ := hredG_le_GB0.trans (G_B0_le.trans hGGal)
  have hredM₁_le : genGroup red.m1Gens ≤ genGroup red.gGens := by
    rw [hred_sp.2.2.2.2.2.2.2.2.1]; exact inf_le_left
  have hredG_b0 : ∀ g ∈ genGroup red.gGens, ∀ x ∈ b0, g x ∈ b0 := fun g hg =>
    hGB0_b0 g (hredG_le_GB0 hg)
  have hredM₁_relB0 : (genGroup red.m1Gens).relIndex (genGroup stM₁.1) ≤ 6 ^ (b - 1) := by
    have htr_le := relIndex_le_length_of_isLeftTransversal
      (by rw [hred_sp.2.2.2.2.2.2.2.2.1]; exact inf_le_right : genGroup red.m1Gens ≤ genGroup stM₁.1)
      hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact htr_le.trans hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hredM₁_le_M₁B0 : genGroup red.m1Gens ≤ M₁ ⊓ G_B0 :=
    hstM₁_eq ▸ (hred_sp.2.2.2.2.2.2.2.2.1 ▸ inf_le_right)
  have hMamb_sub := step2_Mamb_invariant h2B (hm5.trans hm_le_b) ((mul_comm _ _).trans hB_mul)
    (hM₁G.trans hGGal) inf_le_left hredM₁_le_M₁B0
    hM₁_6 hM₁B0_relM₁ (hstM₁_eq ▸ hredM₁_relB0)
  have hIn_b0 : ConstructInvPerfInput f ℓ M_amb m red.gGens red.m1Gens b0 := by
    refine ⟨hb0_nd, hm5, hm_le_b, hred_sp.2.1, hred_sp.2.2.1, hredG_gal, hredM₁_le,
      hred_sp.2.2.2.2.2.2.2.2.2.2.2.1, hredG_b0, hMamb_sub.2, ?_⟩
    obtain ⟨φ_G', hφG'_surj, hφG'_ker⟩ := hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨genGroup red.gGens ⊓ φ_B0_perm.ker.map (genGroup stG.1).subtype,
      hred_sp.2.2.2.2.2.2.2.2.2.1, hred_sp.2.2.2.2.2.2.2.2.2.2.1, hred_sp.2.2.2.2.2.2.2.1,
      φ_G', hφG'_surj, hφG'_ker⟩
  -- Step C: recursive call on b0 and symmetrization w₁
  have hrec_call := hrec red.gGens red.m1Gens b0 hb_lt_r hIn_b0
  set w_p := (rec red.gGens red.m1Gens b0).run O
  have hw_p_out : ConstructInvSpecOut 6 f ℓ M_amb red.gGens red.m1Gens b0 w_p := hrec_call.1
  have hB0_gal_M : (M₁ ⊓ G_B0).relIndex (GalLab f ℓ) ≤ M_amb + 1 :=
    hMamb_sub.1.trans (Nat.le_succ _)
  have hw_p_stab_le : ∀ g ∈ G_B0, slpVal ℓ (w_p.relabel ⇑g) = slpVal ℓ w_p → g ∈ M₁ ⊓ G_B0 := by
    have hstab := constructInvStep1ReduceP_stab_le O hPS ℓ hm5 b0 hb0_nd stG.1 stM₁.1
      (hstG_eq ▸ G_B0_le.trans hGGal) hK₁H_B0 hK₁idx_B0 hGpts_B0 hKer_B0'
      φ_B0_perm hAlt_B0 hφB0_ker'
    intro g hgB0 hfix
    have h1 := hstab w_p (fun x hx => hw_p_out.2.2.2.2.2 x hx) g (hstG_eq.symm ▸ hgB0) hfix
    rwa [hstM₁_eq] at h1
  have hw1_sp := symmetrizeSLPP_normStab_spec hO hg
    (G_B0_le.trans hGGal) inf_le_right hredM₁_le_M₁B0 hB0_gal_M
    (hstM₁_eq ▸ hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    (by have h := hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; rwa [hstG_eq, hstM₁_eq] at h)
    hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    hw_p_out.1 (fun w hw => (hw_p_out.2.2.2.2.2 w (hredM₁_le hw)).2 hw)
    hw_p_stab_le
  set w₁ := (symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).run O
  have hw1_vars : w₁.VarsIn b0 := symmetrizeSLPP_varsIn O hw_p_out.2.1 fun c hc =>
    hGB0_b0 c (hstM₁_eq ▸ hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 c hc).2
  have hbits_w1 : bitLen ((red.ts_K1M1.length * red.ts_HK1.tail.length : ℕ) : ℤ) ≤ B_cb := by
    have htail_le : red.ts_HK1.tail.length ≤ b := by
      rw [List.length_tail]
      have h2 := hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      omega
    exact bits_Mamb_le_of_step1 hb_le_n hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 htail_le
  have hw1_cb : w₁.ConstBitsLe B_cb := hw1_sp.2.2.2.1 (by omega) hbits_w1 hw_p_out.2.2.1
  -- Step D: sepBlockProdsP, tsB0, μ, w'₁
  have hc0_sp := sepBlockProdsP_spec hO hg (M := M_amb) hIs hGpts hGGal hM₁G hM₁_gal
  set c₀ := (sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B).run O
  set sb0 := blockProdAtSLP n c₀ b0
  have hsb0_sp := blockProdAtSLP_spec.{0} n c₀ b0
  have hsb0_vars : sb0.VarsIn b0 := blockProdAtSLP_varsIn c₀ b0
  have hc0_bit : bitLen c₀ ≤ B_cb := by
    have hc0_nat : c₀.natAbs ≤ 1 + n ^ 3 := by
      rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc0_sp.1]; push_cast; linarith only [hc0_sp.2.1]
    exact (bitLen_le_4N (by omega : 2 ≤ n) hc0_nat).trans (by dsimp only [B_cb]; omega)
  have hsb0_cb : sb0.ConstBitsLe B_cb :=
    blockProdAtSLP_constBitsLe hc0_bit (by dsimp only [B_cb]; omega) b0
  have hm_le_Mamb : m ≤ M_amb := by
    have h1 : M₁.relIndex G ≤ M₁.relIndex (GalLab f ℓ) := by
      have := Subgroup.relIndex_mul_relIndex M₁ G (GalLab f ℓ) hM₁G hGGal
      rw [← this]; exact Nat.le_mul_of_pos_right _ (relIndex_pos' G (GalLab f ℓ))
    rw [← hM₁_idx]; exact h1.trans hM₁_gal
  set tildeUChain := (stabChainP n stM₁.1).run O
  have hmem_tU : ∀ g ∈ G_B0, (memChainP tildeUChain g).run O = true ↔ g ∈ M₁ ⊓ G_B0 := fun g _ => by
    rw [run_memChainP]
    exact memChain_iff (by simpa [tildeUChain, run_stabChainP, hstM₁_eq] using stabChain_spec n stM₁.1) g
  set bfsB0 := (cosetSubgroupBFSP n stG.1 (fun g => memChainP tildeUChain g) M_amb).run O
  let tsB0 := bfsB0.2
  have hbfsB0_sp := cosetSubgroupBFSP_spec O stG.1 (fun g => memChainP tildeUChain g) M_amb
    (M₁ ⊓ G_B0) (hstG_eq ▸ inf_le_right) (fun g hg' => hmem_tU g (hstG_eq ▸ hg'))
    (by rw [hstG_eq, hM₁B0_idx]; exact hm_le_Mamb)
  have htsB0_tr : IsLeftTransversal G_B0 (M₁ ⊓ G_B0) tsB0 := hstG_eq ▸ hbfsB0_sp.2.2.1
  have htsB0_len : tsB0.length = m := by
    rw [isLeftTransversal_length_eq inf_le_right htsB0_tr, hM₁B0_idx]
  have hM₁_trans : ∀ i : Fin B.length, ∃ u ∈ M₁, blockPermOf B u idx0 = i := by
    intro i
    obtain ⟨g, hg, hgi⟩ := hB_trans idx0 i
    have hmem : blockPermOf B g ∈ (M₁.subgroupOf G).map φ_top := by
      rw [hM₁_B_eq]; exact ⟨⟨g, hg⟩, Subgroup.mem_top _, rfl⟩
    obtain ⟨u, huM₁, hue⟩ := hmem
    refine ⟨u.1, huM₁, ?_⟩
    change (φ_top u) idx0 = i
    rw [hue]; exact hgi
  have horbU_cov : ∀ i : Fin B.length, ∃ p ∈ stM₁.2, p.1 = i := fun i => by
    obtain ⟨u, huM₁, hui⟩ := hM₁_trans i
    obtain ⟨p, hp, hpi⟩ := hstM₁_sp.2.2.2.2.2.1 u huM₁
    exact ⟨p, hp, hpi.trans hui⟩
  have horbU_len : stM₁.2.length = B.length :=
    nodup_length_eq_of_forall_mem hstM₁_sp.2.2.1 horbU_cov
  have hG'B0_def : ∀ g, g ∈ G_B0 ↔ g ∈ G ∧ blockPermOf B g idx0 = idx0 := fun _ => Iff.rfl
  have hstab_M₁ : stabOfAct hactM₁ idx0 = M₁ ⊓ G_B0 := by
    ext g
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, hM₁G h1, h2⟩, fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩⟩
  have horbU_tr : IsLeftTransversal M₁ (M₁ ⊓ G_B0) (stM₁.2.map Prod.snd) :=
    hstab_M₁ ▸ hstM₁_sp.2.2.2.2.2.2
  have hM₁B0_ne : M₁ ⊓ G_B0 ≠ G_B0 := fun heq => by
    have hrel : (M₁ ⊓ G_B0).relIndex G_B0 = 1 := by rw [heq]; exact Subgroup.relIndex_self _
    have h1m : m = 1 := hM₁B0_idx.symm.trans hrel
    exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 1 < 5) hm5) h1m
  let uMoved := (stM₁.2.filter fun p => p.1 != idx0).map Prod.snd
  let pairList := tsB0.flatMap fun t => uMoved.flatMap fun u => tsB0.map fun t' => (t, u * t')
  let testSep : ℤ → GProg Bool := fun k =>
    sepPairsRelabelP f a (B.length * M_amb) (slpAddConstMul w₁ sb0 k) pairList
  have hsep_ex := (subcase4b_mu_sep_exists hO hg (rfl : B = b0 :: rest) hIs hGpts hGGal hM₁G
    hM₁_gal hG'B0_def le_rfl inf_le_right hstM₁_sp.2.2.1 hstM₁_sp.2.2.2.2.1 horbU_tr
    htsB0_tr hw1_sp.1 hw1_sp.2.2.2.2 hc0_sp.2.2).2
  have hmu_sp := findSepIntP_spec O 1 pairList.length testSep hsep_ex
  set μ := (findSepIntP 1 pairList.length testSep).run O
  have huMoved_len : uMoved.length ≤ d := by
    simp only [uMoved, List.length_map]
    exact (List.length_filter_le _ _).trans horbU_len.le
  have hpair_len_mul : pairList.length ≤ m * d * m := by
    have h1 : pairList.length ≤ tsB0.length * (d * m) := by
      refine flatMap_length_le tsB0 _ (d * m) fun _ _ => ?_
      refine (flatMap_length_le uMoved _ m fun _ _ => by simp [htsB0_len]).trans ?_
      exact Nat.mul_le_mul_right m huMoved_len
    rw [htsB0_len] at h1
    exact h1.trans_eq (by ring)
  have hpair_len_nM : pairList.length ≤ n * M_amb * M_amb := by
    have hd_le_62r : d ≤ 6 ^ (2 * r) :=
      (hd_le_r.trans Nat.lt_two_pow_self.le).trans
        ((Nat.pow_le_pow_right (by omega) (by omega : r ≤ 2 * r)).trans
          (Nat.pow_le_pow_left (by decide) _))
    have hdM : d ≤ M_amb := hd_le_62r.trans
      (le_trans (Nat.le_mul_of_pos_left _ (relIndex_pos' M₁ (GalLab f ℓ))) hM₁_6)
    exact hpair_len_mul.trans (Nat.mul_le_mul (Nat.mul_le_mul (hmr.trans hrn) hdM) hm_le_Mamb)
  have hmu_bits : bitLen μ ≤ B_cb := by
    have h1 : μ.natAbs ≤ 1 + pairList.length := by
      have h0mu : (0 : ℤ) ≤ μ := le_trans (by decide) hmu_sp.1
      exact Int.ofNat_le.1 (by rw [Int.natAbs_of_nonneg h0mu]; simpa using hmu_sp.2.1)
    exact bits_Mamb_le_sep (h1.trans (Nat.add_le_add_left hpair_len_nM 1))
  let w'₁ := slpAddConstMul w₁ sb0 μ
  have hw'1_sp := slpAddConstMul_spec.{0} hw1_sp.1 hsb0_sp.1 μ
  have hw'1_vars : w'₁.VarsIn pts :=
    slpAddConstMul_varsIn μ (SLP.varsIn_mono hb0_pts hw1_vars) (SLP.varsIn_mono hb0_pts hsb0_vars)
  have hw'1_cb : w'₁.ConstBitsLe B_cb := slpAddConstMul_constBitsLe hw1_cb hsb0_cb hmu_bits
  -- Step E: W' = M₁ and final symmetrization to z
  have hW'_all := subcase4b_W'_spec hO hg (rfl : B = b0 :: rest) hIs hGpts hGGal hM₁G hM₁_gal
    hG'B0_def le_rfl inf_le_right hM₁B0_ne hstM₁_sp.2.2.1 hstM₁_sp.2.2.2.2.1 horbU_cov horbU_tr
    htsB0_tr hw1_sp.1 hw1_sp.2.2.2.2 hc0_sp.2.2 μ hmu_sp.2.2
  obtain ⟨W', hW'G, hM₁W', _, _, hmul_W', _, hW'_orb_tr, hW'_fix, hW'_diff⟩ := hW'_all
  have hW'_eq : W' = M₁ := by
    have hidx1 : M₁.relIndex W' = 1 := by
      have hpos : 1 ≤ M₁.relIndex W' := relIndex_pos' M₁ W'
      rw [hM₁B0_idx, hM₁_idx] at hmul_W'
      nlinarith only [hmul_W', hpos, hm5]
    apply le_antisymm _ hM₁W'
    intro w hw
    obtain ⟨q₀, hq₀⟩ := Nat.card_eq_one_iff_exists.1 hidx1
    have heq : QuotientGroup.mk (⟨w, hw⟩ : W') = QuotientGroup.mk (1 : W') :=
      (hq₀ _).trans (hq₀ _).symm
    have hmem : (1 : W')⁻¹ * ⟨w, hw⟩ ∈ M₁.subgroupOf W' := QuotientGroup.eq.1 heq.symm
    rw [inv_one, one_mul] at hmem
    exact hmem
  set m1Chain := (stabChainP n m1Gens).run O
  have hmem_M₁ : ∀ g ∈ G, (memChainP m1Chain g).run O = true ↔ g ∈ M₁ := fun g _ => by
    rw [run_memChainP]
    exact memChain_iff (by simpa [m1Chain, run_stabChainP] using stabChain_spec n m1Gens) g
  set bfsM₁ := (cosetSubgroupBFSP n gGens (fun g => memChainP m1Chain g) M_amb).run O
  let tsGM₁ := bfsM₁.2
  have hbfsM₁_sp := cosetSubgroupBFSP_spec O gGens (fun g => memChainP m1Chain g) M_amb
    M₁ hM₁G hmem_M₁ (hM₁_idx.symm ▸ hm_le_Mamb)
  have htsGM₁_tr : IsLeftTransversal G M₁ tsGM₁ := hbfsM₁_sp.2.2.1
  have htsGM₁_hd : tsGM₁.head? = some 1 := hbfsM₁_sp.2.2.2.1
  have htsGM₁_len : tsGM₁.length = m := by
    rw [isLeftTransversal_length_eq hM₁G htsGM₁_tr, hM₁_idx]
  have hW'_eq' : W' = genGroup m1Gens := hW'_eq
  have hz_sp := subcase4b_symm_zW'_spec hO hg hGGal hM₁G hM₁_gal hw'1_sp.1 hw'1_vars
    (fun p hp => hGpts p.2 (hM₁G (hstM₁_sp.2.2.2.2.1 p hp).1))
    (by rw [← hW'_eq']; exact hW'_orb_tr) (by rw [← hW'_eq']; exact hW'_fix)
    (by rw [← hW'_eq']; exact hW'_diff) htsGM₁_tr htsGM₁_hd
  set z := (symmetrizeSLPP f a M_amb w'₁ (stM₁.2.map Prod.snd) tsGM₁).run O
  have hbits_z : bitLen ((stM₁.2.length * tsGM₁.tail.length : ℕ) : ℤ) ≤ B_cb := by
    have htail_le : tsGM₁.tail.length ≤ n := by
      rw [List.length_tail, htsGM₁_len]; exact (Nat.sub_le m 1).trans (hmr.trans hrn)
    have hlt : stM₁.2.length * tsGM₁.tail.length < 2 ^ (2 * n + 1) := by
      have h1 : stM₁.2.length < 2 ^ n := by rw [horbU_len]; exact (hd_le_n.trans_lt Nat.lt_two_pow_self)
      have h2 : tsGM₁.tail.length < 2 ^ n := htail_le.trans_lt Nat.lt_two_pow_self
      calc stM₁.2.length * tsGM₁.tail.length < 2 ^ n * 2 ^ n := Nat.mul_lt_mul'' h1 h2
        _ = 2 ^ (2 * n) := (pow_add 2 n n).symm.trans (by rw [← two_mul])
        _ < 2 ^ (2 * n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _)
    unfold bitLen; rw [Int.natAbs_natCast]; have := Nat.size_le.2 hlt; omega
  have hmeas := step2_rec_meas_le h2B (hm5.trans hm_le_b) ((mul_comm _ _).trans hB_mul)
    hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hw_p_out.2.2.2.1 hw_p_out.2.2.2.2.1
  have hw'1_g_le : w'₁.gates.length ≤ (2 + red.ts_K1M1.length * (w_p.gates.length + 2)) + (2 + 3 * b) + 3 := by
    rw [hw'1_sp.2.2.1, hsb0_sp.2.2.1, hw1_sp.2.1]
  have hw'1_d_le : w'₁.deg ≤ max (1 + red.ts_K1M1.length * (max w_p.deg 1 + 1)) (1 + 2 * b) + 2 := by
    refine hw'1_sp.2.2.2.1.trans ?_
    exact Nat.add_le_add_right (max_le_max hw1_sp.2.2.1 hsb0_sp.2.2.2.1) 2
  have hz_g_le : z.gates.length + 3 ≤ 100 * r * 6 ^ r * (n + 2) := by
    have h1 : z.gates.length ≤ d * (((2 + red.ts_K1M1.length * (w_p.gates.length + 2)) + (2 + 3 * b) + 3) + 2) + 2 := by
      rw [hz_sp.2.2.1, horbU_len]; exact Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.add_le_add_right hw'1_g_le 2)) 2
    exact (Nat.add_le_add_right h1 3).trans hmeas.1
  have hz_d_le : z.deg ≤ 100 * r * 6 ^ r * (n + 2) := by
    refine (hz_sp.2.2.2.1.trans ?_).trans hmeas.2
    rw [horbU_len]; gcongr
  have hrun_eq : (constructInvStep2BodyP f a M_amb rec b0 rest gGens m1Gens).run O = z := by
    dsimp only [constructInvStep2BodyP, bfsSubP, n, B, idx0, z, w'₁, μ, testSep, pairList, uMoved,
      tsB0, bfsB0, tildeUChain, sb0, c₀, w₁, w_p, red, stM₁, stG, tsGM₁, bfsM₁, m1Chain]
    simp only [Prog.run_bind]
  refine ⟨?_, ?_⟩
  · rw [hrun_eq]
    exact ⟨hz_sp.1, hz_sp.2.1, hz_sp.2.2.2.2.1 B_cb (by omega) hbits_z hw'1_cb,
      hz_g_le, hz_d_le, hz_sp.2.2.2.2.2⟩
  -- Step F: Cost bound
  set X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_in : n ≤ inSize f a := natDegree_le_inSize f a
  have hn_X : n ≤ X₀ := hn_in.trans (by omega)
  have hnn : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
  have hX_X2 : X₀ ≤ X₀ ^ 2 := Nat.le_self_pow (by omega) X₀
  have h4_X2 : 4 ≤ X₀ ^ 2 := (Nat.mul_le_mul hX2 hX2).trans_eq (sq X₀).symm
  have hB_cb_X : B_cb + 1 ≤ 20 * X₀ := by
    have hsz : Nat.size (M_amb + 2) ≤ M_amb + 2 := Nat.size_le.2 Nat.lt_two_pow_self
    dsimp only [B_cb]; omega
  have hb_r1 : b ≤ r - 1 := by omega
  have hr1 : 1 ≤ r := by omega
  have h6b_23b : 6 ^ b ≤ 2 ^ (3 * b) :=
    (Nat.pow_le_pow_left (by decide : 6 ≤ 2 ^ 3) b).trans_eq (by rw [← pow_mul])
  have h6b1_23b : 6 ^ (b - 1) ≤ 2 ^ (3 * b) := (Nat.pow_le_pow_right (by omega) (Nat.sub_le b 1)).trans h6b_23b
  have h3b_2r : 2 ^ (3 * b) ≤ 2 ^ (2 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have h6b_3r : 2 ^ (6 * b) ≤ 2 ^ (3 * r) := Nat.pow_le_pow_right (by omega) (by omega)
  have h23b1 : 1 ≤ 2 ^ (3 * b) := Nat.one_le_pow _ _ (by omega)
  have h26b1 : 1 ≤ 2 ^ (6 * b) := Nat.one_le_pow _ _ (by omega)
  have h23r1 : 1 ≤ 2 ^ (3 * r) := Nat.one_le_pow _ _ (by omega)
  have hX_3 : X₀ ≤ X₀ ^ 3 := Nat.le_self_pow (by omega) X₀
  have hw_p_meas : w_p.gates.length ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 ∧
      w_p.deg ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 ∧ w_p.size ≤ 2000 * 2 ^ (3 * b) * X₀ ^ 3 := by
    have hb_X : b ≤ X₀ := hb_le_n.trans hn_X
    have hn2_X : n + 2 ≤ X₀ := by omega
    have hg1 : w_p.gates.length ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 := by
      calc w_p.gates.length ≤ 100 * b * 6 ^ b * (n + 2) := (Nat.le_add_right _ 3).trans hw_p_out.2.2.2.1
        _ ≤ 100 * X₀ * 2 ^ (3 * b) * X₀ := by gcongr
        _ = 100 * 2 ^ (3 * b) * X₀ ^ 2 := by ring
    have hd1 : w_p.deg ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 := by
      calc w_p.deg ≤ 100 * b * 6 ^ b * (n + 2) := hw_p_out.2.2.2.2.1
        _ ≤ 100 * X₀ * 2 ^ (3 * b) * X₀ := by gcongr
        _ = 100 * 2 ^ (3 * b) * X₀ ^ 2 := by ring
    have hs1 : w_p.size ≤ 2000 * 2 ^ (3 * b) * X₀ ^ 3 :=
      (SLP.size_le_of_constBitsLe hw_p_out.2.2.1).trans
        ((Nat.mul_le_mul hg1 hB_cb_X).trans_eq (by ring))
    exact ⟨hg1, hd1, hs1⟩
  have hw1_meas : w₁.gates.length ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 ∧
      w₁.deg ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 ∧ w₁.size ≤ 4000 * 2 ^ (6 * b) * X₀ ^ 3 := by
    have hkts : red.ts_K1M1.length ≤ 2 ^ (3 * b) :=
      hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h6b1_23b
    have h2X : 2 * 2 ^ (3 * b) + 2 ≤ 100 * 2 ^ (6 * b) * X₀ ^ 2 := by
      have h21 : 2 ^ (3 * b) ≤ 2 ^ (6 * b) := Nat.pow_le_pow_right (by omega) (by omega)
      have h4le : 4 * 2 ^ (6 * b) ≤ 100 * 2 ^ (6 * b) * X₀ ^ 2 := by nlinarith only [h26b1, h4_X2]
      omega
    have hpow : 2 ^ (3 * b) * (100 * 2 ^ (3 * b) * X₀ ^ 2) = 100 * 2 ^ (6 * b) * X₀ ^ 2 := by
      rw [show 6 * b = 3 * b + 3 * b by ring, pow_add]; ring
    have hg1 : w₁.gates.length ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 := by
      rw [hw1_sp.2.1]
      have hm1 := Nat.mul_le_mul hkts (Nat.add_le_add_right hw_p_meas.1 2)
      linarith only [hm1, hpow, h2X]
    have hd1 : w₁.deg ≤ 200 * 2 ^ (6 * b) * X₀ ^ 2 := by
      have hm1 := Nat.mul_le_mul hkts (show max w_p.deg 1 + 1 ≤ 100 * 2 ^ (3 * b) * X₀ ^ 2 + 2 by
        have := hw_p_meas.2.1; omega)
      exact hw1_sp.2.2.1.trans (by linarith only [hm1, hpow, h2X])
    have hs1 : w₁.size ≤ 4000 * 2 ^ (6 * b) * X₀ ^ 3 :=
      (SLP.size_le_of_constBitsLe hw1_cb).trans ((Nat.mul_le_mul hg1 hB_cb_X).trans_eq (by ring))
    exact ⟨hg1, hd1, hs1⟩
  have hc0_b : bitLen c₀ ≤ 4 * X₀ := bitLen_le_4N hX2 <| by
    rw [← Int.ofNat_le, Int.natAbs_of_nonneg hc0_sp.1]; push_cast
    have hnx : (n : ℤ) ^ 3 ≤ (X₀ : ℤ) ^ 3 := by exact_mod_cast Nat.pow_le_pow_left hn_X 3
    linarith only [hc0_sp.2.1, hnx]
  have hsb0_sz : sb0.size ≤ 10 * X₀ := by
    rw [hsb0_sp.2.2.2.2]
    have hb1 : bitLen 1 = 2 := by unfold bitLen; simp
    have : b ≤ X₀ := hb_le_n.trans hn_X
    omega
  have hE_meas : ∀ (m₀ : ℤ), bitLen m₀ ≤ 4 * X₀ →
      (slpAddConstMul w₁ sb0 m₀).size ≤ 4100 * 2 ^ (3 * r) * X₀ ^ 3 ∧
      (slpAddConstMul w₁ sb0 m₀).deg ≤ 250 * 2 ^ (3 * r) * X₀ ^ 2 :=
    step2_E_meas_aux hX1 hX2 (hb_le_n.trans hn_X) h23r1 hw1_sp.1 hsb0_sp.1
      (hw1_meas.2.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6b_3r)))
      (hw1_meas.2.1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h6b_3r)))
      hsb0_sz hsb0_sp.2.2.2.1
  have hd_X : B.length ≤ X₀ := hd_le_n.trans hn_X
  have h1 : (actionStabP (fun g i => blockPermOf B g i) gGens idx0 B.length).cost O ≤ Kst * 4 ^ Kst * X₀ ^ (2 * Kst) := by
    have ha := add4_le_4M (hd_X.trans hX_X2) (hn_X.trans hX_X2) (hglen.trans hnn) (le_trans (by decide : 2 ≤ 4) h4_X2)
    exact (hKst _ _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha Kst))
      |>.trans_eq (by rw [mul_pow, ← pow_mul]; simp only [← Nat.mul_assoc])
  have h2 : (actionStabP (fun g i => blockPermOf B g i) m1Gens idx0 B.length).cost O ≤ Kst * 4 ^ Kst * X₀ ^ (2 * Kst) := by
    have ha := add4_le_4M (hd_X.trans hX_X2) (hn_X.trans hX_X2) (hmlen.trans hnn) (le_trans (by decide : 2 ≤ 4) h4_X2)
    exact (hKst _ _ _ _ _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha Kst))
      |>.trans_eq (by rw [mul_pow, ← pow_mul]; simp only [← Nat.mul_assoc])
  have h3 : (constructInvStep1ReduceP n b0 stG.1 stM₁.1).cost O ≤ Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * r) * X₀ ^ (2 * Ks1) := by
    have ha := add4_le_4M (hn_X.trans hX_X2) (hstG_sp.2.1.trans hnn) (hstM₁_sp.2.1.trans hnn) (le_trans (by decide : 2 ≤ 4) h4_X2)
    have h2r : 2 ^ (Ks1 * b) ≤ 2 ^ (Ks1 * r) := Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left Ks1 hb_lt_r.le)
    calc _ ≤ Ks1 * 2 ^ (Ks1 * b) * (n + stG.1.length + stM₁.1.length + 2) ^ Ks1 := hKs1 n b0 stG.1 stM₁.1
      _ ≤ Ks1 * 2 ^ (Ks1 * r) * (4 * X₀ ^ 2) ^ Ks1 := Nat.mul_le_mul (Nat.mul_le_mul_left _ h2r) (Nat.pow_le_pow_left ha Ks1)
      _ = Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * r) * X₀ ^ (2 * Ks1) := by rw [mul_pow, ← pow_mul]; ac_rfl
  have h_rec_cost : (rec red.gGens red.m1Gens b0).cost O ≤ C_rec * 2 ^ (E * (r - 1)) * X₀ ^ F :=
    hrec_call.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left C_rec (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left E hb_r1))))
  have h4 : (symmetrizeSLPP f a M_amb w_p red.ts_K1M1 red.ts_HK1).cost O ≤ Ksym * 3000 ^ Ksym * 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym) := by
    have hts1 : red.ts_K1M1.length ≤ 2 ^ (3 * b) := hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h6b1_23b
    have hts2 : red.ts_HK1.length ≤ X₀ := hred_sp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans (max_le (hb_le_n.trans hn_X) hX1)
    have harg : M_amb + w_p.size + w_p.deg + red.ts_K1M1.length + red.ts_HK1.length + inSize f a + 2 ≤ 3000 * 2 ^ (2 * r) * X₀ ^ 3 := by
      have hX2_3 : X₀ ^ 2 ≤ X₀ ^ 3 := Nat.pow_le_pow_right hX1 (by omega)
      have h22r : 1 ≤ 2 ^ (2 * r) := Nat.one_le_pow _ _ (by omega)
      have hwp_s : w_p.size ≤ 2000 * (2 ^ (2 * r) * X₀ ^ 3) :=
        (hw_p_meas.2.2.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3b_2r))).trans_eq (Nat.mul_assoc _ _ _)
      have hwp_d : w_p.deg ≤ 100 * (2 ^ (2 * r) * X₀ ^ 3) :=
        ((hw_p_meas.2.1.trans (Nat.mul_le_mul_left _ hX2_3)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h3b_2r))).trans_eq
          (Nat.mul_assoc _ _ _)
      have hts1' : red.ts_K1M1.length ≤ 2 ^ (2 * r) * X₀ ^ 3 := (hts1.trans h3b_2r).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hX1))
      have hts2' : red.ts_HK1.length ≤ 2 ^ (2 * r) * X₀ ^ 3 := (hts2.trans hX_3).trans (Nat.le_mul_of_pos_left _ h22r)
      have hMX : M_amb + inSize f a + 2 ≤ 2 ^ (2 * r) * X₀ ^ 3 := hX_3.trans (Nat.le_mul_of_pos_left _ h22r)
      exact (add7_le_3000P hMX hwp_s hwp_d hts1' hts2').trans_eq (Nat.mul_assoc _ _ _).symm
    calc _ ≤ Ksym * (M_amb + w_p.size + w_p.deg + red.ts_K1M1.length + red.ts_HK1.length + inSize f a + 2) ^ Ksym :=
          hKsym f a M_amb w_p hw_p_out.1 red.ts_K1M1 red.ts_HK1
      _ ≤ Ksym * (3000 * 2 ^ (2 * r) * X₀ ^ 3) ^ Ksym := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ksym)
      _ = Ksym * 3000 ^ Ksym * 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym) := by
          rw [mul_assoc 3000 (2 ^ (2 * r)), mul_pow, mul_pow, ← pow_mul, ← pow_mul,
            show 2 * r * Ksym = 2 * Ksym * r by rw [Nat.mul_assoc, Nat.mul_comm r Ksym, ← Nat.mul_assoc]]
          simp only [← Nat.mul_assoc]
  have h5 : (sepBlockProdsP f a (B.length * B.length * M_amb + B.length) B).cost O ≤ Ksep * 4 ^ Ksep * X₀ ^ (3 * Ksep) := by
    have hM_X : M_amb ≤ X₀ := by dsimp only [X₀]; omega
    have h1 : B.length * B.length * M_amb ≤ X₀ ^ 3 :=
      (Nat.mul_le_mul (Nat.mul_le_mul hd_X hd_X) hM_X).trans_eq (by ring)
    have h3 : inSize f a + 2 ≤ X₀ ^ 3 := (by dsimp only [X₀]; omega : inSize f a + 2 ≤ X₀).trans hX_3
    have ha : B.length * B.length * M_amb + B.length + B.length + inSize f a + 2 ≤ 4 * X₀ ^ 3 := by
      rw [Nat.add_assoc (B.length * B.length * M_amb + B.length + B.length) (inSize f a) 2]
      exact add4_le_4M h1 (hd_X.trans hX_3) (hd_X.trans hX_3) h3
    exact (hKsep f a _ B fun q hq => hBall q hq).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha Ksep))
      |>.trans_eq (by rw [mul_pow, ← pow_mul]; simp only [← Nat.mul_assoc])
  have h6 : (do let tildeUChain ← stabChainP n stM₁.1; cosetSubgroupBFSP n stG.1 (fun g => memChainP tildeUChain g) M_amb).cost O ≤
      Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) := by
    have ha := add5_mid_le_4M ((by dsimp only [X₀]; omega : M_amb + n + 2 ≤ X₀).trans hX_X2)
      (hstG_sp.2.1.trans hnn) (hstM₁_sp.2.1.trans hnn)
    exact (hKbfs n M_amb stG.1 stM₁.1 (hstM₁_eq ▸ hstG_eq ▸ inf_le_right) (by rw [hstM₁_eq, hstG_eq, hM₁B0_idx]; exact hm_le_Mamb)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha Kbfs)) |>.trans_eq (by rw [mul_pow, ← pow_mul]; simp only [← Nat.mul_assoc])
  have hpair_X3 : pairList.length ≤ X₀ ^ 3 := by
    have hmX : m ≤ X₀ := (hmr.trans hrn).trans hn_X
    calc pairList.length ≤ m * d * m := hpair_len_mul
      _ ≤ X₀ * X₀ * X₀ := Nat.mul_le_mul (Nat.mul_le_mul hmX hd_X) hmX
      _ = X₀ ^ 3 := by ring
  have h7 : (findSepIntP 1 pairList.length testSep).cost O ≤ Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp + 4) := by
    have hper : ∀ k : ℕ, k ≤ pairList.length →
        (testSep ((1 + k : ℕ) : ℤ)).cost O ≤ Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp) := by
      intro k hk
      have hbk : bitLen ((1 + k : ℕ) : ℤ) ≤ 4 * X₀ :=
        bitLen_le_4N hX2 (by rw [Int.natAbs_natCast]; exact Nat.add_le_add_left (hk.trans hpair_X3) 1)
      have hEm := hE_meas ((1 + k : ℕ) : ℤ) hbk
      have harg : B.length * M_amb + slpMeasure (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)) +
          pairList.length + inSize f a + 2 ≤ 6000 * 2 ^ (3 * r) * X₀ ^ 3 := by
        unfold slpMeasure
        have hdM : B.length * M_amb ≤ 2 ^ (3 * r) * X₀ ^ 3 :=
          ((Nat.mul_le_mul hd_X (by dsimp only [X₀]; omega : M_amb ≤ X₀)).trans_eq (sq X₀).symm).trans
            ((Nat.pow_le_pow_right hX1 (by omega : 2 ≤ 3)).trans (Nat.le_mul_of_pos_left _ h23r1))
        have hsz : (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)).size ≤ 4100 * (2 ^ (3 * r) * X₀ ^ 3) :=
          hEm.1.trans_eq (Nat.mul_assoc _ _ _)
        have hdeg : (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)).deg ≤ 250 * (2 ^ (3 * r) * X₀ ^ 3) :=
          (hEm.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega)))).trans_eq (Nat.mul_assoc _ _ _)
        have hp_le : pairList.length ≤ 2 ^ (3 * r) * X₀ ^ 3 := hpair_X3.trans (Nat.le_mul_of_pos_left _ h23r1)
        have hin_le : inSize f a + 2 ≤ 2 ^ (3 * r) * X₀ ^ 3 :=
          ((by dsimp only [X₀]; omega : inSize f a + 2 ≤ X₀).trans hX_3).trans (Nat.le_mul_of_pos_left _ h23r1)
        have hsum1 := (add6_nest_le_6000P hdM hsz hdeg hp_le hin_le).trans_eq (Nat.mul_assoc _ _ _).symm
        exact (Nat.add_assoc _ (inSize f a) 2).le.trans hsum1
      calc _ ≤ Ksp * (B.length * M_amb + slpMeasure (slpAddConstMul w₁ sb0 ((1 + k : ℕ) : ℤ)) +
              pairList.length + inSize f a + 2) ^ Ksp := hKsp f a (B.length * M_amb) _ pairList
        _ ≤ Ksp * (6000 * 2 ^ (3 * r) * X₀ ^ 3) ^ Ksp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ksp)
        _ = Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp) := by
            rw [mul_assoc 6000 (2 ^ (3 * r)), mul_pow, mul_pow, ← pow_mul, ← pow_mul,
              show 3 * r * Ksp = 3 * Ksp * r by rw [Nat.mul_assoc, Nat.mul_comm r Ksp, ← Nat.mul_assoc]]
            simp only [← Nat.mul_assoc]
    have hfin := cost_findSepIntP_le O 1 pairList.length _ testSep hper
    have hpl1 : pairList.length + 1 ≤ X₀ ^ 4 := by
      have h0 : 1 ≤ X₀ ^ 3 := Nat.one_le_pow 3 X₀ hX1
      calc pairList.length + 1 ≤ X₀ ^ 3 + X₀ ^ 3 := Nat.add_le_add hpair_X3 h0
        _ = 2 * X₀ ^ 3 := by ring
        _ ≤ X₀ * X₀ ^ 3 := Nat.mul_le_mul_right _ hX2
        _ = X₀ ^ 4 := (pow_succ' X₀ 3).symm
    calc _ ≤ (pairList.length + 1) * (Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp)) := hfin
      _ ≤ X₀ ^ 4 * (Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp)) := Nat.mul_le_mul_right _ hpl1
      _ = Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp + 4) := by rw [pow_add]; ac_rfl
  have h8 : (do let m1Chain ← stabChainP n m1Gens; cosetSubgroupBFSP n gGens (fun g => memChainP m1Chain g) M_amb).cost O ≤
      Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) := by
    have ha := add5_mid_le_4M ((by dsimp only [X₀]; omega : M_amb + n + 2 ≤ X₀).trans hX_X2)
      (hglen.trans hnn) (hmlen.trans hnn)
    exact (hKbfs n M_amb gGens m1Gens hM₁G (hM₁_idx.symm ▸ hm_le_Mamb)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha Kbfs)) |>.trans_eq (by rw [mul_pow, ← pow_mul]; simp only [← Nat.mul_assoc])
  have h9 : (symmetrizeSLPP f a M_amb w'₁ (stM₁.2.map Prod.snd) tsGM₁).cost O ≤
      Ksym * 6000 ^ Ksym * 2 ^ (3 * Ksym * r) * X₀ ^ (3 * Ksym) := by
    have hmu_b4 : bitLen μ ≤ 4 * X₀ := bitLen_le_4N hX2 <| by
      have h0mu : (0 : ℤ) ≤ μ := le_trans (by decide) hmu_sp.1
      have hle : μ.natAbs ≤ 1 + pairList.length :=
        Int.ofNat_le.1 (by rw [Int.natAbs_of_nonneg h0mu]; simpa using hmu_sp.2.1)
      exact hle.trans (Nat.add_le_add_left hpair_X3 1)
    have hEm := hE_meas μ hmu_b4
    have harg : M_amb + w'₁.size + w'₁.deg + (stM₁.2.map Prod.snd).length + tsGM₁.length +
        inSize f a + 2 ≤ 6000 * 2 ^ (3 * r) * X₀ ^ 3 := by
      have hsz : w'₁.size ≤ 4100 * (2 ^ (3 * r) * X₀ ^ 3) := hEm.1.trans_eq (Nat.mul_assoc _ _ _)
      have hdg : w'₁.deg ≤ 250 * (2 ^ (3 * r) * X₀ ^ 3) :=
        (hEm.2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by omega)))).trans_eq (Nat.mul_assoc _ _ _)
      have hts1 : (stM₁.2.map Prod.snd).length ≤ 2 ^ (3 * r) * X₀ ^ 3 := by
        rw [List.length_map, horbU_len]; exact (hd_X.trans hX_3).trans (Nat.le_mul_of_pos_left _ h23r1)
      have hts2 : tsGM₁.length ≤ 2 ^ (3 * r) * X₀ ^ 3 := by
        rw [htsGM₁_len]; exact (((hmr.trans hrn).trans hn_X).trans hX_3).trans (Nat.le_mul_of_pos_left _ h23r1)
      have hMX : M_amb + inSize f a + 2 ≤ 2 ^ (3 * r) * X₀ ^ 3 :=
        hX_3.trans (Nat.le_mul_of_pos_left _ h23r1)
      exact (add7_le_6000P hMX hsz hdg hts1 hts2).trans_eq (Nat.mul_assoc _ _ _).symm
    calc _ ≤ Ksym * (M_amb + w'₁.size + w'₁.deg + (stM₁.2.map Prod.snd).length + tsGM₁.length + inSize f a + 2) ^ Ksym :=
          hKsym f a M_amb w'₁ hw'1_sp.1 (stM₁.2.map Prod.snd) tsGM₁
      _ ≤ Ksym * (6000 * 2 ^ (3 * r) * X₀ ^ 3) ^ Ksym := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left harg Ksym)
      _ = Ksym * 6000 ^ Ksym * 2 ^ (3 * Ksym * r) * X₀ ^ (3 * Ksym) := by
          rw [mul_assoc 6000 (2 ^ (3 * r)), mul_pow, mul_pow, ← pow_mul, ← pow_mul,
            show 3 * r * Ksym = 3 * Ksym * r by rw [Nat.mul_assoc, Nat.mul_comm r Ksym, ← Nat.mul_assoc]]
          simp only [← Nat.mul_assoc]
  have hstep_le : (constructInvStep2BodyP f a M_amb rec b0 rest gGens m1Gens).cost O ≤
      Kst * 4 ^ Kst * X₀ ^ (2 * Kst) + (Kst * 4 ^ Kst * X₀ ^ (2 * Kst) +
      (Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * r) * X₀ ^ (2 * Ks1) + (C_rec * 2 ^ (E * (r - 1)) * X₀ ^ F +
      (Ksym * 3000 ^ Ksym * 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym) + (Ksep * 4 ^ Ksep * X₀ ^ (3 * Ksep) +
      (Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) + (Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp + 4) +
      (Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) + Ksym * 6000 ^ Ksym * 2 ^ (3 * Ksym * r) * X₀ ^ (3 * Ksym))))))))) := by
    have h6' : (bfsSubP n M_amb stG.1 stM₁.1).cost O ≤ Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) := h6
    have h8' : (bfsSubP n M_amb gGens m1Gens).cost O ≤ Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs) := h8
    have hrun_bfsB0 : (bfsSubP n M_amb stG.1 stM₁.1).run O = bfsB0 := by
      dsimp only [bfsSubP, bfsB0, tildeUChain]; rw [Prog.run_bind]
    have hrun_bfsM₁ : (bfsSubP n M_amb gGens m1Gens).run O = bfsM₁ := by
      dsimp only [bfsSubP, bfsM₁, m1Chain]; rw [Prog.run_bind]
    dsimp only [constructInvStep2BodyP]
    refine (prog_cost_bind_subst stG _ _ rfl).le.trans (Nat.add_le_add h1 ?_)
    refine (prog_cost_bind_subst stM₁ _ _ rfl).le.trans (Nat.add_le_add h2 ?_)
    refine (prog_cost_bind_subst red _ _ rfl).le.trans (Nat.add_le_add h3 ?_)
    refine (prog_cost_bind_subst w_p _ _ rfl).le.trans (Nat.add_le_add h_rec_cost ?_)
    refine (prog_cost_bind_subst w₁ _ _ rfl).le.trans (Nat.add_le_add h4 ?_)
    refine (prog_cost_bind_subst c₀ _ _ rfl).le.trans (Nat.add_le_add h5 ?_)
    refine (prog_cost_bind_subst bfsB0 _ _ hrun_bfsB0).le.trans (Nat.add_le_add h6' ?_)
    refine (prog_cost_bind_subst μ _ _ rfl).le.trans (Nat.add_le_add h7 ?_)
    refine (prog_cost_bind_subst bfsM₁ _ _ hrun_bfsM₁).le.trans (Nat.add_le_add h8' h9)
  have hsum := step2_local_cost_sum_le
    (c1 := Kst * 4 ^ Kst * X₀ ^ (2 * Kst)) (c2 := Kst * 4 ^ Kst * X₀ ^ (2 * Kst))
    (c3 := Ks1 * 4 ^ Ks1 * 2 ^ (Ks1 * r) * X₀ ^ (2 * Ks1))
    (c4 := Ksym * 3000 ^ Ksym * 2 ^ (2 * Ksym * r) * X₀ ^ (3 * Ksym))
    (c5 := Ksep * 4 ^ Ksep * X₀ ^ (3 * Ksep)) (c6 := Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs))
    (c7 := Ksp * 6000 ^ Ksp * 2 ^ (3 * Ksp * r) * X₀ ^ (3 * Ksp + 4))
    (c8 := Kbfs * 4 ^ Kbfs * X₀ ^ (2 * Kbfs))
    hX1 (Nat.one_le_pow _ _ (by omega : 0 < 2)) (Nat.le_succ _) le_rfl le_rfl
    le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl _ le_rfl
  exact (hstep_le.trans_eq sum10_reassoc).trans (Nat.add_le_add hsum le_rfl)

end Step2Branch

end GaloisGroups.E2E.Primitive


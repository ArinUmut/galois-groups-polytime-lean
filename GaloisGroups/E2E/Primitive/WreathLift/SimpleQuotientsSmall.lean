import Mathlib
import GaloisGroups.E2E.Interface.Computable
import GaloisGroups.E2E.Main.GroupOrder
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.AlgebraicLemmas
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsBase
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsAlt
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsReg
import GaloisGroups.E2E.Primitive.WreathLift.SimpleQuotientsPullback

/-!
# Small-Group Nonabelian Simple Quotients (`|G| ≤ cap`, `Full_B_Algorithm.md` Lemma 2.1(2))

Implements CFSG-free minimal-normal-subgroup peeling `smallGroupSimpleQuotientsP` for any
permutation group `G ≤ Perm (Fin q)` with `|G| ≤ cap` and `cap < 2 ^ fuel`:
1. `minNormalClosureP`: finds `N_min = ⟨x^G⟩` (`1 ≠ x ∈ G`) minimizing `|⟨x^G⟩|`, hence minimal
   nontrivial normal in `G`.
2. Complement branch (`N_min ⊓ M = ⊥`): tests `M = C_G(N_min)` (including `M = ⊥` when `N_min = G`).
3. Quotient branch (`N_min ≤ M`, `|N_min| < |G|`): recurses on `G / N_min` (`|G / N_min| ≤ cap / 2`)
   and lifts via `pullbackQuotMapP`.
4. Proves `60 ^ res.length ≤ Nat.card (genGroup gGens)` unconditionally, soundness, completeness,
   and `(fuel + 1) * K * (max q cap + target.qDeg + gGens.length + 2) ^ K` cost.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.SimpleQuotients

open Equiv MulAction
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## 1. Elementary subgroup cardinality, quotient transfer, and minimality helpers -/

section Helpers

lemma card_subgroup_eq_list_length {α : Type*} [DecidableEq α] [Group α]
    (S : Subgroup α) {l : List α} (hnd : l.Nodup) (hmem : ∀ x, x ∈ l ↔ x ∈ S) :
    Nat.card S = l.length := by
  let e : S ≃ {x : α // x ∈ l.toFinset} :=
    { toFun := fun s => ⟨s.1, List.mem_toFinset.2 ((hmem s.1).2 s.2)⟩
      invFun := fun s => ⟨s.1, (hmem s.1).1 (List.mem_toFinset.1 s.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup hnd]

lemma isSimpleNonabelianTarget_card_ge_60
    (target : SimpleTarget) {G : Type*} [Group G] [Finite G]
    (hT : IsSimpleNonabelianTarget target G) : 60 ≤ Nat.card G := by
  cases target with
  | alt m =>
    rcases hT with ⟨hm, ⟨e⟩⟩
    have hm2 : 2 ≤ m := by omega
    have hc : Nat.card G = Nat.card (alternatingGroup (Fin m)) := Nat.card_congr e.toEquiv
    have h2 : 2 * Nat.card (alternatingGroup (Fin m)) = m.factorial :=
      two_mul_card_alternatingGroup_fin hm2
    have hm5 : 120 ≤ m.factorial := by
      have h5 : Nat.factorial 5 = 120 := by decide
      rw [← h5]
      exact Nat.factorial_le hm
    omega
  | order B =>
    rcases hT with ⟨hB, hcard, _, _⟩
    omega

lemma quotient_equiv_of_ker_le {G Q : Type*} [Group G] [Group Q]
    (π : G →* Q) (hsurj : Function.Surjective π)
    (M : Subgroup G) [M.Normal] (hker : π.ker ≤ M) :
    let M_q : Subgroup Q := M.map π
    ∃ (_ : M_q.Normal),
      (∀ g : G, π g ∈ M_q ↔ g ∈ M) ∧
      Nonempty ((Q ⧸ M_q) ≃* (G ⧸ M)) := by
  intro M_q
  have hM_norm : M_q.Normal := Subgroup.Normal.map ‹M.Normal› π hsurj
  have hmem : ∀ g : G, π g ∈ M_q ↔ g ∈ M := by
    intro g
    constructor
    · rintro ⟨x, hxM, hpx⟩
      have hdiv : g * x⁻¹ ∈ π.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hpx, mul_inv_cancel]
      have hgx : g * x⁻¹ ∈ M := hker hdiv
      have heq : g = (g * x⁻¹) * x := by group
      rw [heq]
      exact M.mul_mem hgx hxM
    · intro hgM
      exact ⟨g, hgM, rfl⟩
  let ψ : G →* Q ⧸ M_q := (QuotientGroup.mk' M_q).comp π
  have hψ_surj : Function.Surjective ψ := (QuotientGroup.mk'_surjective M_q).comp hsurj
  have hψ_ker : ψ.ker = M := by
    ext g
    simp only [ψ, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact hmem g
  have e1 : (G ⧸ ψ.ker) ≃* (Q ⧸ M_q) := QuotientGroup.quotientKerEquivOfSurjective ψ hψ_surj
  have e2 : (G ⧸ M) ≃* (G ⧸ ψ.ker) := QuotientGroup.quotientMulEquivOfEq hψ_ker.symm
  exact ⟨hM_norm, hmem, ⟨(e2.trans e1).symm⟩⟩

lemma isMulCommutative_of_le_centralizer {d : ℕ} (N C : Subgroup (Perm (Fin d)))
    (hC : ∀ c ∈ C, ∀ n ∈ N, c * n = n * c) (hNC : N ≤ C) :
    IsMulCommutative N := by
  refine ⟨⟨fun a b => ?_⟩⟩
  exact Subtype.ext (hC a.1 (hNC a.2) b.1 b.2)

lemma not_isMulCommutative_of_surj_simple {G Q : Type*} [Group G] [Group Q] [Finite Q]
    (π : G →* Q) (hsurj : Function.Surjective π)
    (hperf : (⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ : Subgroup Q) = ⊤)
    (hnt : 1 < Nat.card Q) : ¬ IsMulCommutative G := by
  intro hcomm
  have hq : IsMulCommutative Q := by
    refine ⟨⟨fun a b => ?_⟩⟩
    obtain ⟨ga, rfl⟩ := hsurj a
    obtain ⟨gb, rfl⟩ := hsurj b
    rw [← map_mul, ← map_mul, hcomm.is_comm.comm ga gb]
  have hbot : (⁅(⊤ : Subgroup Q), (⊤ : Subgroup Q)⁆ : Subgroup Q) = ⊥ := by
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_def, hq.is_comm.comm x y]
    group
  rw [hperf] at hbot
  have hcard1 : Nat.card Q = 1 := by
    rw [← Subgroup.card_top, hbot, Subgroup.card_bot]
  omega

lemma card_mul_le_of_inf_bot {d : ℕ} (A B G : Subgroup (Perm (Fin d)))
    (hA : A ≤ G) (hB : B ≤ G) (hinf : A ⊓ B = ⊥) :
    Nat.card A * Nat.card B ≤ Nat.card G := by
  let f : A × B → G := fun ⟨a, b⟩ => ⟨a.1 * b.1, G.mul_mem (hA a.2) (hB b.2)⟩
  have hinj : Function.Injective f := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
    have hval : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val heq
    have hinv : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
      calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
        _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [hval]
        _ = b₂.1 * b₁.1⁻¹ := by group
    have ha_mem : a₂.1⁻¹ * a₁.1 ∈ A := A.mul_mem (A.inv_mem a₂.2) a₁.2
    have hb_mem : a₂.1⁻¹ * a₁.1 ∈ B := by
      rw [hinv]; exact B.mul_mem b₂.2 (B.inv_mem b₁.2)
    have hbot : a₂.1⁻¹ * a₁.1 ∈ (⊥ : Subgroup (Perm (Fin d))) := hinf ▸ ⟨ha_mem, hb_mem⟩
    rw [Subgroup.mem_bot] at hbot
    have ha : a₁ = a₂ := Subtype.ext (eq_of_inv_mul_eq_one hbot).symm
    have hb1 : b₂.1 * b₁.1⁻¹ = 1 := hinv.symm.trans hbot
    have hb : b₁ = b₂ := Subtype.ext (eq_of_mul_inv_eq_one hb1).symm
    exact Prod.ext ha hb
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective f hinj

lemma isSimpleNonabelianTarget_simple_and_perf
    (target : SimpleTarget) {G : Type*} [Group G] [Finite G]
    (hT : IsSimpleNonabelianTarget target G) :
    IsSimpleGroup G ∧ (⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ : Subgroup G) = ⊤ := by
  cases target with
  | alt m =>
    rcases hT with ⟨hm, ⟨e⟩⟩
    have h60 : 60 ≤ Nat.card (alternatingGroup (Fin m)) := by
      have hm2 : 2 ≤ m := by omega
      have h2 := two_mul_card_alternatingGroup_fin hm2
      have h120 : 120 ≤ m.factorial := by
        have h5 : Nat.factorial 5 = 120 := by decide
        rw [← h5]; exact Nat.factorial_le hm
      omega
    have hsimpA : IsSimpleGroup (alternatingGroup (Fin m)) :=
      alternatingGroup.isSimpleGroup (by rw [Nat.card_eq_fintype_card, Fintype.card_fin]; omega)
    have hperfA : (⁅(⊤ : Subgroup (alternatingGroup (Fin m))), (⊤ : Subgroup (alternatingGroup (Fin m)))⁆ :
        Subgroup (alternatingGroup (Fin m))) = ⊤ := by
      rcases hsimpA.eq_bot_or_eq_top_of_normal
          (⁅(⊤ : Subgroup (alternatingGroup (Fin m))), (⊤ : Subgroup (alternatingGroup (Fin m)))⁆) with
        hbot | htop
      · exfalso
        let i0 : Fin m := ⟨0, by omega⟩
        let i1 : Fin m := ⟨1, by omega⟩
        let i2 : Fin m := ⟨2, by omega⟩
        let i3 : Fin m := ⟨3, by omega⟩
        let s1 : Perm (Fin m) := Equiv.swap i0 i1 * Equiv.swap i0 i2
        let s2 : Perm (Fin m) := Equiv.swap i0 i1 * Equiv.swap i0 i3
        have hs1 : s1 ∈ alternatingGroup (Fin m) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul,
            Equiv.Perm.sign_swap (by simp [Fin.ext_iff, i0, i1]),
            Equiv.Perm.sign_swap (by simp [Fin.ext_iff, i0, i2])]
          norm_num
        have hs2 : s2 ∈ alternatingGroup (Fin m) := by
          rw [Equiv.Perm.mem_alternatingGroup, map_mul,
            Equiv.Perm.sign_swap (by simp [Fin.ext_iff, i0, i1]),
            Equiv.Perm.sign_swap (by simp [Fin.ext_iff, i0, i3])]
          norm_num
        have hcomm_mem := Subgroup.commutator_mem_commutator
          (Subgroup.mem_top (⟨s1, hs1⟩ : alternatingGroup (Fin m)))
          (Subgroup.mem_top (⟨s2, hs2⟩ : alternatingGroup (Fin m)))
        rw [hbot, Subgroup.mem_bot, commutatorElement_def] at hcomm_mem
        have hval := congrArg Subtype.val hcomm_mem
        change s1 * s2 * s1⁻¹ * s2⁻¹ = 1 at hval
        have heq : (s1 * s2) i3 = (s2 * s1) i3 := by
          have h12 : s1 * s2 = s2 * s1 := by calc s1 * s2 = (s1 * s2 * s1⁻¹ * s2⁻¹) * (s2 * s1) := by group
            _ = 1 * (s2 * s1) := by rw [hval]
            _ = s2 * s1 := one_mul _
          exact congrArg (fun p : Perm (Fin m) => p i3) h12
        have hL : (s1 * s2) i3 = i0 := by
          have h10 : i1 ≠ i0 := by simp [Fin.ext_iff, i1, i0]
          have h12 : i1 ≠ i2 := by simp [Fin.ext_iff, i1, i2]
          simp only [s1, s2, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_right, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h10 h12, Equiv.swap_apply_right]
        have hR : (s2 * s1) i3 = i1 := by
          have h30 : i3 ≠ i0 := by simp [Fin.ext_iff, i3, i0]
          have h31 : i3 ≠ i1 := by simp [Fin.ext_iff, i3, i1]
          have h32 : i3 ≠ i2 := by simp [Fin.ext_iff, i3, i2]
          simp only [s1, s2, Equiv.Perm.mul_apply]
          rw [Equiv.swap_apply_of_ne_of_ne h30 h32,
            Equiv.swap_apply_of_ne_of_ne h30 h31,
            Equiv.swap_apply_right, Equiv.swap_apply_left]
        rw [hL, hR] at heq
        have h01 : (0 : ℕ) = 1 := congrArg Fin.val heq
        omega
      · exact htop
    have hOrd : IsSimpleNonabelianTarget (.order (Nat.card (alternatingGroup (Fin m)))) G :=
      isSimpleNonabelianTarget_of_mulEquiv e (.order (Nat.card (alternatingGroup (Fin m))))
        ⟨h60, rfl, hsimpA, hperfA⟩
    exact ⟨hOrd.2.2.1, hOrd.2.2.2⟩
  | order B =>
    rcases hT with ⟨_, _, hsimp, hperf⟩
    exact ⟨hsimp, hperf⟩

lemma leftCosetsList_length_le {d : ℕ} (cElts gElts : List (Perm (Fin d))) :
    (leftCosetsList cElts gElts).length ≤ 1 + gElts.length := by
  have haux : ∀ rem acc : List (Perm (Fin d)),
      (buildCosetsAux cElts rem acc).length ≤ acc.length + rem.length := by
    intro rem
    induction rem with
    | nil => intro acc; simp [buildCosetsAux]
    | cons g gs ih =>
      intro acc
      dsimp only [buildCosetsAux]
      split_ifs
      · exact (ih acc).trans (by simp)
      · exact (ih (acc ++ [g])).trans (by simp; omega)
  exact haux gElts [1]

lemma coset_quot_iso_from_leftCosetPerm {d : ℕ} {C G : Subgroup (Perm (Fin d))}
    {cElts : List (Perm (Fin d))} {cosets : List (Perm (Fin d))}
    (hcElts : ∀ x : Perm (Fin d), x ∈ cElts ↔ x ∈ C)
    (hNorm : ∀ g ∈ G, ∀ c ∈ C, g * c * g⁻¹ ∈ C)
    (hcosG : ∀ c ∈ cosets, c ∈ G)
    (hcosDisj : ∀ i j : Fin cosets.length, i ≠ j → cosets[i]⁻¹ * cosets[j] ∉ C)
    (hcov : ∀ g ∈ G, ∃ c ∈ cosets, c⁻¹ * g ∈ C)
    (_qGens gGens : List (Perm (Fin d))) (hG : genGroup gGens = G) :
    let qCosGens := gGens.map (leftCosetPerm cElts cosets)
    ∃ π : genGroup gGens →* genGroup qCosGens,
      Function.Surjective π ∧
      (∀ g : genGroup gGens, (π g).1 = leftCosetPerm cElts cosets g.1) ∧
      π.ker = C.subgroupOf (genGroup gGens) := by
  intro qCosGens
  have hperm := leftCosetPerm_spec hcElts (fun g hg => hNorm g (hG ▸ hg))
    (fun c hc => hG.symm ▸ hcosG c hc) hcosDisj (fun g hg => hcov g (hG ▸ hg))
  have hpmem : ∀ g ∈ genGroup gGens, leftCosetPerm cElts cosets g ∈ genGroup qCosGens := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx => exact mem_genGroup_of_mem (List.mem_map_of_mem hx)
    | one =>
      have h1 : leftCosetPerm cElts cosets (1 : Perm (Fin d)) = 1 :=
        (hperm.2.2.1 1 (genGroup gGens).one_mem).2 C.one_mem
      rw [h1]; exact (genGroup _).one_mem
    | mul x y hx hy ihx ihy =>
      rw [hperm.2.1 x hx y hy]
      exact (genGroup _).mul_mem ihx ihy
    | inv x hx ihx =>
      have hinv : leftCosetPerm cElts cosets x⁻¹ = (leftCosetPerm cElts cosets x)⁻¹ := by
        apply mul_eq_one_iff_eq_inv.1
        rw [← hperm.2.1 x⁻¹ ((genGroup gGens).inv_mem hx) x hx, inv_mul_cancel]
        exact (hperm.2.2.1 1 (genGroup gGens).one_mem).2 C.one_mem
      rw [hinv]
      exact (genGroup _).inv_mem ihx
  let π : genGroup gGens →* genGroup qCosGens :=
    { toFun := fun g => ⟨leftCosetPerm cElts cosets g.1, hpmem g.1 g.2⟩
      map_one' := Subtype.ext ((hperm.2.2.1 1 (genGroup gGens).one_mem).2 C.one_mem)
      map_mul' := fun g₁ g₂ => Subtype.ext (hperm.2.1 g₁.1 g₁.2 g₂.1 g₂.2) }
  have hsurj : Function.Surjective π := by
    rintro ⟨y, hy⟩
    induction hy using Subgroup.closure_induction with
    | mem z hz =>
      rcases List.mem_map.1 hz with ⟨g, hg, rfl⟩
      exact ⟨⟨g, mem_genGroup_of_mem hg⟩, Subtype.ext rfl⟩
    | one => exact ⟨1, map_one π⟩
    | mul u v _ _ ihu ihv =>
      obtain ⟨gu, hgu⟩ := ihu
      obtain ⟨gv, hgv⟩ := ihv
      refine ⟨gu * gv, ?_⟩
      rw [map_mul, hgu, hgv]
      rfl
    | inv u _ ihu =>
      obtain ⟨gu, hgu⟩ := ihu
      refine ⟨gu⁻¹, ?_⟩
      rw [map_inv, hgu]
      rfl
  have hker : π.ker = C.subgroupOf (genGroup gGens) := by
    ext g
    simp only [π, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    rw [Subtype.ext_iff]
    exact hperm.2.2.1 g.1 g.2
  exact ⟨π, hsurj, fun _ => rfl, hker⟩

def centralizerSubgroup {q : ℕ} (G N : Subgroup (Perm (Fin q))) : Subgroup (Perm (Fin q)) where
  carrier := {c | c ∈ G ∧ ∀ n ∈ N, c * n = n * c}
  mul_mem' := fun ⟨haG, haC⟩ ⟨hbG, hbC⟩ => ⟨G.mul_mem haG hbG, fun n hn => by
    rw [mul_assoc, hbC n hn, ← mul_assoc, haC n hn, mul_assoc]⟩
  one_mem' := ⟨G.one_mem, fun _ _ => by simp⟩
  inv_mem' := fun {a} ⟨haG, haC⟩ => ⟨G.inv_mem haG, fun n hn => by
    have h := haC n hn
    calc a⁻¹ * n = a⁻¹ * (n * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * n) * a⁻¹ := by rw [← h]
      _ = n * a⁻¹ := by group⟩

lemma centralizerSubgroup_normal {q : ℕ} {G N : Subgroup (Perm (Fin q))}
    (hNorm : ∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) :
    ∀ g ∈ G, ∀ c ∈ centralizerSubgroup G N, g * c * g⁻¹ ∈ centralizerSubgroup G N := by
  intro g hg c ⟨hcG, hcC⟩
  refine ⟨G.mul_mem (G.mul_mem hg hcG) (G.inv_mem hg), fun n hn => ?_⟩
  have hgn : g⁻¹ * n * g ∈ N := by
    have := hNorm g⁻¹ (G.inv_mem hg) n hn
    simpa using this
  have hcgn := hcC (g⁻¹ * n * g) hgn
  calc (g * c * g⁻¹) * n = g * (c * (g⁻¹ * n * g)) * g⁻¹ := by group
    _ = g * ((g⁻¹ * n * g) * c) * g⁻¹ := by rw [hcgn]
    _ = n * (g * c * g⁻¹) := by group

end Helpers

/-! ## 2. Minimal normal closure finder (`minNormalClosureP`) -/

section MinNormal

/-- Pure fold picking the `(ncGens, ncOrd)` pair with smallest order. -/
def pickMinPair {q : ℕ} : List (List (Perm (Fin q)) × ℕ) → List (Perm (Fin q)) × ℕ
  | [] => ([], 1)
  | p :: ps => ps.foldl (fun best cur => if cur.2 < best.2 then cur else best) p

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.pickMinPair

private lemma pickMinPair_spec {q : ℕ} (p : List (Perm (Fin q)) × ℕ)
    (ps : List (List (Perm (Fin q)) × ℕ)) :
    pickMinPair (p :: ps) ∈ p :: ps ∧ ∀ r ∈ p :: ps, (pickMinPair (p :: ps)).2 ≤ r.2 := by
  have hfold : ∀ (l : List (List (Perm (Fin q)) × ℕ)) (init : List (Perm (Fin q)) × ℕ),
      (∀ z ∈ init :: l, z ∈ p :: ps) →
      let res := l.foldl (fun best cur => if cur.2 < best.2 then cur else best) init
      res ∈ p :: ps ∧ res.2 ≤ init.2 ∧ ∀ z ∈ l, res.2 ≤ z.2 := by
    intro l
    induction l with
    | nil =>
      intro init hz
      exact ⟨hz init List.mem_cons_self, le_rfl, fun z h => by cases h⟩
    | cons a l ih =>
      intro init hz
      simp only [List.foldl_cons]
      let next := if a.2 < init.2 then a else init
      have hnext_mem : next ∈ p :: ps := by
        dsimp only [next]
        split_ifs
        · exact hz a (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact hz init List.mem_cons_self
      have hnext_le_a : next.2 ≤ a.2 := by dsimp only [next]; split_ifs <;> omega
      have hnext_le_init : next.2 ≤ init.2 := by dsimp only [next]; split_ifs <;> omega
      have hz' : ∀ z ∈ next :: l, z ∈ p :: ps := by
        intro z hzm
        rcases List.mem_cons.1 hzm with rfl | hzm
        · exact hnext_mem
        · exact hz z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hzm))
      obtain ⟨h1, h2, h3⟩ := ih next hz'
      refine ⟨h1, h2.trans hnext_le_init, fun z hzm => ?_⟩
      rcases List.mem_cons.1 hzm with rfl | hzm
      · exact h2.trans hnext_le_a
      · exact h3 z hzm
  obtain ⟨hmem, hle1, hle2⟩ := hfold ps p (fun _ h => h)
  refine ⟨hmem, fun r hr => ?_⟩
  rcases List.mem_cons.1 hr with rfl | hr
  · exact hle1
  · exact hle2 r hr

/-- Find generators and cardinality of a minimal nontrivial normal closure `N_min = ⟨x^G⟩`
(`1 ≠ x ∈ G`) given element list `elts` of `G = ⟨gGens⟩`. -/
def minNormalClosureP (q : ℕ) (gGens elts : List (Perm (Fin q))) :
    GProg (List (Perm (Fin q)) × ℕ) := do
  let nonTriv := elts.filter fun x => decide (x ≠ 1)
  let pairs ← nonTriv.mapM fun x => do
    let nc ← normalClosureP q gGens [x]
    let ncOrd ← groupOrderP q nc
    pure (nc, ncOrd)
  pure (pickMinPair pairs)

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.minNormalClosureP

theorem minNormalClosureP_spec (O : GOracle) {q : ℕ} {gGens elts : List (Perm (Fin q))}
    (hcard2 : 2 ≤ Nat.card (genGroup gGens))
    (helts : ∀ x, x ∈ elts ↔ x ∈ genGroup gGens) :
    let res := (minNormalClosureP q gGens elts).run O
    let nGens := res.1
    let ncOrd := res.2
    nGens.length ≤ q * q ∧
    genGroup nGens ≤ genGroup gGens ∧
    (∀ g ∈ genGroup gGens, ∀ n ∈ genGroup nGens, g * n * g⁻¹ ∈ genGroup nGens) ∧
    Nat.card (genGroup nGens) = ncOrd ∧
    2 ≤ ncOrd ∧
    ncOrd ≤ Nat.card (genGroup gGens) ∧
    (∀ y ∈ genGroup nGens, y ≠ 1 → normalClosureGen gGens [y] = genGroup nGens) := by
  intro res nGens ncOrd
  let nonTriv := elts.filter fun x => decide (x ≠ 1)
  have hnt_ne : nonTriv ≠ [] := by
    have hne_bot : genGroup gGens ≠ ⊥ := by
      intro hbot
      have hc1 : Nat.card (genGroup gGens) = 1 := by rw [hbot, Subgroup.card_bot]
      omega
    have hex : ∃ y, y ∈ genGroup gGens ∧ y ≠ 1 := by
      by_contra hno
      apply hne_bot
      rw [eq_bot_iff]
      intro y hy
      rw [Subgroup.mem_bot]
      by_contra hy1
      exact hno ⟨y, hy, hy1⟩
    obtain ⟨y, hyG, hy1⟩ := hex
    apply List.ne_nil_of_mem (a := y)
    simp only [nonTriv, List.mem_filter, decide_eq_true_eq]
    exact ⟨(helts y).2 hyG, hy1⟩
  cases hnt_cons : nonTriv with
  | nil => exact absurd hnt_cons hnt_ne
  | cons x₀ xs =>
    let stepFn : Perm (Fin q) → List (Perm (Fin q)) × ℕ := fun x =>
      ((normalClosureP q gGens [x]).run O, Nat.card (genGroup ((normalClosureP q gGens [x]).run O)))
    have hrun_pairs : (minNormalClosureP q gGens elts).run O =
        pickMinPair (nonTriv.map stepFn) := by
      simp [minNormalClosureP, Prog.run_bind, Prog.run_mapM, run_groupOrderP, stepFn, nonTriv]
    have hres_eq : res = pickMinPair (stepFn x₀ :: xs.map stepFn) := by
      rw [← List.map_cons, ← hnt_cons]
      exact hrun_pairs
    obtain ⟨hmem, hmin⟩ := pickMinPair_spec (stepFn x₀) (xs.map stepFn)
    rw [← hres_eq] at hmem hmin
    have hmem' : res ∈ nonTriv.map stepFn := by rwa [hnt_cons, List.map_cons]
    rcases List.mem_map.1 hmem' with ⟨x_min, hx_mem, hx_eq⟩
    have hx_G : x_min ∈ genGroup gGens ∧ x_min ≠ 1 := by
      simp only [nonTriv, List.mem_filter, decide_eq_true_eq] at hx_mem
      exact ⟨(helts x_min).1 hx_mem.1, hx_mem.2⟩
    have hn_eq : nGens = (normalClosureP q gGens [x_min]).run O := by
      have := congrArg Prod.fst hx_eq; exact this.symm
    have hord_eq : ncOrd = Nat.card (genGroup nGens) := by
      have := congrArg Prod.snd hx_eq
      dsimp only [stepFn] at this
      rw [← hn_eq] at this
      exact this.symm
    have hnc := normalClosureP_spec O q gGens [x_min]
    have hN_eq : genGroup nGens = normalClosureGen gGens [x_min] := by
      rw [hn_eq]; exact hnc.1
    have hN_le : genGroup nGens ≤ genGroup gGens := by
      rw [hN_eq]
      refine normalClosureGen_le ?_ (fun a ha k hk =>
        (genGroup gGens).mul_mem ((genGroup gGens).mul_mem ha hk) ((genGroup gGens).inv_mem ha))
      rw [genGroup_le_iff]
      intro z hz; rcases List.mem_singleton.1 hz with rfl; exact hx_G.1
    have hN_norm : ∀ g ∈ genGroup gGens, ∀ n ∈ genGroup nGens, g * n * g⁻¹ ∈ genGroup nGens := by
      intro g hg n hn
      rw [hN_eq] at hn ⊢
      exact conj_mem_normalClosureGen hg hn
    have hN_2 : 2 ≤ ncOrd := by
      rw [hord_eq]
      have hx_in : x_min ∈ genGroup nGens := by
        rw [hN_eq]
        exact genGroup_le_normalClosureGen gGens [x_min] (mem_genGroup_of_mem List.mem_cons_self)
      have hne_bot : genGroup nGens ≠ ⊥ := by
        intro hbot
        rw [hbot, Subgroup.mem_bot] at hx_in
        exact hx_G.2 hx_in
      have h1lt := Finite.one_lt_card_iff_nontrivial.2 (Subgroup.nontrivial_iff_ne_bot _ |>.2 hne_bot)
      omega
    have hN_le_card : ncOrd ≤ Nat.card (genGroup gGens) := by
      rw [hord_eq]
      exact Subgroup.card_le_of_le hN_le
    refine ⟨by rw [hn_eq]; exact hnc.2, hN_le, hN_norm, hord_eq.symm, hN_2, hN_le_card, ?_⟩
    intro y hyN hy1
    have hyG : y ∈ genGroup gGens := hN_le hyN
    have hy_nt : y ∈ nonTriv := by
      simp only [nonTriv, List.mem_filter, decide_eq_true_eq]
      exact ⟨(helts y).2 hyG, hy1⟩
    have hy_pair : stepFn y ∈ stepFn x₀ :: xs.map stepFn := by
      rw [← List.map_cons, ← hnt_cons]
      exact List.mem_map_of_mem hy_nt
    have hle_y := hmin (stepFn y) hy_pair
    change ncOrd ≤ Nat.card (genGroup ((normalClosureP q gGens [y]).run O)) at hle_y
    have hny_eq : genGroup ((normalClosureP q gGens [y]).run O) = normalClosureGen gGens [y] :=
      (normalClosureP_spec O q gGens [y]).1
    rw [hny_eq] at hle_y
    rw [hord_eq] at hle_y
    have hsub : normalClosureGen gGens [y] ≤ genGroup nGens := by
      refine normalClosureGen_le ?_ hN_norm
      rw [genGroup_le_iff]; intro z hz; rcases List.mem_singleton.1 hz with rfl; exact hyN
    exact Subgroup.eq_of_le_of_card_ge hsub hle_y

lemma eq_bot_or_eq_of_minNormal {q : ℕ} {gGens nGens : List (Perm (Fin q))}
    (hmin : ∀ y ∈ genGroup nGens, y ≠ 1 → normalClosureGen gGens [y] = genGroup nGens)
    (K : Subgroup (Perm (Fin q))) (hKN : K ≤ genGroup nGens)
    (hKnorm : ∀ g ∈ genGroup gGens, ∀ k ∈ K, g * k * g⁻¹ ∈ K) :
    K = ⊥ ∨ K = genGroup nGens := by
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ y, y ∈ K ∧ y ≠ 1 := by
      by_contra hno
      apply hbot
      rw [eq_bot_iff]
      intro y hy
      rw [Subgroup.mem_bot]
      by_contra hy1
      exact hno ⟨y, hy, hy1⟩
    obtain ⟨y, hyK, hy1⟩ := hex
    have hN_eq : normalClosureGen gGens [y] = genGroup nGens := hmin y (hKN hyK) hy1
    have hN_le_K : genGroup nGens ≤ K := by
      rw [← hN_eq]
      refine normalClosureGen_le ?_ hKnorm
      rw [genGroup_le_iff]; intro z hz; rcases List.mem_singleton.1 hz with rfl; exact hyK
    exact le_antisymm hKN hN_le_K

theorem cost_minNormalClosureP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (q : ℕ) (gGens elts : List (Perm (Fin q))),
      (minNormalClosureP q gGens elts).cost O ≤
        K * (q + gGens.length + elts.length + 2) ^ K := by
  obtain ⟨Kn, hKn⟩ := cost_normalClosureP hO
  obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  let F : ℕ → ℕ := fun X =>
    (X + 2) * (Kn * (2 * (X + 2)) ^ Kn + Ko * ((X + 2) * (X + 2) + (X + 2)) ^ Ko)
  have hF : PolyB F := by
    have hXp2 : PolyB (fun X => X + 2) := polyB_add polyB_id (polyB_const 2)
    have h2Xp2 : PolyB (fun X => 2 * (X + 2)) := polyB_mul (polyB_const 2) hXp2
    have hQ : PolyB (fun X => (X + 2) * (X + 2) + (X + 2)) :=
      polyB_add (polyB_mul hXp2 hXp2) hXp2
    exact polyB_mul hXp2 (polyB_add (polyB_mul (polyB_const Kn) (polyB_pow h2Xp2 Kn))
      (polyB_mul (polyB_const Ko) (polyB_pow hQ Ko)))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun q gGens elts => ?_⟩
  set N0 := q + gGens.length + elts.length
  set N := N0 + 2
  dsimp only [minNormalClosureP]
  rw [Prog.cost_bind, Prog.cost_pure', add_zero]
  have hbody : ∀ x ∈ elts.filter fun x => decide (x ≠ 1),
      (do let nc ← normalClosureP q gGens [x]; let ncOrd ← groupOrderP q nc; pure (nc, ncOrd)).cost O ≤
        Kn * (2 * N) ^ Kn + Ko * (N * N + N) ^ Ko := by
    intro x _
    rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_pure', add_zero]
    have h1 : (normalClosureP q gGens [x]).cost O ≤ Kn * (2 * N) ^ Kn :=
      (hKn q gGens [x]).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        dsimp only [N, N0]; simp; omega) _))
    have hnc_len := (normalClosureP_spec O q gGens [x]).2
    have h2 : (groupOrderP q ((normalClosureP q gGens [x]).run O)).cost O ≤
        Ko * (N * N + N) ^ Ko := by
      refine (hKo q _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
      have hqq : q * q ≤ N * N := Nat.mul_le_mul (by dsimp only [N, N0]; omega) (by dsimp only [N, N0]; omega)
      dsimp only [N, N0] at hqq ⊢
      omega
    exact Nat.add_le_add h1 h2
  have hfilt : (elts.filter fun x => decide (x ≠ 1)).length ≤ N :=
    (List.length_filter_le _ elts).trans (by dsimp only [N, N0]; omega)
  have hmap := (Prog.cost_mapM_le O _ _ hbody).trans (Nat.mul_le_mul_right _ hfilt)
  have hsum : (List.mapM (fun x => do let nc ← normalClosureP q gGens [x]; let ncOrd ← groupOrderP q nc; pure (nc, ncOrd))
      (elts.filter fun x => decide (x ≠ 1))).cost O ≤ F N0 := by
    dsimp only [F, N]; exact hmap
  exact hsum.trans (hK N0)

end MinNormal

/-! ## 3. Small-group recursive quotient solver (`smallGroupSimpleQuotientsP`) -/

section SmallSolver

/-- Complement-branch check (`N_min ⊓ M = ⊥`, `M = C_G(N_min)`) in `smallGroupSimpleQuotientsP`. -/
def smallGroupCompP (q ord ncOrd : ℕ) (gGens elts _nGens nElts cElts : List (Perm (Fin q)))
    (target : SimpleTarget) : GProg (List (SimpleQuotCand q target)) :=
  if _hC : ncOrd * cElts.length = ord ∧ 60 ≤ ncOrd ∧
      (elts.any fun x => decide (x ≠ 1) && nElts.any (fun y => decide (y = x)) &&
        cElts.any (fun y => decide (y = x))) = false then do
    let cGens ← simsReduceP cElts
    let cCosets := leftCosetsList cElts elts
    let cqGens := gGens.map (leftCosetPerm cElts cCosets)
    let selfOpt ← checkTargetSelfP cCosets.length cqGens target ncOrd
    match selfOpt with
    | none => pure []
    | some subCand =>
      let cand ← pullbackQuotMapP q cCosets.length gGens cGens (leftCosetPerm cElts cCosets) target subCand
      pure [cand]
  else
    pure []

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.smallGroupCompP

/-- Enumerate all nonabelian simple quotients matching `target` for a finite group
`G = ⟨gGens⟩ ≤ Perm (Fin q)` of cardinality `≤ cap` using fueled minimal-normal peeling
(`cap < 2 ^ fuel`). -/
def smallGroupSimpleQuotientsP (q : ℕ) (gGens : List (Perm (Fin q)))
    (target : SimpleTarget) (cap : ℕ) : ℕ → GProg (List (SimpleQuotCand q target))
  | 0 => pure []
  | fuel + 1 => do
    let ord ← groupOrderP q gGens
    if _hOrd : ord < 60 ∨ cap < ord then
      pure []
    else
      let elts ← allGroupEltsP q gGens cap
      let (nGens, ncOrd) ← minNormalClosureP q gGens elts
      let nElts ← allGroupEltsP q nGens ncOrd
      let cElts ← centralizerInListP q nGens elts
      let compList ← smallGroupCompP q ord ncOrd gGens elts nGens nElts cElts target
      let quotProg : GProg (List (SimpleQuotCand q target)) :=
        if _hProp : ncOrd < ord ∧ 2 ≤ ncOrd then do
          let qCosets := leftCosetsList nElts elts
          let qGens := gGens.map (leftCosetPerm nElts qCosets)
          let subCands ← smallGroupSimpleQuotientsP qCosets.length qGens target (cap / 2) fuel
          subCands.mapM (pullbackQuotMapP q qCosets.length gGens nGens (leftCosetPerm nElts qCosets) target)
        else
          pure []
      let quotList ← quotProg
      pure (compList ++ quotList)

#assert_computable GaloisGroups.E2E.Primitive.SimpleQuotients.smallGroupSimpleQuotientsP

private lemma smallGroupCompP_sound (O : GOracle) {q ord ncOrd : ℕ}
    {gGens elts nGens nElts cElts : List (Perm (Fin q))} {target : SimpleTarget}
    (helts : ∀ x, x ∈ elts ↔ x ∈ genGroup gGens)
    (_hN_le : genGroup nGens ≤ genGroup gGens)
    (hN_norm : ∀ g ∈ genGroup gGens, ∀ n ∈ genGroup nGens, g * n * g⁻¹ ∈ genGroup nGens)
    (hcElts_mem : ∀ x, x ∈ cElts ↔ x ∈ centralizerSubgroup (genGroup gGens) (genGroup nGens)) :
    let res := (smallGroupCompP q ord ncOrd gGens elts nGens nElts cElts target).run O
    (∀ cand ∈ res, cand.Valid gGens ∧ cand.diagGens.length ≤ gGens.length + q * q + 2) ∧
    res.length ≤ 1 ∧ (res.length = 1 → 60 ≤ ncOrd) := by
  dsimp only [smallGroupCompP]
  let Csub := centralizerSubgroup (genGroup gGens) (genGroup nGens)
  have hC_le : Csub ≤ genGroup gGens := fun _ hx => hx.1
  have hC_norm := centralizerSubgroup_normal hN_norm
  by_cases hC : ncOrd * cElts.length = ord ∧ 60 ≤ ncOrd ∧
      (elts.any fun x => decide (x ≠ 1) && nElts.any (fun y => decide (y = x)) &&
        cElts.any (fun y => decide (y = x))) = false
  · rw [dite_eq_left hC]
    simp only [Prog.run_bind]
    let cCosets := leftCosetsList cElts elts
    let cqGens := gGens.map (leftCosetPerm cElts cCosets)
    have hcos := leftCosetsList_spec hcElts_mem helts hC_le
    have hperm := leftCosetPerm_spec hcElts_mem hC_norm hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1
    have hsimsC := simsReduceP_spec O cElts
    have hC_gen : genGroup ((simsReduceP cElts).run O) = Csub := by
      have heq : genGroup cElts = Csub := by
        apply le_antisymm
        · rw [genGroup_le_iff]; intro x hx; exact (hcElts_mem x).1 hx
        · intro x hx; exact mem_genGroup_of_mem ((hcElts_mem x).2 hx)
      exact hsimsC.1.trans heq
    cases hself : (checkTargetSelfP cCosets.length cqGens target ncOrd).run O with
    | none =>
      simp only [Prog.run_pure']
      simp
    | some subCand =>
      simp only [Prog.run_bind, Prog.run_pure']
      obtain ⟨hsubV, _, hsubD⟩ := checkTargetSelfP_sound O hself
      have hpb := pullbackQuotMapP_spec O (gGens := gGens) (cGens := (simsReduceP cElts).run O)
        (proj := leftCosetPerm cElts cCosets) (hC_gen.le.trans hC_le) hperm.2.1
        (fun g hg => by rw [hC_gen]; exact hperm.2.2.1 g hg) hsubV
      refine ⟨fun cand hc => ?_, by simp, fun _ => hC.2.1⟩
      simp only [List.mem_singleton] at hc
      subst hc
      have hlen := hpb.2.1
      dsimp only [cCosets, cqGens] at hlen hsubD
      rw [List.length_map] at hsubD
      exact ⟨hpb.1, by omega⟩
  · rw [dite_eq_right hC, Prog.run_pure']
    simp

theorem smallGroupSimpleQuotientsP_sound_and_count (O : GOracle) :
    ∀ (fuel q : ℕ) (gGens : List (Perm (Fin q))) (target : SimpleTarget) (cap : ℕ),
      let res := (smallGroupSimpleQuotientsP q gGens target cap fuel).run O
      (∀ cand ∈ res, cand.Valid gGens ∧ cand.diagGens.length ≤ gGens.length + q * q + 2) ∧
      (∀ cand ∈ res,
        ∃ (c : ℕ), (c = 0 → genGroup cand.kerGens = ⊥) ∧
          60 ^ res.length ≤ max 1 (Nat.card (genGroup gGens))) := by
  intro fuel
  induction fuel with
  | zero =>
    intro q gGens target cap
    simp [smallGroupSimpleQuotientsP]
  | succ fuel ih =>
    intro q gGens target cap
    dsimp only [smallGroupSimpleQuotientsP]
    rw [Prog.run_bind, run_groupOrderP]
    set ord := Nat.card (genGroup gGens)
    have hord_pos : 1 ≤ ord := Nat.card_pos
    by_cases hOrd : ord < 60 ∨ cap < ord
    · rw [dite_eq_left hOrd, Prog.run_pure']
      simp
    · rw [dite_eq_right hOrd, Prog.run_bind]
      have hord60 : 60 ≤ ord := by omega
      have hordCap : ord ≤ cap := by omega
      have hcap1 : 1 ≤ cap := by omega
      have helts := allGroupEltsP_spec O gGens hcap1 hordCap
      let elts := (allGroupEltsP q gGens cap).run O
      have hcard2 : 2 ≤ ord := by omega
      have hmnc := minNormalClosureP_spec O (q := q) hcard2 helts.2.2.2
      rw [Prog.run_bind]
      let nGens := ((minNormalClosureP q gGens elts).run O).1
      let ncOrd := ((minNormalClosureP q gGens elts).run O).2
      have hN_le : genGroup nGens ≤ genGroup gGens := hmnc.2.1
      have hN_norm := hmnc.2.2.1
      have hN_card : Nat.card (genGroup nGens) = ncOrd := hmnc.2.2.2.1
      have hnc2 : 2 ≤ ncOrd := hmnc.2.2.2.2.1
      have hnc_le : ncOrd ≤ ord := hmnc.2.2.2.2.2.1
      have hnElts := allGroupEltsP_spec O nGens (by omega) hN_card.le
      let nElts := (allGroupEltsP q nGens ncOrd).run O
      rw [Prog.run_bind, Prog.run_bind]
      let cElts := (centralizerInListP q nGens elts).run O
      let Csub := centralizerSubgroup (genGroup gGens) (genGroup nGens)
      have hcElts_mem : ∀ x, x ∈ cElts ↔ x ∈ Csub := by
        intro x
        rw [centralizerInListP_spec, helts.2.2.2]
        rfl
      let compProg := smallGroupCompP q ord ncOrd gGens elts nGens nElts cElts target
      let quotProg : GProg (List (SimpleQuotCand q target)) :=
        if _hProp : ncOrd < ord ∧ 2 ≤ ncOrd then do
          let qCosets := leftCosetsList nElts elts
          let qGens := gGens.map (leftCosetPerm nElts qCosets)
          let subCands ← smallGroupSimpleQuotientsP qCosets.length qGens target (cap / 2) fuel
          subCands.mapM (pullbackQuotMapP q qCosets.length gGens nGens (leftCosetPerm nElts qCosets) target)
        else
          pure ([] : List (SimpleQuotCand q target))
      have hcomp_props := smallGroupCompP_sound O (ord := ord) (ncOrd := ncOrd)
        (gGens := gGens) (elts := elts) (nGens := nGens) (nElts := nElts) (cElts := cElts)
        (target := target) helts.2.2.2 hN_le hN_norm hcElts_mem
      have hquot_props : (∀ cand ∈ quotProg.run O,
          cand.Valid gGens ∧ cand.diagGens.length ≤ gGens.length + q * q + 2) ∧
          ((quotProg.run O).length = 0 ∨
            (ncOrd < ord ∧ 60 ^ (quotProg.run O).length ≤ ord / ncOrd)) := by
        dsimp only [quotProg]
        by_cases hProp : ncOrd < ord ∧ 2 ≤ ncOrd
        · rw [dite_eq_left hProp, Prog.run_bind, Prog.run_mapM]
          let qCosets := leftCosetsList nElts elts
          let qGens := gGens.map (leftCosetPerm nElts qCosets)
          have hcos := leftCosetsList_spec hnElts.2.2.2 helts.2.2.2 hN_le
          have hperm := leftCosetPerm_spec hnElts.2.2.2 hN_norm hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1
          obtain ⟨hih_v, hih_cnt⟩ := ih qCosets.length qGens target (cap / 2)
          let subCands := (smallGroupSimpleQuotientsP qCosets.length qGens target (cap / 2) fuel).run O
          obtain ⟨π, hπ_surj, hπ_eq, _⟩ := coset_quot_iso_from_leftCosetPerm hnElts.2.2.2 hN_norm
            hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1 gGens gGens rfl
          have hq_card : Nat.card (genGroup qGens) = qCosets.length := by
            have hker : π.ker = (genGroup nGens).subgroupOf (genGroup gGens) := by
              ext g; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, hπ_eq]
              exact hperm.2.2.1 g.1 g.2
            have e1 := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
            have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
            rw [Nat.card_congr e1.toEquiv, hker] at hq
            have hNsub : Nat.card ((genGroup nGens).subgroupOf (genGroup gGens)) = ncOrd := by
              rw [← hN_card]
              refine Nat.card_congr ?_
              exact
                { toFun := fun x => ⟨x.1.1, x.2⟩
                  invFun := fun y => ⟨⟨y.1, hN_le y.2⟩, y.2⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [hNsub] at hq
            have hcos_card := hcos.2.2.2.2.2
            rw [hN_card] at hcos_card
            change qCosets.length * ncOrd = ord at hcos_card
            have : Nat.card (genGroup qGens) * ncOrd = qCosets.length * ncOrd := hq.symm.trans hcos_card.symm
            exact Nat.eq_of_mul_eq_mul_right (by omega) this
          have hq_div : qCosets.length = ord / ncOrd := by
            have hcos_card := hcos.2.2.2.2.2
            rw [hN_card] at hcos_card
            exact Nat.eq_div_of_mul_eq_left (by omega) hcos_card
          constructor
          · intro cand hc
            rcases List.mem_map.1 hc with ⟨subCand, hsub_mem, rfl⟩
            obtain ⟨hsubV, _⟩ := hih_v subCand hsub_mem
            have hpb := pullbackQuotMapP_spec O (gGens := gGens) (cGens := nGens)
              (proj := leftCosetPerm nElts qCosets) hN_le hperm.2.1 hperm.2.2.1 hsubV
            have hlen := hpb.2.1
            dsimp only [qCosets, qGens] at hlen
            exact ⟨hpb.1, by omega⟩
          · by_cases hsub0 : subCands.length = 0
            · left
              rw [List.length_map]
              exact hsub0
            · right
              obtain ⟨s, hs_mem⟩ := List.exists_mem_of_ne_nil subCands (fun h => hsub0 (by simp [h]))
              obtain ⟨_, _, hpow⟩ := hih_cnt s hs_mem
              have hdiv_pos : 1 ≤ ord / ncOrd := Nat.div_pos hnc_le (by omega)
              have hpow' : 60 ^ subCands.length ≤ ord / ncOrd := by
                calc 60 ^ subCands.length ≤ max 1 (Nat.card (genGroup qGens)) := hpow
                  _ = max 1 (ord / ncOrd) := by rw [hq_card, hq_div]
                  _ = ord / ncOrd := max_eq_right hdiv_pos
              rw [List.length_map]
              exact ⟨hProp.1, hpow'⟩
        · rw [dite_eq_right hProp, Prog.run_pure']
          exact ⟨(fun _ h => nomatch h), Or.inl rfl⟩
      rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']
      set res := compProg.run O ++ quotProg.run O
      refine ⟨fun cand hc => ?_, fun cand _ => ⟨1, fun h => absurd h Nat.one_ne_zero, ?_⟩⟩
      · rcases List.mem_append.1 hc with hc | hc
        · exact hcomp_props.1 cand hc
        · exact hquot_props.1 cand hc
      · rw [max_eq_right hord_pos]
        have hlen : res.length = (compProg.run O).length + (quotProg.run O).length :=
          List.length_append
        rcases hquot_props.2 with hq0 | ⟨_, hq_pow⟩
        · have hle1 : (compProg.run O).length ≤ 1 := hcomp_props.2.1
          rw [hlen, hq0, add_zero]
          rcases Nat.eq_zero_or_pos (compProg.run O).length with h0 | hpos
          · rw [h0, pow_zero]; exact hord_pos
          · have h1 : (compProg.run O).length = 1 := by omega
            rw [h1, pow_one]
            exact hord60
        · rw [hlen]
          rcases Nat.eq_zero_or_pos (compProg.run O).length with h0 | hpos
          · rw [h0, zero_add]
            exact hq_pow.trans (Nat.div_le_self ord ncOrd)
          · have hle1 : (compProg.run O).length ≤ 1 := hcomp_props.2.1
            have h1 : (compProg.run O).length = 1 := by omega
            have h60 : 60 ≤ ncOrd := hcomp_props.2.2 h1
            rw [h1, add_comm 1 _, pow_succ]
            have hmul : 60 ^ (quotProg.run O).length * 60 ≤ (ord / ncOrd) * ncOrd :=
              Nat.mul_le_mul hq_pow h60
            exact hmul.trans (Nat.div_mul_le_self ord ncOrd)

private lemma smallGroupCompP_complete_complement (O : GOracle) {q : ℕ}
    {gGens elts nGens nElts cElts : List (Perm (Fin q))} {target : SimpleTarget}
    {M : Subgroup (Perm (Fin q))} [hMnorm' : (M.subgroupOf (genGroup gGens)).Normal]
    (hMG : M ≤ genGroup gGens)
    (hTarg : IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)))
    (helts_nd : elts.Nodup) (helts_mem : ∀ x, x ∈ elts ↔ x ∈ genGroup gGens)
    (hN_le : genGroup nGens ≤ genGroup gGens)
    (hN_norm : ∀ g ∈ genGroup gGens, ∀ n ∈ genGroup nGens, g * n * g⁻¹ ∈ genGroup nGens)
    (hnElts_mem : ∀ x, x ∈ nElts ↔ x ∈ genGroup nGens)
    (hnc2 : 2 ≤ Nat.card (genGroup nGens))
    (hmin : ∀ y ∈ genGroup nGens, y ≠ 1 → normalClosureGen gGens [y] = genGroup nGens)
    (hcElts_eq : cElts = elts.filter fun c => nGens.all fun g => decide (c * g = g * c))
    (hcElts_mem : ∀ x, x ∈ cElts ↔ x ∈ centralizerSubgroup (genGroup gGens) (genGroup nGens))
    (hNM : ¬ genGroup nGens ≤ M) :
    let ord := Nat.card (genGroup gGens)
    let ncOrd := Nat.card (genGroup nGens)
    ∃ cand ∈ (smallGroupCompP q ord ncOrd gGens elts nGens nElts cElts target).run O,
      genGroup cand.kerGens = M := by
  intro ord ncOrd
  have hMnorm : ∀ g ∈ genGroup gGens, ∀ m ∈ M, g * m * g⁻¹ ∈ M := fun g hg m hm =>
    hMnorm'.conj_mem ⟨m, hMG hm⟩ hm ⟨g, hg⟩
  have hMN_inf : M ⊓ genGroup nGens = ⊥ := by
    have hnorm_inf : ∀ g ∈ genGroup gGens, ∀ k ∈ M ⊓ genGroup nGens, g * k * g⁻¹ ∈ M ⊓ genGroup nGens :=
      fun g hg k hk => ⟨hMnorm g hg k hk.1, hN_norm g hg k hk.2⟩
    rcases eq_bot_or_eq_of_minNormal hmin (M ⊓ genGroup nGens) inf_le_right hnorm_inf with
      hbot | heq
    · exact hbot
    · exfalso; apply hNM; rw [← heq]; exact inf_le_left
  let Csub := centralizerSubgroup (genGroup gGens) (genGroup nGens)
  have hM_le_C : M ≤ Csub := by
    intro m hmM
    refine ⟨hMG hmM, fun n hnN => ?_⟩
    have hcomm : m * n * m⁻¹ * n⁻¹ ∈ M ⊓ genGroup nGens := by
      refine ⟨?_, ?_⟩
      · have hconj : n * m⁻¹ * n⁻¹ ∈ M := hMnorm n (hN_le hnN) m⁻¹ (M.inv_mem hmM)
        have heq : m * n * m⁻¹ * n⁻¹ = m * (n * m⁻¹ * n⁻¹) := by group
        rw [heq]; exact M.mul_mem hmM hconj
      · have hconj : m * n * m⁻¹ ∈ genGroup nGens := hN_norm m (hMG hmM) n hnN
        exact (genGroup nGens).mul_mem hconj ((genGroup nGens).inv_mem hnN)
    rw [hMN_inf, Subgroup.mem_bot] at hcomm
    calc m * n = (m * n * m⁻¹ * n⁻¹) * (n * m) := by group
      _ = 1 * (n * m) := by rw [hcomm]
      _ = n * m := one_mul _
  let Q := genGroup gGens ⧸ M.subgroupOf (genGroup gGens)
  obtain ⟨hQ_simp, hQ_perf⟩ := isSimpleNonabelianTarget_simple_and_perf target hTarg
  have hQ60 : 60 ≤ Nat.card Q := isSimpleNonabelianTarget_card_ge_60 target hTarg
  let ψ : genGroup nGens →* Q :=
    { toFun := fun n => QuotientGroup.mk ⟨n.1, hN_le n.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hψ_ker : ψ.ker = ⊥ := by
    rw [eq_bot_iff]
    intro n hn
    rw [MonoidHom.mem_ker] at hn
    change (QuotientGroup.mk ⟨n.1, hN_le n.2⟩ : Q) = 1 at hn
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at hn
    have hbot : n.1 ∈ M ⊓ genGroup nGens := ⟨hn, n.2⟩
    rw [hMN_inf, Subgroup.mem_bot] at hbot
    exact Subgroup.mem_bot.2 (Subtype.ext hbot)
  have hψ_norm : ψ.range.Normal := by
    refine ⟨fun y hy q => ?_⟩
    rcases hy with ⟨n, rfl⟩
    rcases QuotientGroup.mk_surjective q with ⟨g, rfl⟩
    refine ⟨⟨g.1 * n.1 * g.1⁻¹, hN_norm g.1 g.2 n.1 n.2⟩, ?_⟩
    apply QuotientGroup.eq.2
    have heq : ((⟨g.1 * n.1 * g.1⁻¹, hN_le (hN_norm g.1 g.2 n.1 n.2)⟩ : genGroup gGens))⁻¹ *
        (g * ⟨n.1, hN_le n.2⟩ * g⁻¹) = 1 := by
      apply Subtype.ext
      change (g.1 * n.1 * g.1⁻¹)⁻¹ * (g.1 * n.1 * g.1⁻¹) = 1
      exact inv_mul_cancel _
    change _ ∈ M.subgroupOf (genGroup gGens)
    rw [heq]
    exact (M.subgroupOf (genGroup gGens)).one_mem
  have hψ_ne : ψ.range ≠ ⊥ := by
    intro hbot
    have h1lt : 1 < Nat.card (genGroup nGens) := by omega
    have hnt : Nontrivial (genGroup nGens) := Finite.one_lt_card_iff_nontrivial.1 h1lt
    obtain ⟨n, hn1⟩ := @exists_ne (genGroup nGens) hnt 1
    have hmem : ψ n ∈ (⊥ : Subgroup Q) := by rw [← hbot]; exact ⟨n, rfl⟩
    rw [Subgroup.mem_bot, ← MonoidHom.mem_ker, hψ_ker, Subgroup.mem_bot] at hmem
    exact hn1 hmem
  have hψ_top : ψ.range = ⊤ :=
    (hQ_simp.eq_bot_or_eq_top_of_normal ψ.range).resolve_left hψ_ne
  have hψ_inj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).1 hψ_ker
  have hψ_surj : Function.Surjective ψ := by
    intro y
    have hy : y ∈ ψ.range := by rw [hψ_top]; trivial
    exact hy
  let eN : genGroup nGens ≃* Q := MulEquiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
  have hN60 : 60 ≤ ncOrd := by
    dsimp only [ncOrd]
    rw [Nat.card_congr eN.toEquiv]
    exact hQ60
  have hnot_comm : ¬ IsMulCommutative (genGroup nGens) :=
    not_isMulCommutative_of_surj_simple ψ hψ_surj hQ_perf (by omega)
  have hnot_NC : ¬ genGroup nGens ≤ Csub := fun hle =>
    hnot_comm (isMulCommutative_of_le_centralizer (genGroup nGens) Csub (fun _ hc => hc.2) hle)
  have hC_le : Csub ≤ genGroup gGens := fun _ hx => hx.1
  have hC_norm := centralizerSubgroup_normal hN_norm
  have hNC_inf : genGroup nGens ⊓ Csub = ⊥ := by
    have hnorm_inf : ∀ g ∈ genGroup gGens, ∀ k ∈ genGroup nGens ⊓ Csub,
        g * k * g⁻¹ ∈ genGroup nGens ⊓ Csub :=
      fun g hg k hk => ⟨hN_norm g hg k hk.1, hC_norm g hg k hk.2⟩
    rcases eq_bot_or_eq_of_minNormal hmin (genGroup nGens ⊓ Csub) inf_le_left hnorm_inf with
      hbot | heq
    · exact hbot
    · exfalso; apply hnot_NC; rw [← heq]; exact inf_le_right
  have hcElts_nd : cElts.Nodup := hcElts_eq ▸ helts_nd.filter _
  have hC_card : Nat.card Csub = cElts.length :=
    card_subgroup_eq_list_length Csub hcElts_nd hcElts_mem
  have hM_card_eq : Nat.card (M.subgroupOf (genGroup gGens)) = Nat.card M :=
    Nat.card_congr
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hMG y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hCN_le : Nat.card Csub * ncOrd ≤ ord := by
    rw [inf_comm] at hNC_inf
    exact card_mul_le_of_inf_bot Csub (genGroup nGens) (genGroup gGens) hC_le hN_le hNC_inf
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf (genGroup gGens))
  have hMN_eq : ncOrd * Nat.card M = ord := by
    have h := hlag
    rw [← Nat.card_congr eN.toEquiv, hM_card_eq] at h
    exact h.symm
  have hM_le_card : Nat.card M ≤ Nat.card Csub := Subgroup.card_le_of_le hM_le_C
  have hM_eq_C_card : Nat.card M = Nat.card Csub := by nlinarith
  have hM_eq_C : M = Csub := Subgroup.eq_of_le_of_card_ge hM_le_C hM_eq_C_card.ge
  have hmul_eq : ncOrd * cElts.length = ord := by
    rw [← hC_card, ← hM_eq_C_card, hMN_eq]
  have hdisj_bool : (elts.any fun x => decide (x ≠ 1) && nElts.any (fun y => decide (y = x)) &&
      cElts.any (fun y => decide (y = x))) = false := by
    by_contra htrue
    have htr : (elts.any fun x => decide (x ≠ 1) && nElts.any (fun y => decide (y = x)) &&
        cElts.any (fun y => decide (y = x))) = true := Bool.eq_true_of_not_eq_false htrue
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htr
    rcases htr with ⟨x, _, ⟨⟨hx1, y1, hy1, h1⟩, y2, hy2, h2⟩⟩
    have hxN : x ∈ genGroup nGens := (hnElts_mem x).1 (h1 ▸ hy1)
    have hxC : x ∈ Csub := (hcElts_mem x).1 (h2 ▸ hy2)
    have hbot : x ∈ (⊥ : Subgroup (Perm (Fin q))) := hNC_inf ▸ ⟨hxN, hxC⟩
    rw [Subgroup.mem_bot] at hbot
    exact hx1 hbot
  have hC_cond : ncOrd * cElts.length = ord ∧ 60 ≤ ncOrd ∧
      (elts.any fun x => decide (x ≠ 1) && nElts.any (fun y => decide (y = x)) &&
        cElts.any (fun y => decide (y = x))) = false := ⟨hmul_eq, hN60, hdisj_bool⟩
  let cCosets := leftCosetsList cElts elts
  let cqGens := gGens.map (leftCosetPerm cElts cCosets)
  have hcos := leftCosetsList_spec hcElts_mem helts_mem hC_le
  have hperm := leftCosetPerm_spec hcElts_mem hC_norm hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1
  obtain ⟨π, hπ_surj, _, hπ_ker⟩ := coset_quot_iso_from_leftCosetPerm hcElts_mem hC_norm
    hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1 gGens gGens rfl
  have hker_eq_M : π.ker = M.subgroupOf (genGroup gGens) := by rw [hπ_ker, hM_eq_C]
  have e_self : Q ≃* genGroup cqGens :=
    (QuotientGroup.quotientMulEquivOfEq hker_eq_M.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj)
  have hTarg_self := isSimpleNonabelianTarget_of_mulEquiv e_self.symm target hTarg
  have hcard_self : Nat.card (genGroup cqGens) ≤ ncOrd := by
    rw [← Nat.card_congr e_self.toEquiv, ← Nat.card_congr eN.toEquiv]
  obtain ⟨subCand, hself⟩ := Option.isSome_iff_exists.1
    (checkTargetSelfP_complete O hcard_self hTarg_self)
  have hsub_valid := checkTargetSelfP_sound O hself
  have hsimsC := simsReduceP_spec O cElts
  have hC_gen : genGroup ((simsReduceP cElts).run O) = Csub := by
    have heq : genGroup cElts = Csub := by
      apply le_antisymm
      · rw [genGroup_le_iff]; intro x hx; exact (hcElts_mem x).1 hx
      · intro x hx; exact mem_genGroup_of_mem ((hcElts_mem x).2 hx)
    exact hsimsC.1.trans heq
  have hpb := pullbackQuotMapP_spec O (gGens := gGens) (cGens := (simsReduceP cElts).run O)
    (proj := leftCosetPerm cElts cCosets) (hC_gen.le.trans hC_le) hperm.2.1
    (fun g hg => by rw [hC_gen]; exact hperm.2.2.1 g hg) hsub_valid.1
  let cand := (pullbackQuotMapP q cCosets.length gGens ((simsReduceP cElts).run O)
    (leftCosetPerm cElts cCosets) target subCand).run O
  refine ⟨cand, ?_, ?_⟩
  · dsimp only [smallGroupCompP]
    rw [dite_eq_left hC_cond, Prog.run_bind, Prog.run_bind, hself,
      Prog.run_bind, Prog.run_pure']
    exact List.mem_singleton_self _
  · ext g
    rw [hpb.2.2 g, hsub_valid.2.1]
    constructor
    · rintro ⟨hgG, hg1⟩
      rw [Subgroup.mem_bot] at hg1
      rw [hM_eq_C]
      exact (hcElts_mem g).1 ((hcElts_mem g).2 ((hperm.2.2.1 g hgG).1 hg1))
    · intro hgM
      have hgC : g ∈ Csub := hM_eq_C ▸ hgM
      exact ⟨hC_le hgC, Subgroup.mem_bot.2 ((hperm.2.2.1 g (hC_le hgC)).2 hgC)⟩

theorem smallGroupSimpleQuotientsP_complete (O : GOracle) :
    ∀ (fuel q : ℕ) (gGens : List (Perm (Fin q))) (target : SimpleTarget) (cap : ℕ),
      Nat.card (genGroup gGens) ≤ cap →
      cap < 2 ^ fuel →
      ∀ (M : Subgroup (Perm (Fin q))) [(M.subgroupOf (genGroup gGens)).Normal],
        M ≤ genGroup gGens →
        IsSimpleNonabelianTarget target (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) →
        ∃ cand ∈ (smallGroupSimpleQuotientsP q gGens target cap fuel).run O,
          genGroup cand.kerGens = M := by
  intro fuel
  induction fuel with
  | zero =>
    intro q gGens _ cap hcap hlt
    have hpos : 1 ≤ Nat.card (genGroup gGens) := Nat.card_pos
    have : cap < 1 := by simpa using hlt
    omega
  | succ fuel ih =>
    intro q gGens target cap hcap hlt M hMnorm' hMG hTarg
    have hMnorm : ∀ g ∈ genGroup gGens, ∀ m ∈ M, g * m * g⁻¹ ∈ M := fun g hg m hm =>
      hMnorm'.conj_mem ⟨m, hMG hm⟩ hm ⟨g, hg⟩
    have hQ60 : 60 ≤ Nat.card (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) :=
      isSimpleNonabelianTarget_card_ge_60 target hTarg
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (M.subgroupOf (genGroup gGens))
    have hM_card_pos : 0 < Nat.card (M.subgroupOf (genGroup gGens)) := Nat.card_pos
    set ord := Nat.card (genGroup gGens)
    have hord60 : 60 ≤ ord := by nlinarith
    dsimp only [smallGroupSimpleQuotientsP]
    rw [Prog.run_bind, run_groupOrderP]
    have hnot : ¬ (ord < 60 ∨ cap < ord) := by omega
    rw [dite_eq_right hnot, Prog.run_bind]
    have hcap1 : 1 ≤ cap := by omega
    have helts := allGroupEltsP_spec O gGens hcap1 hcap
    let elts := (allGroupEltsP q gGens cap).run O
    have hmnc := minNormalClosureP_spec O (q := q) (by omega : 2 ≤ ord) helts.2.2.2
    rw [Prog.run_bind, Prog.run_bind, Prog.run_bind]
    let nGens := ((minNormalClosureP q gGens elts).run O).1
    let ncOrd := ((minNormalClosureP q gGens elts).run O).2
    let nElts := (allGroupEltsP q nGens ncOrd).run O
    let cElts := (centralizerInListP q nGens elts).run O
    have hN_le : genGroup nGens ≤ genGroup gGens := hmnc.2.1
    have hN_norm := hmnc.2.2.1
    have hN_card : Nat.card (genGroup nGens) = ncOrd := hmnc.2.2.2.1
    have hnc2 : 2 ≤ ncOrd := hmnc.2.2.2.2.1
    have hnc_le : ncOrd ≤ ord := hmnc.2.2.2.2.2.1
    have hnElts := allGroupEltsP_spec O nGens (by omega) hN_card.le
    by_cases hNM : genGroup nGens ≤ M
    · have hM_lt : Nat.card (M.subgroupOf (genGroup gGens)) < ord := by nlinarith
      have hN_ne_G : genGroup nGens ≠ genGroup gGens := by
        intro heq
        have hM_eq_G : M = genGroup gGens := le_antisymm hMG (heq ▸ hNM)
        have htop : M.subgroupOf (genGroup gGens) = ⊤ := by
          rw [eq_top_iff]; rintro ⟨g, hg⟩ _; rw [hM_eq_G]; exact hg
        rw [htop, Subgroup.card_top] at hM_lt
        omega
      have hnc_lt : ncOrd < ord := by
        by_contra hge
        have heq := Subgroup.eq_of_le_of_card_ge hN_le (by omega)
        exact hN_ne_G heq
      have hProp : ncOrd < ord ∧ 2 ≤ ncOrd := ⟨hnc_lt, hnc2⟩
      let qCosets := leftCosetsList nElts elts
      let qGens := gGens.map (leftCosetPerm nElts qCosets)
      have hcos := leftCosetsList_spec hnElts.2.2.2 helts.2.2.2 hN_le
      obtain ⟨π, hπ_surj, hπ_eq, hπ_ker⟩ := coset_quot_iso_from_leftCosetPerm hnElts.2.2.2 hN_norm
        hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1 gGens gGens rfl
      have hker_le_M : π.ker ≤ M.subgroupOf (genGroup gGens) := by
        rw [hπ_ker]
        rintro ⟨x, hxG⟩ hxN
        exact hNM hxN
      obtain ⟨hM_q_norm, hM_q_mem, ⟨eQ⟩⟩ :=
        quotient_equiv_of_ker_le π hπ_surj (M.subgroupOf (genGroup gGens)) hker_le_M
      let M_sub : Subgroup (Perm (Fin qCosets.length)) :=
        (Subgroup.map π (M.subgroupOf (genGroup gGens))).map (genGroup qGens).subtype
      have hM_sub_le : M_sub ≤ genGroup qGens := by
        rintro _ ⟨y, _, rfl⟩; exact y.2
      have hM_sub_norm : ∀ a ∈ genGroup qGens, ∀ k ∈ M_sub, a * k * a⁻¹ ∈ M_sub := by
        rintro a ha _ ⟨k, hk, rfl⟩
        exact ⟨⟨a, ha⟩ * k * ⟨a, ha⟩⁻¹, hM_q_norm.conj_mem _ hk ⟨a, ha⟩, rfl⟩
      have hMsubN : (M_sub.subgroupOf (genGroup qGens)).Normal :=
        ⟨fun ⟨m, hmG⟩ hmM ⟨a, haG⟩ => hM_sub_norm a haG m hmM⟩
      have := hMsubN
      have hsub_eq : M_sub.subgroupOf (genGroup qGens) = Subgroup.map π (M.subgroupOf (genGroup gGens)) := by
        ext y
        simp only [Subgroup.mem_subgroupOf, M_sub, Subgroup.mem_map, Subgroup.coe_subtype]
        constructor
        · rintro ⟨z, hz, hzy⟩; rwa [Subtype.ext hzy] at hz
        · intro hy; exact ⟨y, hy, rfl⟩
      have e_fin : (genGroup qGens ⧸ M_sub.subgroupOf (genGroup qGens)) ≃*
          (genGroup gGens ⧸ M.subgroupOf (genGroup gGens)) :=
        (QuotientGroup.quotientMulEquivOfEq hsub_eq).trans eQ
      have hTarg' := isSimpleNonabelianTarget_of_mulEquiv e_fin target hTarg
      have hq_card : Nat.card (genGroup qGens) = qCosets.length := by
        have e1 := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
        have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
        rw [Nat.card_congr e1.toEquiv, hπ_ker] at hq
        have hNsub : Nat.card ((genGroup nGens).subgroupOf (genGroup gGens)) = ncOrd := by
          rw [← hN_card]
          exact Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hN_le y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hNsub] at hq
        have hcos_card := hcos.2.2.2.2.2
        rw [hN_card] at hcos_card
        have : Nat.card (genGroup qGens) * ncOrd = qCosets.length * ncOrd := hq.symm.trans hcos_card.symm
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      have hq_cap : Nat.card (genGroup qGens) ≤ cap / 2 := by
        have hcos_card := hcos.2.2.2.2.2
        rw [hN_card, ← hq_card] at hcos_card
        have h2mul : Nat.card (genGroup qGens) * 2 ≤ cap := by
          calc Nat.card (genGroup qGens) * 2 ≤ Nat.card (genGroup qGens) * ncOrd :=
              Nat.mul_le_mul_left _ hnc2
            _ = ord := hcos_card
            _ ≤ cap := hcap
        exact Nat.le_div_iff_mul_le (by omega) |>.2 h2mul
      have hcap2_lt : cap / 2 < 2 ^ fuel := by
        rw [pow_succ'] at hlt
        omega
      obtain ⟨subCand, hsub_mem, hsub_ker⟩ :=
        ih qCosets.length qGens target (cap / 2) hq_cap hcap2_lt M_sub hM_sub_le hTarg'
      have hperm := leftCosetPerm_spec hnElts.2.2.2 hN_norm hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1
      obtain ⟨hsubV, _⟩ :=
        (smallGroupSimpleQuotientsP_sound_and_count O fuel qCosets.length qGens target (cap / 2)).1
          subCand hsub_mem
      have hpb := pullbackQuotMapP_spec O (gGens := gGens) (cGens := nGens)
        (proj := leftCosetPerm nElts qCosets) hN_le hperm.2.1 hperm.2.2.1 hsubV
      let cand := (pullbackQuotMapP q qCosets.length gGens nGens (leftCosetPerm nElts qCosets) target subCand).run O
      refine ⟨cand, ?_, ?_⟩
      · rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']
        refine List.mem_append_right _ ?_
        rw [dite_eq_left hProp, Prog.run_bind, Prog.run_mapM]
        exact List.mem_map.2 ⟨subCand, hsub_mem, rfl⟩
      · ext g
        rw [hpb.2.2 g, hsub_ker]
        constructor
        · rintro ⟨hgG, hgMq⟩
          have hmem_sub : π ⟨g, hgG⟩ ∈ Subgroup.map π (M.subgroupOf (genGroup gGens)) := by
            rcases hgMq with ⟨y, hy, hy_eq⟩
            have hy_eq' : π ⟨g, hgG⟩ = y := Subtype.ext ((hπ_eq ⟨g, hgG⟩).trans hy_eq.symm)
            rwa [hy_eq']
          exact (hM_q_mem ⟨g, hgG⟩).1 hmem_sub
        · intro hgM
          refine ⟨hMG hgM, ?_⟩
          have hmem_sub := (hM_q_mem ⟨g, hMG hgM⟩).2 hgM
          exact ⟨π ⟨g, hMG hgM⟩, hmem_sub, hπ_eq ⟨g, hMG hgM⟩⟩
    · have hcElts_eq : cElts = elts.filter fun c => nGens.all fun g => decide (c * g = g * c) := by
        simp [cElts, centralizerInListP]
      have hcElts_mem : ∀ x, x ∈ cElts ↔ x ∈ centralizerSubgroup (genGroup gGens) (genGroup nGens) := by
        intro x; rw [centralizerInListP_spec, helts.2.2.2]; rfl
      obtain ⟨cand, hcand_mem, hcand_ker⟩ :=
        smallGroupCompP_complete_complement O hMG hTarg helts.1 helts.2.2.2 hN_le hN_norm
          hnElts.2.2.2 (by omega) hmnc.2.2.2.2.2.2 hcElts_eq hcElts_mem hNM
      refine ⟨cand, ?_, hcand_ker⟩
      rw [Prog.run_bind, Prog.run_bind, Prog.run_pure']
      refine List.mem_append_left _ ?_
      simpa [hN_card] using hcand_mem

end SmallSolver

/-! ## 4. Cost of `smallGroupSimpleQuotientsP` -/

section SmallCost

private lemma cost_smallGroupCompP {O : GOracle} (hO : Level0Spec O) :
    ∃ Kcomp : ℕ, ∀ (q ord ncOrd : ℕ) (gGens elts nGens nElts cElts : List (Perm (Fin q)))
      (target : SimpleTarget) (M0 : ℕ),
      let M := M0 + 2
      q ≤ M0 → ncOrd ≤ M0 → target.qDeg ≤ M0 → gGens.length ≤ M0 →
      elts.length + 1 ≤ M → cElts.length ≤ M →
      (smallGroupCompP q ord ncOrd gGens elts nGens nElts cElts target).cost O ≤
        Kcomp * M ^ Kcomp := by
  obtain ⟨Ks, hKs⟩ := cost_simsReduceP hO
  obtain ⟨Kself, hKself⟩ := cost_checkTargetSelfP hO
  obtain ⟨Kpb, hKpb⟩ := cost_pullbackQuotMapP hO
  let F : ℕ → ℕ := fun X =>
    let M := X + 2
    Ks * (2 * M) ^ Ks + Kself * (4 * M) ^ Kself + Kpb * (6 * M + 2 * (M * M)) ^ Kpb
  have hF : PolyB F := by
    have hM : PolyB (fun X => X + 2) := polyB_add polyB_id (polyB_const 2)
    have h2M : PolyB (fun X => 2 * (X + 2)) := polyB_mul (polyB_const 2) hM
    have h4M : PolyB (fun X => 4 * (X + 2)) := polyB_mul (polyB_const 4) hM
    have h6M : PolyB (fun X => 6 * (X + 2)) := polyB_mul (polyB_const 6) hM
    have hM2 : PolyB (fun X => (X + 2) * (X + 2)) := polyB_mul hM hM
    have hQ : PolyB (fun X => 6 * (X + 2) + 2 * ((X + 2) * (X + 2))) :=
      polyB_add h6M (polyB_mul (polyB_const 2) hM2)
    exact polyB_add (polyB_add (polyB_mul (polyB_const Ks) (polyB_pow h2M Ks))
      (polyB_mul (polyB_const Kself) (polyB_pow h4M Kself)))
      (polyB_mul (polyB_const Kpb) (polyB_pow hQ Kpb))
  obtain ⟨Kcomp, hKcomp⟩ := hF
  refine ⟨Kcomp, fun q ord ncOrd gGens elts nGens nElts cElts target M0 => ?_⟩
  intro M hqM hncM htM hgM heltsM hcM
  dsimp only [smallGroupCompP]
  by_cases hC : ncOrd * cElts.length = ord ∧ 60 ≤ ncOrd ∧
      (elts.any fun x => decide (x ≠ 1) && nElts.any (fun y => decide (y = x)) &&
        cElts.any (fun y => decide (y = x))) = false
  · rw [dite_eq_left hC, Prog.cost_bind, Prog.cost_bind]
    set cGens := (simsReduceP cElts).run O
    let cCosets := leftCosetsList cElts elts
    let cqGens := gGens.map (leftCosetPerm cElts cCosets)
    have hcos_len : cCosets.length ≤ M :=
      (leftCosetsList_length_le cElts elts).trans (by omega)
    have hs1 : (simsReduceP cElts).cost O ≤ Ks * (2 * M) ^ Ks :=
      (hKs q cElts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have hs2 : (checkTargetSelfP cCosets.length cqGens target ncOrd).cost O ≤ Kself * (4 * M) ^ Kself :=
      (hKself cCosets.length cqGens target ncOrd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
        dsimp only [cqGens]; rw [List.length_map]; omega) _))
    have hs3 : (match (checkTargetSelfP cCosets.length cqGens target ncOrd).run O with
        | none => pure ([] : List (SimpleQuotCand q target))
        | some subCand => do
          let cand ← pullbackQuotMapP q cCosets.length gGens cGens (leftCosetPerm cElts cCosets) target subCand
          pure [cand]).cost O ≤ Kpb * (6 * M + 2 * (M * M)) ^ Kpb := by
      cases hself : (checkTargetSelfP cCosets.length cqGens target ncOrd).run O with
      | none => simp [Prog.cost_pure']
      | some subCand =>
        rw [Prog.cost_bind, Prog.cost_pure', add_zero]
        obtain ⟨hsubV, _, hsubD⟩ := checkTargetSelfP_sound O hself
        have hcg_len := (simsReduceP_spec O cElts).2
        have hsk_len : subCand.kerGens.length ≤ cCosets.length * cCosets.length := hsubV.1
        refine (hKpb q cCosets.length gGens cGens _ target subCand).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
        have hqq : q * q ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
        have hcc : cCosets.length * cCosets.length ≤ M * M := Nat.mul_le_mul hcos_len hcos_len
        have hcgl : cGens.length ≤ q * q := hcg_len
        dsimp only [cqGens] at hsubD
        rw [List.length_map] at hsubD
        dsimp only [M] at *
        omega
    have hrearr : Ks * (2 * M) ^ Ks + (Kself * (4 * M) ^ Kself + Kpb * (6 * M + 2 * (M * M)) ^ Kpb) =
        F M0 := by
      dsimp only [F, M]; ac_rfl
    exact ((Nat.add_le_add hs1 (Nat.add_le_add hs2 hs3)).trans_eq hrearr).trans (hKcomp M0)
  · rw [dite_eq_right hC, Prog.cost_pure']
    exact Nat.zero_le _

private lemma smallGroupQuot_subCands_len_le (O : GOracle) {fuel q cap : ℕ}
    {gGens elts nGens nElts : List (Perm (Fin q))} {target : SimpleTarget}
    (hordCap : Nat.card (genGroup gGens) ≤ cap) (hN_le : genGroup nGens ≤ genGroup gGens)
    (hN_norm : ∀ g ∈ genGroup gGens, ∀ n ∈ genGroup nGens, g * n * g⁻¹ ∈ genGroup nGens)
    (hnElts_mem : ∀ x, x ∈ nElts ↔ x ∈ genGroup nGens)
    (helts : ∀ x, x ∈ elts ↔ x ∈ genGroup gGens) :
    let qCosets := leftCosetsList nElts elts
    let qGens := gGens.map (leftCosetPerm nElts qCosets)
    let subCands := (smallGroupSimpleQuotientsP qCosets.length qGens target (cap / 2) fuel).run O
    subCands.length ≤ max 1 cap := by
  intro qCosets qGens subCands
  cases hsc : subCands with
  | nil => simp
  | cons s ss =>
    have hs_mem : s ∈ subCands := by rw [hsc]; exact List.mem_cons_self
    obtain ⟨_, hsub_cnt⟩ :=
      smallGroupSimpleQuotientsP_sound_and_count O fuel qCosets.length qGens target (cap / 2)
    obtain ⟨_, _, hpow⟩ := hsub_cnt s hs_mem
    have hlt_pow : subCands.length < 60 ^ subCands.length := Nat.lt_pow_self (by omega)
    have hcos := leftCosetsList_spec hnElts_mem helts hN_le
    have hperm := leftCosetPerm_spec hnElts_mem hN_norm hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1
    obtain ⟨π, hπ_surj, hπ_eq, _⟩ := coset_quot_iso_from_leftCosetPerm hnElts_mem hN_norm
      hcos.2.2.1 hcos.2.2.2.1 hcos.2.2.2.2.1 gGens gGens rfl
    have hker : π.ker = (genGroup nGens).subgroupOf (genGroup gGens) := by
      ext g; simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, hπ_eq]
      exact hperm.2.2.1 g.1 g.2
    have e1 := QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
    have hq := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr e1.toEquiv, hker] at hq
    have hNpos : 1 ≤ Nat.card ((genGroup nGens).subgroupOf (genGroup gGens)) := Nat.card_pos
    have hle_ord : Nat.card (genGroup qGens) ≤ Nat.card (genGroup gGens) := by
      calc Nat.card (genGroup qGens) = Nat.card (genGroup qGens) * 1 := (mul_one _).symm
        _ ≤ Nat.card (genGroup qGens) * Nat.card ((genGroup nGens).subgroupOf (genGroup gGens)) :=
          Nat.mul_le_mul_left _ hNpos
        _ = Nat.card (genGroup gGens) := hq.symm
    have hq_le_cap : Nat.card (genGroup qGens) ≤ cap := hle_ord.trans hordCap
    have h60_le : 60 ^ subCands.length ≤ max 1 cap := hpow.trans (max_le_max le_rfl hq_le_cap)
    have hle := (hlt_pow.trans_le h60_le).le
    rw [hsc] at hle
    exact hle

private lemma smallGroupSimpleQuotientsP_step_cost_poly {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (fuel q : ℕ) (gGens : List (Perm (Fin q))) (target : SimpleTarget) (cap : ℕ),
      (smallGroupSimpleQuotientsP q gGens target cap fuel).cost O ≤
        (fuel + 1) * K * (max q cap + target.qDeg + gGens.length + 2) ^ K := by
  obtain ⟨Ko, hKo⟩ := cost_groupOrderP hO
  obtain ⟨Ka, hKa⟩ := cost_allGroupEltsP hO
  obtain ⟨Km, hKm⟩ := cost_minNormalClosureP hO
  obtain ⟨Kc, hKc⟩ := cost_centralizerInListP hO
  obtain ⟨Kcomp, hKcomp⟩ := cost_smallGroupCompP hO
  obtain ⟨Kpb, hKpb⟩ := cost_pullbackQuotMapP hO
  let F : ℕ → ℕ := fun X =>
    let M := X + 2
    Ko * M ^ Ko + Ka * (2 * M) ^ Ka + Km * (2 * M) ^ Km +
      Ka * (2 * M + M * M) ^ Ka + Kc * (2 * M + M * M) ^ Kc +
      Kcomp * M ^ Kcomp + M * Kpb * (5 * M + 3 * (M * M)) ^ Kpb
  have hF : PolyB F := by
    have hM : PolyB (fun X => X + 2) := polyB_add polyB_id (polyB_const 2)
    have h2M : PolyB (fun X => 2 * (X + 2)) := polyB_mul (polyB_const 2) hM
    have h5M : PolyB (fun X => 5 * (X + 2)) := polyB_mul (polyB_const 5) hM
    have hM2 : PolyB (fun X => (X + 2) * (X + 2)) := polyB_mul hM hM
    have hQ1 : PolyB (fun X => 2 * (X + 2) + (X + 2) * (X + 2)) := polyB_add h2M hM2
    have hQ3 : PolyB (fun X => 5 * (X + 2) + 3 * ((X + 2) * (X + 2))) :=
      polyB_add h5M (polyB_mul (polyB_const 3) hM2)
    exact polyB_add (polyB_add (polyB_add (polyB_add (polyB_add (polyB_add
      (polyB_mul (polyB_const Ko) (polyB_pow hM Ko))
      (polyB_mul (polyB_const Ka) (polyB_pow h2M Ka)))
      (polyB_mul (polyB_const Km) (polyB_pow h2M Km)))
      (polyB_mul (polyB_const Ka) (polyB_pow hQ1 Ka)))
      (polyB_mul (polyB_const Kc) (polyB_pow hQ1 Kc)))
      (polyB_mul (polyB_const Kcomp) (polyB_pow hM Kcomp)))
      (polyB_mul (polyB_mul hM (polyB_const Kpb)) (polyB_pow hQ3 Kpb))
  obtain ⟨K, hK⟩ := hF
  refine ⟨K, fun fuel => ?_⟩
  induction fuel with
  | zero =>
    intro q gGens target cap
    simp [smallGroupSimpleQuotientsP]
  | succ fuel ih =>
    intro q gGens target cap
    set M0 := max q cap + target.qDeg + gGens.length
    set M := M0 + 2
    have hM1 : 1 ≤ M := by dsimp only [M, M0]; omega
    have hStep : F M0 ≤ K * M ^ K := hK M0
    dsimp only [smallGroupSimpleQuotientsP]
    rw [Prog.cost_bind, run_groupOrderP]
    set ord := Nat.card (genGroup gGens)
    have h1 : (groupOrderP q gGens).cost O ≤ Ko * M ^ Ko :=
      (hKo q gGens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [M, M0]; omega) _))
    by_cases hOrd : ord < 60 ∨ cap < ord
    · rw [dite_eq_left hOrd, Prog.cost_pure', add_zero]
      have hle : Ko * M ^ Ko ≤ F M0 := by
        rw [show F M0 = Ko * M ^ Ko + (Ka * (2 * M) ^ Ka + Km * (2 * M) ^ Km +
          Ka * (2 * M + M * M) ^ Ka + Kc * (2 * M + M * M) ^ Kc +
          Kcomp * M ^ Kcomp + M * Kpb * (5 * M + 3 * (M * M)) ^ Kpb) from by
          dsimp only [F, M]; omega]
        exact Nat.le_add_right _ _
      calc (groupOrderP q gGens).cost O ≤ K * M ^ K := h1.trans (hle.trans hStep)
        _ = 1 * (K * M ^ K) := (one_mul _).symm
        _ ≤ (fuel + 1 + 1) * (K * M ^ K) := Nat.mul_le_mul_right _ (by omega)
        _ = (fuel + 1 + 1) * K * M ^ K := by ring
    · rw [dite_eq_right hOrd]
      have hord60 : 60 ≤ ord := by omega
      have hordCap : ord ≤ cap := by omega
      have hcap1 : 1 ≤ cap := by omega
      have helts := allGroupEltsP_spec O gGens hcap1 hordCap
      set elts := (allGroupEltsP q gGens cap).run O
      have hmnc := minNormalClosureP_spec O (q := q) (by omega : 2 ≤ ord) helts.2.2.2
      set mncRes := (minNormalClosureP q gGens elts).run O
      set nGens := mncRes.1
      set ncOrd := mncRes.2
      set nElts := (allGroupEltsP q nGens ncOrd).run O
      set cElts := (centralizerInListP q nGens elts).run O
      have h2 : (allGroupEltsP q gGens cap).cost O ≤ Ka * (2 * M) ^ Ka :=
        (hKa q gGens cap).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
          dsimp only [M, M0]; omega) _))
      have helts_len : elts.length ≤ cap := helts.2.2.1
      have h3 : (minNormalClosureP q gGens elts).cost O ≤ Km * (2 * M) ^ Km :=
        (hKm q gGens elts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
          dsimp only [M, M0] at *; omega) _))
      have hnGens_len : nGens.length ≤ q * q := hmnc.1
      have hncOrd_le : ncOrd ≤ ord := hmnc.2.2.2.2.2.1
      have h4 : (allGroupEltsP q nGens ncOrd).cost O ≤ Ka * (2 * M + M * M) ^ Ka :=
        (hKa q nGens ncOrd).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
          have hqq : q * q ≤ M * M := Nat.mul_le_mul (by dsimp only [M, M0]; omega) (by dsimp only [M, M0]; omega)
          dsimp only [M, M0] at *
          omega) _))
      have hcElts_eq : cElts = elts.filter fun c => nGens.all fun g => decide (c * g = g * c) := by
        simp [cElts, centralizerInListP]
      have hcElts_len : cElts.length ≤ cap := by
        have hf := List.length_filter_le (fun c => nGens.all fun g => decide (c * g = g * c)) elts
        rw [← hcElts_eq] at hf
        exact hf.trans helts_len
      have h5 : (centralizerInListP q nGens elts).cost O ≤ Kc * (2 * M + M * M) ^ Kc :=
        (hKc q nGens elts).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
          have hqq : q * q ≤ M * M := Nat.mul_le_mul (by dsimp only [M, M0]; omega) (by dsimp only [M, M0]; omega)
          dsimp only [M, M0] at *
          omega) _))
      have hcomp_cost : (smallGroupCompP q ord ncOrd gGens elts nGens nElts cElts target).cost O ≤
          Kcomp * M ^ Kcomp :=
        hKcomp q ord ncOrd gGens elts nGens nElts cElts target M0
          (by have := le_max_left q cap; dsimp only [M0]; omega)
          (by have := le_max_right q cap; dsimp only [M0]; omega)
          (by dsimp only [M0]; omega)
          (by dsimp only [M0]; omega)
          (by have := le_max_right q cap; dsimp only [M, M0] at *; omega)
          (by have := le_max_right q cap; dsimp only [M, M0] at *; omega)
      let quotProg : GProg (List (SimpleQuotCand q target)) :=
        if _hProp : ncOrd < ord ∧ 2 ≤ ncOrd then do
          let qCosets := leftCosetsList nElts elts
          let qGens := gGens.map (leftCosetPerm nElts qCosets)
          let subCands ← smallGroupSimpleQuotientsP qCosets.length qGens target (cap / 2) fuel
          subCands.mapM (pullbackQuotMapP q qCosets.length gGens nGens (leftCosetPerm nElts qCosets) target)
        else pure []
      have hquot_cost : quotProg.cost O ≤
          (fuel + 1) * K * M ^ K + M * Kpb * (5 * M + 3 * (M * M)) ^ Kpb := by
        dsimp only [quotProg]
        by_cases hProp : ncOrd < ord ∧ 2 ≤ ncOrd
        · rw [dite_eq_left hProp, Prog.cost_bind]
          let qCosets := leftCosetsList nElts elts
          let qGens := gGens.map (leftCosetPerm nElts qCosets)
          have hN_card := hmnc.2.2.2.1
          have hnElts := allGroupEltsP_spec O nGens (by omega) hN_card.le
          have hcos := leftCosetsList_spec hnElts.2.2.2 helts.2.2.2 hmnc.2.1
          have hqcos_le : qCosets.length ≤ ord := by
            have hcos_card := hcos.2.2.2.2.2
            rw [hN_card] at hcos_card
            calc qCosets.length = qCosets.length * 1 := (mul_one _).symm
              _ ≤ qCosets.length * ncOrd := Nat.mul_le_mul_left _ (by omega)
              _ = ord := hcos_card
          have hmax_le : max qCosets.length (cap / 2) ≤ max q cap :=
            max_le ((hqcos_le.trans hordCap).trans (le_max_right _ _))
              ((Nat.div_le_self _ _).trans (le_max_right _ _))
          have hrec_le : (smallGroupSimpleQuotientsP qCosets.length qGens target (cap / 2) fuel).cost O ≤
              (fuel + 1) * K * M ^ K := by
            refine (ih qCosets.length qGens target (cap / 2)).trans (Nat.mul_le_mul_left _ ?_)
            refine Nat.pow_le_pow_left ?_ K
            have hqgl : qGens.length = gGens.length := List.length_map _
            rw [hqgl]
            dsimp only [M, M0]
            omega
          obtain ⟨hsub_valid, _⟩ :=
            smallGroupSimpleQuotientsP_sound_and_count O fuel qCosets.length qGens target (cap / 2)
          set subCands := (smallGroupSimpleQuotientsP qCosets.length qGens target (cap / 2) fuel).run O
          have hlen_sub : subCands.length ≤ M := by
            have h1 : subCands.length ≤ max 1 cap :=
              smallGroupQuot_subCands_len_le O (fuel := fuel) (target := target)
                hordCap hmnc.2.1 hmnc.2.2.1 hnElts.2.2.2 helts.2.2.2
            have hcm : max 1 cap ≤ M := by
              have hrc := le_max_right q cap
              dsimp only [M, M0]
              omega
            exact h1.trans hcm
          have hbody_pb : ∀ sc ∈ subCands,
              (pullbackQuotMapP q qCosets.length gGens nGens (leftCosetPerm nElts qCosets) target sc).cost O ≤
                Kpb * (5 * M + 3 * (M * M)) ^ Kpb := by
            intro sc hsc_mem
            obtain ⟨hscV, hscD⟩ := hsub_valid sc hsc_mem
            have hker_sc := hscV.1
            have hqM : q ≤ M := (le_max_left q cap).trans (by dsimp only [M, M0]; omega)
            have hqcM : qCosets.length ≤ M := (hqcos_le.trans hordCap).trans ((le_max_right q cap).trans (by dsimp only [M, M0]; omega))
            have hqq : q * q ≤ M * M := Nat.mul_le_mul hqM hqM
            have hcc : qCosets.length * qCosets.length ≤ M * M := Nat.mul_le_mul hqcM hqcM
            have htM : target.qDeg ≤ M := by dsimp only [M, M0]; omega
            have hgM : gGens.length ≤ M := by dsimp only [M, M0]; omega
            have hqgl : qGens.length = gGens.length := List.length_map _
            rw [hqgl] at hscD
            refine (hKpb q qCosets.length gGens nGens _ target sc).trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
            omega
          have hmap_le : Prog.cost O (List.mapM (pullbackQuotMapP q qCosets.length gGens nGens
              (leftCosetPerm nElts qCosets) target) subCands) ≤
              M * Kpb * (5 * M + 3 * (M * M)) ^ Kpb := by
            calc Prog.cost O (List.mapM (pullbackQuotMapP q qCosets.length gGens nGens
                  (leftCosetPerm nElts qCosets) target) subCands)
                ≤ subCands.length * (Kpb * (5 * M + 3 * (M * M)) ^ Kpb) :=
                Prog.cost_mapM_le O _ subCands hbody_pb
              _ ≤ M * (Kpb * (5 * M + 3 * (M * M)) ^ Kpb) := Nat.mul_le_mul_right _ hlen_sub
              _ = M * Kpb * (5 * M + 3 * (M * M)) ^ Kpb := by ring
          exact Nat.add_le_add hrec_le hmap_le
        · rw [dite_eq_right hProp, Prog.cost_pure']
          exact Nat.zero_le _
      rw [Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind, Prog.cost_bind,
        Prog.cost_bind, Prog.cost_pure', add_zero]
      have hF_eq : F M0 = Ko * M ^ Ko + Ka * (2 * M) ^ Ka + Km * (2 * M) ^ Km +
          Ka * (2 * M + M * M) ^ Ka + Kc * (2 * M + M * M) ^ Kc +
          Kcomp * M ^ Kcomp + M * Kpb * (5 * M + 3 * (M * M)) ^ Kpb := rfl
      have hsum_raw := Nat.add_le_add h1 (Nat.add_le_add h2 (Nat.add_le_add h3 (Nat.add_le_add h4
        (Nat.add_le_add h5 (Nat.add_le_add hcomp_cost hquot_cost)))))
      have hrearr : Ko * M ^ Ko + (Ka * (2 * M) ^ Ka + (Km * (2 * M) ^ Km +
          (Ka * (2 * M + M * M) ^ Ka + (Kc * (2 * M + M * M) ^ Kc +
            (Kcomp * M ^ Kcomp + ((fuel + 1) * K * M ^ K + M * Kpb * (5 * M + 3 * (M * M)) ^ Kpb)))))) =
          (fuel + 1) * K * M ^ K + F M0 := by
        rw [hF_eq]; ac_rfl
      calc (groupOrderP q gGens).cost O + ((allGroupEltsP q gGens cap).cost O +
            ((minNormalClosureP q gGens elts).cost O + ((allGroupEltsP q nGens ncOrd).cost O +
              ((centralizerInListP q nGens elts).cost O +
                ((smallGroupCompP q ord ncOrd gGens elts nGens nElts cElts target).cost O +
                  quotProg.cost O))))) ≤ (fuel + 1) * K * M ^ K + F M0 := hsum_raw.trans_eq hrearr
        _ ≤ (fuel + 1) * K * M ^ K + K * M ^ K := Nat.add_le_add_left hStep _
        _ = (fuel + 1 + 1) * K * M ^ K := by ring

theorem cost_smallGroupSimpleQuotientsP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (fuel q : ℕ) (gGens : List (Perm (Fin q))) (target : SimpleTarget) (cap : ℕ),
      (smallGroupSimpleQuotientsP q gGens target cap fuel).cost O ≤
        (fuel + 1) * K * (max q cap + target.qDeg + gGens.length + 2) ^ K :=
  smallGroupSimpleQuotientsP_step_cost_poly hO

end SmallCost

end GaloisGroups.E2E.Primitive.SimpleQuotients

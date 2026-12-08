import Mathlib
import GaloisGroups.E2E.Primitive.WreathLift.SubgroupInvFoldBase

/-!
# Case 3 Intransitive Fold Specification (`SubgroupInvFold`)

Proves correctness, circuit-size, constant-bitwidth, and complexity bounds for
`intransFoldAuxP` (`intransFoldAuxP_spec_and_cost`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Polynomial Finset BigOperators MulAction SimpleQuotients
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ## `intransFoldAuxP` specification and cost -/

section IntransFold

theorem fold_orbit_agree {n : ℕ} {G M U : Subgroup (Perm (Fin n))}
    {oPts : List (Fin n)} (hMG : M ≤ G) (hUG : U ≤ G)
    (hG_orb : ∀ g ∈ G, ∀ x ∈ oPts, g x ∈ oPts)
    (hM_le : M ≤ U ⊔ (M ⊓ fixKer (.star oPts))) :
    ∀ m ∈ M, ∃ u ∈ U, ∀ x ∈ oPts, m x = u x := by
  let H : Subgroup (Perm (Fin n)) :=
    { carrier := { m | m ∈ G ∧ ∃ u ∈ U, ∀ x ∈ oPts, m x = u x }
      one_mem' := ⟨G.one_mem, 1, U.one_mem, fun _ _ => rfl⟩
      mul_mem' := fun {a b} ha hb => by
        obtain ⟨u₁, hu₁, h1⟩ := ha.2; obtain ⟨u₂, hu₂, h2⟩ := hb.2
        refine ⟨G.mul_mem ha.1 hb.1, u₁ * u₂, U.mul_mem hu₁ hu₂, fun x hx => ?_⟩
        change a (b x) = u₁ (u₂ x); rw [h2 x hx, h1 (u₂ x) (hG_orb u₂ (hUG hu₂) x hx)]
      inv_mem' := fun {a} ha => by
        obtain ⟨u, hu, h1⟩ := ha.2
        refine ⟨G.inv_mem ha.1, u⁻¹, U.inv_mem hu, fun x hx => ?_⟩
        have hy : u⁻¹ x ∈ oPts := hG_orb u⁻¹ (G.inv_mem (hUG hu)) x hx
        have hmy := h1 (u⁻¹ x) hy
        rw [show u (u⁻¹ x) = x by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]] at hmy
        calc (a⁻¹ : Perm (Fin n)) x = (a⁻¹ : Perm (Fin n)) (a (u⁻¹ x)) := congrArg (a⁻¹ : Perm (Fin n)) hmy.symm
          _ = u⁻¹ x := by rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply] }
  have hsup : U ⊔ (M ⊓ fixKer (.star oPts)) ≤ H := sup_le
    (fun u hu => ⟨hUG hu, u, hu, fun _ _ => rfl⟩)
    (fun k hk => ⟨hMG hk.1, 1, U.one_mem, fun x hx => by
      have hh := hk.2 x; rw [RootTree.leaves_star] at hh; exact hh hx⟩)
  exact fun m hm => (hsup (hM_le hm)).2

theorem fold_homPreimage_iff {n : ℕ} {M U tildeU : Subgroup (Perm (Fin n))}
    {oPts : List (Fin n)} (hoPts_nd : oPts.Nodup) (hUM : U ≤ M)
    (htilde_eq : tildeU = U ⊔ (M ⊓ fixKer (.star oPts)))
    (hM_orb : ∀ m ∈ M, ∀ x ∈ oPts, m x ∈ oPts)
    {tildeUGens : List (Perm (Fin n))} (htilde_gen : genGroup tildeUGens = tildeU) :
    (∀ m₁ ∈ M, ∀ m₂ ∈ M, restrictPerm oPts (m₁ * m₂) = restrictPerm oPts m₁ * restrictPerm oPts m₂) ∧
    (∀ m ∈ M, restrictPerm oPts m ∈ genGroup (tildeUGens.map (restrictPerm oPts)) ↔ m ∈ tildeU) := by
  let φ := restrictPermHom oPts hoPts_nd M hM_orb
  have hφ : ∀ m₁ ∈ M, ∀ m₂ ∈ M, restrictPerm oPts (m₁ * m₂) = restrictPerm oPts m₁ * restrictPerm oPts m₂ :=
    fun m₁ h1 m₂ h2 => map_mul φ ⟨m₁, h1⟩ ⟨m₂, h2⟩
  have hImg : genGroup (tildeUGens.map (restrictPerm oPts)) = (tildeU.subgroupOf M).map φ := by
    refine le_antisymm ?_ ?_
    · rw [genGroup, Subgroup.closure_le]
      rintro p hp; change p ∈ tildeUGens.map (restrictPerm oPts) at hp
      rcases List.mem_map.1 hp with ⟨t, ht, rfl⟩
      have ht' : t ∈ tildeU := htilde_gen ▸ mem_genGroup_of_mem ht
      have htM : t ∈ M := by rw [htilde_eq] at ht'; exact (sup_le hUM inf_le_left) ht'
      exact ⟨⟨t, htM⟩, ht', rfl⟩
    · rw [Subgroup.map_le_iff_le_comap]
      rintro ⟨t, htM⟩ ht
      let H : Subgroup (Perm (Fin n)) :=
        { carrier := { x | ∃ hx : x ∈ M, restrictPerm oPts x ∈ genGroup (tildeUGens.map (restrictPerm oPts)) }
          one_mem' := ⟨M.one_mem, by rw [show restrictPerm oPts 1 = φ 1 from rfl, map_one]; exact Subgroup.one_mem _⟩
          mul_mem' := fun ha hb => ⟨M.mul_mem ha.1 hb.1, by
            rw [hφ _ ha.1 _ hb.1]; exact Subgroup.mul_mem _ ha.2 hb.2⟩
          inv_mem' := fun ha => ⟨M.inv_mem ha.1, by
            rw [show restrictPerm oPts _⁻¹ = φ (⟨_, ha.1⟩⁻¹) from rfl, map_inv]
            exact Subgroup.inv_mem _ ha.2⟩ }
      have hle : tildeU ≤ H := by
        rw [← htilde_gen, genGroup, Subgroup.closure_le]
        intro x hx; change x ∈ tildeUGens at hx
        have hx' : x ∈ tildeU := htilde_gen ▸ mem_genGroup_of_mem hx
        have hxM : x ∈ M := by rw [htilde_eq] at hx'; exact (sup_le hUM inf_le_left) hx'
        exact ⟨hxM, mem_genGroup_of_mem (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
      exact (hle ht).2
  refine ⟨hφ, fun m hm => ?_⟩
  rw [hImg]
  constructor
  · rintro ⟨⟨t, htM⟩, ht, htm⟩
    have ht_inv_m : t⁻¹ * m ∈ M ⊓ fixKer (.star oPts) := by
      refine ⟨M.mul_mem (M.inv_mem htM) hm, fun x hx => ?_⟩
      rw [RootTree.leaves_star] at hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      have hinv_t : ∀ y ∈ oPts, t y ∈ oPts ∧ t⁻¹ y ∈ oPts := fun y hy =>
        ⟨hM_orb t htM y hy, hM_orb t⁻¹ (M.inv_mem htM) y hy⟩
      have hinv_m : ∀ y ∈ oPts, m y ∈ oPts ∧ m⁻¹ y ∈ oPts := fun y hy =>
        ⟨hM_orb m hm y hy, hM_orb m⁻¹ (M.inv_mem hm) y hy⟩
      have h1 := restrictPerm_apply hoPts_nd hinv_t ⟨i, hi⟩
      have h2 := restrictPerm_apply hoPts_nd hinv_m ⟨i, hi⟩
      have h3 : (restrictPerm oPts t) ⟨i, hi⟩ = (restrictPerm oPts m) ⟨i, hi⟩ :=
        congrFun (congrArg DFunLike.coe htm) ⟨i, hi⟩
      have heq : t oPts[i] = m oPts[i] :=
        (h1.symm.trans (congrArg (fun j : Fin oPts.length => oPts[j]) h3)).trans h2
      change t⁻¹ (m oPts[i]) = oPts[i]
      rw [← heq, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    have hmul : t * (t⁻¹ * m) = m := by group
    have ht' : t ∈ tildeU := ht
    rw [htilde_eq] at ht' ⊢
    rw [← hmul]
    exact Subgroup.mul_mem _ ht' (Subgroup.mem_sup_right ht_inv_m)
  · intro hm'; exact ⟨⟨m, hm⟩, hm', rfl⟩

/-- `intransFoldAuxP` loop invariant for `seen ++ osRest = orbs`. -/
def FoldLoopInv (f : ℤ[X]) (ℓ : Labelling f) (M_amb : ℕ)
    (gReds uReds : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
    (seen : List (List (Fin pts.length)))
    (mReds ts_GM : List (Perm (Fin f.natDegree))) (zOpt : Option (SLP f.natDegree)) : Prop :=
  mReds.length ≤ f.natDegree * f.natDegree ∧
  genGroup uReds ≤ genGroup mReds ∧
  genGroup mReds ≤ genGroup gReds ∧
  IsLeftTransversal (genGroup gReds) (genGroup mReds) ts_GM ∧
  ts_GM.head? = some 1 ∧
  (∀ o ∈ seen, 2 ≤ o.length → ∀ m ∈ genGroup mReds, ∃ u ∈ genGroup uReds,
    ∀ x ∈ (o.map fun i : Fin pts.length => pts[i]), m x = u x) ∧
  match zOpt with
  | none => genGroup mReds = genGroup gReds
  | some z₁ =>
    2 ≤ (genGroup mReds).relIndex (genGroup gReds) ∧
    z₁.WellFormed ∧ z₁.VarsIn pts ∧
    z₁.ConstBitsLe (10 * f.natDegree + 4 * Nat.size (M_amb + 2) + 20) ∧
    z₁.gates.length + 3 ≤
      400 * (genGroup mReds).relIndex (genGroup gReds) * 16 ^ (pts.length - 1) * (f.natDegree + 2) ∧
    z₁.deg ≤
      400 * (genGroup mReds).relIndex (genGroup gReds) * 16 ^ (pts.length - 1) * (f.natDegree + 2) ∧
    (∀ g ∈ genGroup gReds, slpVal ℓ (z₁.relabel g) = slpVal ℓ z₁ ↔ g ∈ genGroup mReds)

private lemma fold_comb_gates_le {g₁ g₂ a b c S₁ S₂ : ℕ}
    (hsum : a + b ≤ c) (h1 : g₁ + 3 ≤ 400 * a * S₁ * S₂) (h2 : g₂ + 3 ≤ 400 * b * S₁ * S₂) :
    (g₁ + g₂ + 3) + 3 ≤ 400 * c * S₁ * S₂ := by
  calc (g₁ + g₂ + 3) + 3 = (g₁ + 3) + (g₂ + 3) := by ring
    _ ≤ 400 * a * S₁ * S₂ + 400 * b * S₁ * S₂ := Nat.add_le_add h1 h2
    _ = 400 * (a + b) * S₁ * S₂ := by ring
    _ ≤ 400 * c * S₁ * S₂ := by gcongr

private lemma fold_comb_deg_le {d₁ d₂ a b c S₁ S₂ : ℕ} (hS₁ : 1 ≤ S₁) (hS₂ : 1 ≤ S₂)
    (hmax : max a b + 1 ≤ c) (h1 : d₁ ≤ 400 * a * S₁ * S₂) (h2 : d₂ ≤ 400 * b * S₁ * S₂) :
    max d₁ d₂ + 2 ≤ 400 * c * S₁ * S₂ := by
  have h1m : max d₁ d₂ ≤ 400 * max a b * S₁ * S₂ := by
    rw [Nat.max_le]
    exact ⟨h1.trans (by gcongr; exact le_max_left _ _), h2.trans (by gcongr; exact le_max_right _ _)⟩
  have h2S : 2 ≤ 400 * 1 * S₁ * S₂ := by nlinarith
  calc max d₁ d₂ + 2 ≤ 400 * max a b * S₁ * S₂ + 400 * 1 * S₁ * S₂ := Nat.add_le_add h1m h2S
    _ = 400 * (max a b + 1) * S₁ * S₂ := by ring
    _ ≤ 400 * c * S₁ * S₂ := by gcongr

private lemma fold_add_le_mul {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) : a + b ≤ a * b := by
  nlinarith

private lemma fold_sims_arg_le {n u k X₀ : ℕ} (hX1 : 1 ≤ X₀) (h4 : 4 ≤ X₀ ^ 2)
    (hn2 : n + 2 ≤ X₀) (hu : u ≤ X₀ ^ 2) (hk : k ≤ X₀ ^ 2) :
    n + (u + k) + 2 ≤ X₀ ^ 4 := by
  have hsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  calc n + (u + k) + 2 ≤ 3 * X₀ ^ 2 := by omega
    _ ≤ 4 * X₀ ^ 2 := by omega
    _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4
    _ = X₀ ^ 4 := by ring

private lemma fold_hom_arg_le {n o m t X₀ : ℕ} (hX1 : 1 ≤ X₀) (h4 : 4 ≤ X₀ ^ 2)
    (hn2 : n + 2 ≤ X₀) (ho : o ≤ X₀) (hm : m ≤ X₀ ^ 2) (ht : t ≤ X₀ ^ 2) :
    n + o + m + t + 2 ≤ X₀ ^ 4 := by
  have hsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
  calc n + o + m + t + 2 ≤ 4 * X₀ ^ 2 := by omega
    _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4
    _ = X₀ ^ 4 := by ring

private lemma fold_comb_arg_le {M r X₀ s₁ s₂ d₁ d₂ ts infa : ℕ}
    (hX : M + infa + 2 = X₀) (hX1 : 1 ≤ X₀) (h16 : 1 ≤ 16 ^ r)
    (hs₁ : s₁ ≤ 16 ^ r * (8400 * X₀ ^ 3)) (hs₂ : s₂ ≤ 16 ^ r * (8400 * X₀ ^ 3))
    (hd₁ : d₁ ≤ 16 ^ r * (400 * X₀ ^ 2)) (hd₂ : d₂ ≤ 16 ^ r * (400 * X₀ ^ 2))
    (hts : ts ≤ X₀) :
    M + s₁ + s₂ + d₁ + d₂ + ts + infa + 2 ≤ 16 ^ r * (20000 * X₀ ^ 3) := by
  have hX_3 : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by omega)
  have hd1' : d₁ ≤ 16 ^ r * (400 * X₀ ^ 3) :=
    hd₁.trans (by gcongr; omega)
  have hd2' : d₂ ≤ 16 ^ r * (400 * X₀ ^ 3) :=
    hd₂.trans (by gcongr; omega)
  calc M + s₁ + s₂ + d₁ + d₂ + ts + infa + 2 = X₀ + s₁ + s₂ + d₁ + d₂ + ts := by omega
    _ ≤ 16 ^ r * X₀ ^ 3 + 16 ^ r * (8400 * X₀ ^ 3) + 16 ^ r * (8400 * X₀ ^ 3) +
          16 ^ r * (400 * X₀ ^ 3) + 16 ^ r * (400 * X₀ ^ 3) + 16 ^ r * X₀ ^ 3 := by
        gcongr
        · exact hX_3.trans (Nat.le_mul_of_pos_left _ h16)
        · exact hts.trans (hX_3.trans (Nat.le_mul_of_pos_left _ h16))
    _ ≤ 16 ^ r * (20000 * X₀ ^ 3) := by
        rw [show 16 ^ r * X₀ ^ 3 + 16 ^ r * (8400 * X₀ ^ 3) + 16 ^ r * (8400 * X₀ ^ 3) +
          16 ^ r * (400 * X₀ ^ 3) + 16 ^ r * (400 * X₀ ^ 3) + 16 ^ r * X₀ ^ 3 =
          16 ^ r * (17602 * X₀ ^ 3) by ring]
        gcongr; norm_num

private lemma fold_false_comb_cost {x1 x2 x3 x4 x5 x6 x7 l rec_cur loc_rem rec_rem
    loc_nxt rec_nxt ploc prec cloc crec : ℕ}
    (hx : x1 + x2 + x3 + x5 + x6 ≤ l) (hl : l ≤ cloc * ploc)
    (hx4 : x4 ≤ crec * rec_cur * prec)
    (hx7 : x7 ≤ cloc * loc_rem * ploc + crec * rec_rem * prec)
    (hloc : 1 + loc_rem ≤ loc_nxt) (hrec : rec_cur + rec_rem ≤ rec_nxt) :
    x1 + (x2 + (x3 + (x4 + (x5 + (x6 + x7))))) ≤
      cloc * loc_nxt * ploc + crec * rec_nxt * prec := by
  have h1 : x1 + (x2 + (x3 + (x4 + (x5 + (x6 + x7))))) ≤
      cloc * (1 + loc_rem) * ploc + crec * (rec_cur + rec_rem) * prec := by
    have heq : x1 + (x2 + (x3 + (x4 + (x5 + (x6 + x7))))) = (x1 + x2 + x3 + x5 + x6) + x4 + x7 := by ring
    rw [heq]
    have hl' : x1 + x2 + x3 + x5 + x6 ≤ cloc * ploc := hx.trans hl
    have hsum := Nat.add_le_add (Nat.add_le_add hl' hx4) hx7
    exact hsum.trans_eq (by ring)
  exact h1.trans (Nat.add_le_add
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hloc))
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrec)))

private lemma fold_nil_spec_and_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) :
    ∃ C_end E_end F_end : ℕ,
      ∀ (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
        (gReds uReds : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
        (orbs : List (List (Fin pts.length)))
        (mReds ts_GM : List (Perm (Fin f.natDegree))) (zOpt : Option (SLP f.natDegree)),
        GoodInput f a ℓ → 0 < f.natDegree →
        NormalSubInvInput f ℓ M_amb gReds uReds pts →
        gReds.length ≤ f.natDegree * f.natDegree →
        uReds.length ≤ f.natDegree * f.natDegree →
        orbs ≠ [] →
        (∀ o ∈ orbs, o ≠ [] ∧ o.Nodup ∧ (∀ g ∈ genGroup gReds, ∀ i ∈ o, restrictPerm pts g i ∈ o)) →
        (∀ x : Fin pts.length, ∃ o ∈ orbs, x ∈ o) →
        FoldLoopInv f ℓ M_amb gReds uReds pts orbs mReds ts_GM zOpt →
        NormalSubInvOut f ℓ M_amb gReds uReds pts
          ((intransFoldAuxP f a M_amb (fun _ _ _ => pure ⟨[.const 0]⟩)
            gReds uReds pts mReds ts_GM zOpt []).run O) ∧
        (intransFoldAuxP f a M_amb (fun _ _ _ => pure ⟨[.const 0]⟩)
            gReds uReds pts mReds ts_GM zOpt []).cost O ≤
          C_end * 2 ^ (E_end * pts.length) * (M_amb + inSize f a + 2) ^ F_end := by
  obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨Ksq, hKsq⟩ := cost_solvableQuotInvP hO hA hPS
  obtain ⟨Kcomb, hKcomb⟩ := cost_combineTopInvP_le hO hA
  let C : ℕ := Ksub + Ksq + Kcomb + 4
  let E : ℕ := max Ksq (4 * Kcomb)
  let F : ℕ := max (4 * Ksub) (max (4 * Ksq) (18 * Kcomb))
  refine ⟨C, E, F, fun f a ℓ M_amb gReds uReds pts orbs mReds ts_GM zOpt
      hg hn hIn hglen hulen horbs_ne horbs_nd hcov hLoop => ?_⟩
  let n := f.natDegree
  let r := pts.length
  set X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_X : n ≤ X₀ := (natDegree_le_inSize f a).trans (by omega)
  have hsq_n : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
  have hG_pts : ∀ g ∈ genGroup gReds, ∀ x ∈ pts, g x ∈ pts := hIn.2.2.2.2.2.2.1
  have hUM : genGroup uReds ≤ genGroup mReds := hLoop.2.1
  have hMG : genGroup mReds ≤ genGroup gReds := hLoop.2.2.1
  have hUG : genGroup uReds ≤ genGroup gReds := hIn.2.2.2.1
  have hAG : genGroup gReds ≤ GalLab f ℓ := hIn.2.2.1
  have hU_idx : (genGroup uReds).relIndex (GalLab f ℓ) ≤ M_amb := normalSubInvInput_u_relIndex_gal hIn
  have hU_G_idx : (genGroup uReds).relIndex (genGroup gReds) ≤ M_amb := normalSubInvInput_u_relIndex_g hIn
  have hM_G_idx : (genGroup mReds).relIndex (genGroup gReds) ≤ M_amb := by
    have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) (genGroup mReds) (genGroup gReds) hUM hMG
    have h1 : (genGroup mReds).relIndex (genGroup gReds) ≤ (genGroup uReds).relIndex (genGroup gReds) := by
      rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) (genGroup mReds))
    exact h1.trans hU_G_idx
  have h1_Mamb : 1 ≤ M_amb := (relIndex_pos' (genGroup uReds) (genGroup gReds)).trans_le hU_G_idx
  have hcb_M : bitLen ((1 + M_amb : ℕ) : ℤ) ≤ 10 * n + 4 * Nat.size (M_amb + 2) + 20 :=
    bitLen_constBound_of_add_one le_rfl
  have hc_sub : (isSubgroupGenP n mReds uReds).cost O ≤ Ksub * X₀ ^ (4 * Ksub) := by
    refine (hKsub n mReds uReds).trans (Nat.mul_le_mul_left Ksub ?_)
    have h4 := four_terms_sq_le_pow4 hX2 (hLoop.1.trans hsq_n) (hulen.trans hsq_n)
    have harg : n + mReds.length + uReds.length + 2 ≤ X₀ ^ 4 := by
      have : n + 2 ≤ X₀ := by dsimp only [X₀]; exact Nat.add_le_add_right (natDegree_le_inSize f a) 2 |>.trans (by omega)
      omega
    exact (Nat.pow_le_pow_left harg Ksub).trans (by rw [← pow_mul])
  simp only [intransFoldAuxP, Prog.run_bind, Prog.cost_bind]
  cases hbEq : (isSubgroupGenP n mReds uReds).run O with
  | true =>
    have hMU : genGroup mReds ≤ genGroup uReds := (isSubgroupGenP_spec O n mReds uReds).1 hbEq
    have hEqUM : genGroup uReds = genGroup mReds := le_antisymm hUM hMU
    simp only [↓reduceIte, Prog.run_pure', Prog.cost_pure', add_zero]
    constructor
    · cases zOpt with
      | none =>
        have hEqMG : genGroup mReds = genGroup gReds := hLoop.2.2.2.2.2.2
        exact constZeroSLP_spec (hEqUM.trans hEqMG)
      | some z₁ =>
        simp only [Option.getD_some]
        obtain ⟨_, hzW, hzV, hzCB, hzG, hzD, hzStab⟩ := hLoop.2.2.2.2.2.2
        have h16 : 16 ^ (pts.length - 1) ≤ 16 ^ pts.length :=
          Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.sub_le _ 1)
        refine ⟨hzW, hzV, hzCB, ?_, ?_, ?_⟩
        · rw [hEqUM]; exact hzG.trans (by gcongr)
        · rw [hEqUM]; exact hzD.trans (by gcongr)
        · intro g hg; rw [hzStab g hg, ← hEqUM]
    · have hp1 : 1 ≤ 2 ^ (E * r) := Nat.one_le_two_pow
      calc (isSubgroupGenP n mReds uReds).cost O ≤ Ksub * X₀ ^ (4 * Ksub) := hc_sub
        _ ≤ Ksub * X₀ ^ F := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (by dsimp only [F]; omega))
        _ ≤ C * 1 * X₀ ^ F := Nat.mul_le_mul_right _ (by dsimp only [C]; omega)
        _ ≤ C * 2 ^ (E * r) * X₀ ^ F := by gcongr
  | false =>
    have hUM_ne : genGroup uReds ≠ genGroup mReds := by
      intro heq
      have hT := (isSubgroupGenP_spec O n mReds uReds).2 (by rw [heq])
      rw [hbEq] at hT; exact Bool.false_ne_true hT
    have h2_UM : 2 ≤ (genGroup uReds).relIndex (genGroup mReds) := two_le_relIndex_of_lt hUM hUM_ne
    have hUNorm : ∀ g ∈ genGroup gReds, ∀ u ∈ genGroup uReds, g * u * g⁻¹ ∈ genGroup uReds :=
      hIn.2.2.2.2.2.1
    have hNormM : ((genGroup uReds).subgroupOf (genGroup mReds)).Normal :=
      ⟨fun u hu m => by
        change m.1 * u.1 * m.1⁻¹ ∈ genGroup uReds
        exact hUNorm m.1 (hMG m.2) u.1 hu⟩
    have hSolv : ∃ k : ℕ,
        Subgroup.derivedSeries (genGroup mReds ⧸ (genGroup uReds).subgroupOf (genGroup mReds)) k = ⊥ :=
      case3_solvable_of_orbits hIn.1 hIn.2.1 hUM hMG hUNorm hIn.2.2.2.2.2.2.2
        horbs_ne horbs_nd hcov hG_pts hLoop.2.2.2.2.2.1
    have hM_pts : ∀ m ∈ genGroup mReds, ∀ x ∈ pts, m x ∈ pts := fun m hm => hG_pts m (hMG hm)
    have hfix_M : genGroup mReds ⊓ fixKer (.star pts) ≤ genGroup uReds :=
      (inf_le_inf_right _ hMG).trans hIn.2.2.2.2.2.2.2
    have hMA_gal : genGroup mReds ≤ GalLab f ℓ := hMG.trans hAG
    have hz₂_spec := solvableQuotInvP_spec hO hPS hg hn hIn.1 hIn.2.1 hMA_gal hUM hUM_ne hNormM
      hSolv hM_pts hfix_M hU_idx
    set z₂ := (solvableQuotInvP f a M_amb mReds uReds pts).run O
    have hz₂_cb : z₂.ConstBitsLe (10 * n + 4 * Nat.size (M_amb + 2) + 20) :=
      SLP.constBitsLe_mono (by omega) hz₂_spec.2.2.2.2.1
    have hc_sq : (solvableQuotInvP f a M_amb mReds uReds pts).cost O ≤
        Ksq * 2 ^ (Ksq * r) * X₀ ^ (4 * Ksq) := by
      have h0 := hKsq f a ℓ M_amb mReds uReds pts hg hn hIn.1 hIn.2.1 hMA_gal hUM hUM_ne
        hNormM hSolv hM_pts hfix_M hU_idx
      have h4 := four_terms_sq_le_pow4 hX2 (hLoop.1.trans hsq_n) (hulen.trans hsq_n)
      have hlin : M_amb + mReds.length + uReds.length + inSize f a + 2 ≤ X₀ ^ 4 := by
        have : M_amb + inSize f a + 2 = X₀ := rfl
        omega
      have harg : (M_amb + mReds.length + uReds.length + inSize f a + 2) ^ Ksq ≤ X₀ ^ (4 * Ksq) :=
        (Nat.pow_le_pow_left hlin Ksq).trans (by rw [← pow_mul])
      calc (solvableQuotInvP f a M_amb mReds uReds pts).cost O
          ≤ 2 ^ (Ksq * r) * (Ksq * (M_amb + mReds.length + uReds.length + inSize f a + 2) ^ Ksq) := h0
        _ ≤ 2 ^ (Ksq * r) * (Ksq * X₀ ^ (4 * Ksq)) := by gcongr
        _ = Ksq * 2 ^ (Ksq * r) * X₀ ^ (4 * Ksq) := by ring
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases zOpt with
    | none =>
      have hMG_eq : genGroup mReds = genGroup gReds := hLoop.2.2.2.2.2.2
      simp only [Prog.run_bind, Prog.cost_bind, Prog.run_pure', Prog.cost_pure', add_zero]
      constructor
      · have h2_UG : 2 ≤ (genGroup uReds).relIndex (genGroup gReds) := by rw [← hMG_eq]; exact h2_UM
        have h16_pos : 1 ≤ 16 ^ r := Nat.one_le_pow _ 16 (by decide)
        refine ⟨hz₂_spec.1, hz₂_spec.2.1, hz₂_cb, ?_, ?_, ?_⟩
        · have h400 : 200 * 16 ^ r + 3 ≤ 400 * 16 ^ r := by omega
          have hmult : 400 * 16 ^ r ≤ 400 * (genGroup uReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) := by
            calc 400 * 16 ^ r = 400 * 1 * 16 ^ r * 1 := by ring
              _ ≤ 400 * (genGroup uReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) := by
                gcongr; omega; omega
          exact (Nat.add_le_add_right hz₂_spec.2.2.1 3).trans (h400.trans hmult)
        · have hle : 200 * 16 ^ r ≤ 400 * (genGroup uReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) := by
            calc 200 * 16 ^ r ≤ 400 * 1 * 16 ^ r * 1 := by nlinarith
              _ ≤ 400 * (genGroup uReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) := by
                gcongr; omega; omega
          exact hz₂_spec.2.2.2.1.trans hle
        · intro g hg; exact hz₂_spec.2.2.2.2.2 g (hMG_eq ▸ hg)
      · have hp1 : 1 ≤ 2 ^ (E * r) := Nat.one_le_two_pow
        have hE_sq : 2 ^ (Ksq * r) ≤ 2 ^ (E * r) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right r (by dsimp only [E]; omega))
        have hF1 : X₀ ^ (4 * Ksub) ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 (by dsimp only [F]; omega)
        have hF2 : X₀ ^ (4 * Ksq) ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 (by dsimp only [F]; omega)
        set P := 2 ^ (E * r) * X₀ ^ F
        calc (isSubgroupGenP n mReds uReds).cost O +
              (solvableQuotInvP f a M_amb mReds uReds pts).cost O
            ≤ Ksub * X₀ ^ (4 * Ksub) + Ksq * 2 ^ (Ksq * r) * X₀ ^ (4 * Ksq) := Nat.add_le_add hc_sub hc_sq
          _ ≤ Ksub * P + Ksq * P := by
            refine Nat.add_le_add ?_ ?_
            · calc Ksub * X₀ ^ (4 * Ksub) ≤ Ksub * X₀ ^ F := Nat.mul_le_mul_left Ksub hF1
                _ = Ksub * (1 * X₀ ^ F) := by ring
                _ ≤ Ksub * (2 ^ (E * r) * X₀ ^ F) := by gcongr
                _ = Ksub * P := rfl
            · calc Ksq * 2 ^ (Ksq * r) * X₀ ^ (4 * Ksq) ≤ Ksq * 2 ^ (E * r) * X₀ ^ F := by gcongr
                _ = Ksq * P := by ring
          _ = (Ksub + Ksq) * P := by ring
          _ ≤ C * P := Nat.mul_le_mul_right P (by dsimp only [C]; omega)
          _ = C * 2 ^ (E * r) * X₀ ^ F := by ring
    | some z₁ =>
      obtain ⟨h2_MG, hz₁W, hz₁V, hz₁CB, hz₁G, hz₁D, hz₁Stab⟩ := hLoop.2.2.2.2.2.2
      have hcomb_spec := combineTopInvP_spec hO hg hAG hMG hUM hU_idx hz₁W hz₂_spec.1 hz₁V hz₂_spec.2.1
        hz₁CB hz₂_cb hcb_M hz₁Stab hz₂_spec.2.2.2.2.2
      set zC := (combineTopInvP f a M_amb gReds uReds z₁ z₂).run O
      have h16_mono : 16 ^ (r - 1) ≤ 16 ^ r := Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.sub_le _ 1)
      have hz₁_sd := slp_size_deg_le_of_out (a := a) (r := r) hM_G_idx hz₁CB
        (hz₁G.trans (by gcongr)) (hz₁D.trans (by gcongr))
      have hz₂_g400 : z₂.gates.length + 3 ≤ 400 * 1 * 16 ^ r * (n + 2) := by
        calc z₂.gates.length + 3 ≤ 200 * 16 ^ r + 3 := Nat.add_le_add_right hz₂_spec.2.2.1 3
          _ ≤ 400 * 16 ^ r := by have : 1 ≤ 16 ^ r := Nat.one_le_pow _ 16 (by decide); omega
          _ = 400 * 1 * 16 ^ r * 1 := by ring
          _ ≤ 400 * 1 * 16 ^ r * (n + 2) := by gcongr; omega
      have hz₂_d400 : z₂.deg ≤ 400 * 1 * 16 ^ r * (n + 2) := by
        calc z₂.deg ≤ 200 * 16 ^ r := hz₂_spec.2.2.2.1
          _ ≤ 400 * 1 * 16 ^ r * 1 := by ring_nf; omega
          _ ≤ 400 * 1 * 16 ^ r * (n + 2) := by gcongr; omega
      have hz₂_sd := slp_size_deg_le_of_out (a := a) (r := r) h1_Mamb hz₂_cb hz₂_g400 hz₂_d400
      have hc_comb : (combineTopInvP f a M_amb gReds uReds z₁ z₂).cost O ≤
          Kcomb * 2 ^ ((4 * Kcomb) * r) * X₀ ^ (18 * Kcomb) := by
        have h0 := hKcomb f a M_amb gReds uReds z₁ z₂ hz₁W hz₂_spec.1 hU_G_idx hUG
        have h16p : 1 ≤ 16 ^ r := Nat.one_le_pow _ 16 (by decide)
        have harg : M_amb + gReds.length + uReds.length + z₁.size + z₂.size + z₁.deg + z₂.deg +
            inSize f a + 2 ≤ 16 ^ r * (20000 * X₀ ^ 3) := by
          have hX_3 : X₀ ≤ X₀ ^ 3 := le_self_pow₀ hX1 (by omega)
          have hg3 : gReds.length ≤ X₀ ^ 3 := (hglen.trans hsq_n).trans (by gcongr; omega)
          have hu3 : uReds.length ≤ X₀ ^ 3 := (hulen.trans hsq_n).trans (by gcongr; omega)
          have hd1 : z₁.deg ≤ 16 ^ r * (400 * X₀ ^ 3) := hz₁_sd.2.trans (by gcongr; omega)
          have hd2 : z₂.deg ≤ 16 ^ r * (400 * X₀ ^ 3) := hz₂_sd.2.trans (by gcongr; omega)
          calc M_amb + gReds.length + uReds.length + z₁.size + z₂.size + z₁.deg + z₂.deg +
                inSize f a + 2
              = X₀ + gReds.length + uReds.length + z₁.size + z₂.size + z₁.deg + z₂.deg := by
                dsimp only [X₀]; omega
            _ ≤ 16 ^ r * X₀ ^ 3 + 16 ^ r * X₀ ^ 3 + 16 ^ r * X₀ ^ 3 +
                  16 ^ r * (8400 * X₀ ^ 3) + 16 ^ r * (8400 * X₀ ^ 3) +
                  16 ^ r * (400 * X₀ ^ 3) + 16 ^ r * (400 * X₀ ^ 3) := by
                gcongr
                · exact hX_3.trans (Nat.le_mul_of_pos_left _ h16p)
                · exact hg3.trans (Nat.le_mul_of_pos_left _ h16p)
                · exact hu3.trans (Nat.le_mul_of_pos_left _ h16p)
                · exact hz₁_sd.1
                · exact hz₂_sd.1
            _ ≤ 16 ^ r * (20000 * X₀ ^ 3) := by
                rw [show 16 ^ r * X₀ ^ 3 + 16 ^ r * X₀ ^ 3 + 16 ^ r * X₀ ^ 3 +
                  16 ^ r * (8400 * X₀ ^ 3) + 16 ^ r * (8400 * X₀ ^ 3) +
                  16 ^ r * (400 * X₀ ^ 3) + 16 ^ r * (400 * X₀ ^ 3) =
                  16 ^ r * (17603 * X₀ ^ 3) by ring]
                gcongr; norm_num
        calc (combineTopInvP f a M_amb gReds uReds z₁ z₂).cost O
            ≤ Kcomb * (M_amb + gReds.length + uReds.length + z₁.size + z₂.size + z₁.deg + z₂.deg +
                inSize f a + 2) ^ Kcomb := h0
          _ ≤ Kcomb * (2 ^ ((4 * Kcomb) * r) * X₀ ^ (18 * Kcomb)) :=
              Nat.mul_le_mul_left Kcomb (scale_16r_x3_pow_le hX2 harg)
          _ = Kcomb * 2 ^ ((4 * Kcomb) * r) * X₀ ^ (18 * Kcomb) := by ring
      have hmul_idx : (genGroup uReds).relIndex (genGroup mReds) *
          (genGroup mReds).relIndex (genGroup gReds) =
          (genGroup uReds).relIndex (genGroup gReds) :=
        Subgroup.relIndex_mul_relIndex _ _ _ hUM hMG
      have hMG_pos : 1 ≤ (genGroup mReds).relIndex (genGroup gReds) := relIndex_pos' _ _
      have hidx_sum : (genGroup mReds).relIndex (genGroup gReds) + 1 ≤
          (genGroup uReds).relIndex (genGroup gReds) := by
        rw [← hmul_idx]; nlinarith
      constructor
      · have hzC_run : Prog.run O (do
            let z₂ ← solvableQuotInvP f a M_amb mReds uReds pts
            let uChain ← stabChainP n uReds
            let x ← cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M_amb
            combineSLPsAddP f a M_amb z₁ z₂ x.2.tail) = zC := by
          dsimp only [zC, combineTopInvP]; simp only [Prog.run_bind]; rfl
        rw [hzC_run]
        refine ⟨hcomb_spec.1, hcomb_spec.2.1, hcomb_spec.2.2.1, ?_, ?_, hcomb_spec.2.2.2.2.2⟩
        · have h16_pos : 1 ≤ 16 ^ r := Nat.one_le_pow _ 16 (by decide)
          have h200_le : 200 * 16 ^ r + 3 ≤ 400 * 16 ^ r * (n + 2) := by
            calc 200 * 16 ^ r + 3 ≤ 400 * 16 ^ r := by omega
              _ = 400 * 16 ^ r * 1 := (mul_one _).symm
              _ ≤ 400 * 16 ^ r * (n + 2) := by gcongr; omega
          calc zC.gates.length + 3
              = (z₁.gates.length + 3) + (z₂.gates.length + 3) := by rw [hcomb_spec.2.2.2.1]; omega
            _ ≤ 400 * (genGroup mReds).relIndex (genGroup gReds) * 16 ^ (r - 1) * (n + 2) +
                  (200 * 16 ^ r + 3) := Nat.add_le_add hz₁G (Nat.add_le_add_right hz₂_spec.2.2.1 3)
            _ ≤ 400 * (genGroup mReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) +
                  400 * 16 ^ r * (n + 2) := Nat.add_le_add (by gcongr) h200_le
            _ = 400 * ((genGroup mReds).relIndex (genGroup gReds) + 1) * 16 ^ r * (n + 2) := by ring
            _ ≤ 400 * (genGroup uReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) := by gcongr
        · have h16_pos : 1 ≤ 16 ^ r := Nat.one_le_pow _ 16 (by decide)
          have h200_le : 200 * 16 ^ r + 2 ≤ 400 * 16 ^ r * (n + 2) := by
            calc 200 * 16 ^ r + 2 ≤ 400 * 16 ^ r := by omega
              _ = 400 * 16 ^ r * 1 := (mul_one _).symm
              _ ≤ 400 * 16 ^ r * (n + 2) := by gcongr; omega
          calc zC.deg
              ≤ max z₁.deg z₂.deg + 2 := hcomb_spec.2.2.2.2.1
            _ ≤ z₁.deg + (z₂.deg + 2) := by omega
            _ ≤ 400 * (genGroup mReds).relIndex (genGroup gReds) * 16 ^ (r - 1) * (n + 2) +
                  (200 * 16 ^ r + 2) := Nat.add_le_add hz₁D (Nat.add_le_add_right hz₂_spec.2.2.2.1 2)
            _ ≤ 400 * (genGroup mReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) +
                  400 * 16 ^ r * (n + 2) := Nat.add_le_add (by gcongr) h200_le
            _ = 400 * ((genGroup mReds).relIndex (genGroup gReds) + 1) * 16 ^ r * (n + 2) := by ring
            _ ≤ 400 * (genGroup uReds).relIndex (genGroup gReds) * 16 ^ r * (n + 2) := by gcongr
      · have hcost_eq : Prog.cost O (do
            let z₂ ← solvableQuotInvP f a M_amb mReds uReds pts
            let uChain ← stabChainP n uReds
            let x ← cosetSubgroupBFSP n gReds (fun g => memChainP uChain g) M_amb
            combineSLPsAddP f a M_amb z₁ z₂ x.2.tail) =
            (solvableQuotInvP f a M_amb mReds uReds pts).cost O +
              (combineTopInvP f a M_amb gReds uReds z₁ z₂).cost O := by
          simp only [Prog.cost_bind, combineTopInvP]; rfl
        rw [hcost_eq]
        have hp1 : 1 ≤ 2 ^ (E * r) := Nat.one_le_two_pow
        have hE1 : 2 ^ (Ksq * r) ≤ 2 ^ (E * r) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right r (by dsimp only [E]; omega))
        have hE2 : 2 ^ ((4 * Kcomb) * r) ≤ 2 ^ (E * r) :=
          Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right r (by dsimp only [E]; omega))
        have hF1 : X₀ ^ (4 * Ksub) ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 (by dsimp only [F]; omega)
        have hF2 : X₀ ^ (4 * Ksq) ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 (by dsimp only [F]; omega)
        have hF3 : X₀ ^ (18 * Kcomb) ≤ X₀ ^ F := Nat.pow_le_pow_right hX1 (by dsimp only [F]; omega)
        set P := 2 ^ (E * r) * X₀ ^ F
        calc (isSubgroupGenP n mReds uReds).cost O +
              ((solvableQuotInvP f a M_amb mReds uReds pts).cost O +
                (combineTopInvP f a M_amb gReds uReds z₁ z₂).cost O)
            ≤ Ksub * X₀ ^ (4 * Ksub) + (Ksq * 2 ^ (Ksq * r) * X₀ ^ (4 * Ksq) +
                Kcomb * 2 ^ ((4 * Kcomb) * r) * X₀ ^ (18 * Kcomb)) :=
              Nat.add_le_add hc_sub (Nat.add_le_add hc_sq hc_comb)
          _ ≤ Ksub * P + (Ksq * P + Kcomb * P) := by
              refine Nat.add_le_add ?_ (Nat.add_le_add ?_ ?_)
              · calc Ksub * X₀ ^ (4 * Ksub) ≤ Ksub * X₀ ^ F := Nat.mul_le_mul_left Ksub hF1
                  _ = Ksub * (1 * X₀ ^ F) := by ring
                  _ ≤ Ksub * (2 ^ (E * r) * X₀ ^ F) := by gcongr
                  _ = Ksub * P := rfl
              · calc Ksq * 2 ^ (Ksq * r) * X₀ ^ (4 * Ksq) ≤ Ksq * 2 ^ (E * r) * X₀ ^ F := by gcongr
                  _ = Ksq * P := by ring
              · calc Kcomb * 2 ^ ((4 * Kcomb) * r) * X₀ ^ (18 * Kcomb) ≤ Kcomb * 2 ^ (E * r) * X₀ ^ F := by gcongr
                  _ = Kcomb * P := by ring
          _ = (Ksub + Ksq + Kcomb) * P := by ring
          _ ≤ C * P := Nat.mul_le_mul_right P (by dsimp only [C]; omega)
          _ = C * 2 ^ (E * r) * X₀ ^ F := by ring

set_option maxHeartbeats 400000 in
theorem intransFoldAuxP_spec_and_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O)
    (hPS : PraegerSaxl1980) :
    ∃ C_loc E_loc F_loc : ℕ,
      ∀ (C_rec E F : ℕ) (f : ℤ[X]) (a : List (ℚ × ℚ)) (ℓ : Labelling f) (M_amb : ℕ)
        (rec : List (Perm (Fin f.natDegree)) → List (Perm (Fin f.natDegree)) →
          List (Fin f.natDegree) → GProg (SLP f.natDegree))
        (gReds uReds : List (Perm (Fin f.natDegree))) (pts : List (Fin f.natDegree))
        (orbs : List (List (Fin pts.length))),
        GoodInput f a ℓ → 0 < f.natDegree →
        NormalSubInvInput f ℓ M_amb gReds uReds pts →
        gReds.length ≤ f.natDegree * f.natDegree →
        uReds.length ≤ f.natDegree * f.natDegree →
        2 ≤ orbs.length →
        (orbs.map List.length).sum = pts.length →
        (∀ o ∈ orbs, o ≠ [] ∧ o.Nodup ∧ (∀ g ∈ genGroup gReds, ∀ i ∈ o, restrictPerm pts g i ∈ o)) →
        (∀ x : Fin pts.length, ∃ o ∈ orbs, x ∈ o) →
        (∀ (g' u' : List (Perm (Fin f.natDegree))) (pts' : List (Fin f.natDegree)),
          pts'.length < pts.length →
          (genGroup u').relIndex (genGroup g') ≤ (genGroup uReds).relIndex (genGroup gReds) →
          NormalSubInvInput f ℓ M_amb g' u' pts' →
          g'.length ≤ f.natDegree * f.natDegree →
          u'.length ≤ f.natDegree * f.natDegree →
          NormalSubInvOut f ℓ M_amb g' u' pts' ((rec g' u' pts').run O) ∧
          (rec g' u' pts').cost O ≤
            C_rec * (genGroup u').relIndex (genGroup g') * 2 ^ (E * pts'.length) *
              (M_amb + inSize f a + 2) ^ F) →
        ∀ (seen osRest : List (List (Fin pts.length)))
          (mReds ts_GM : List (Perm (Fin f.natDegree))) (zOpt : Option (SLP f.natDegree)),
          seen ++ osRest = orbs →
          FoldLoopInv f ℓ M_amb gReds uReds pts seen mReds ts_GM zOpt →
          NormalSubInvOut f ℓ M_amb gReds uReds pts
            ((intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).run O) ∧
          (intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).cost O ≤
            C_loc * ((genGroup uReds).relIndex (genGroup mReds) * osRest.length + 1) *
              2 ^ (E_loc * pts.length) * (M_amb + inSize f a + 2) ^ F_loc +
            C_rec * (2 * (genGroup uReds).relIndex (genGroup mReds) - 1) *
              2 ^ (E * (pts.length - 1)) * (M_amb + inSize f a + 2) ^ F := by
  obtain ⟨C_end, E_end, F_end, hEnd⟩ := fold_nil_spec_and_cost hO hA hPS
  obtain ⟨Kpst, hKpst⟩ := cost_pointStabChainP hO
  obtain ⟨Ksub, hKsub⟩ := cost_isSubgroupGenP hO
  obtain ⟨Kr, hKr⟩ := cost_simsReduceP hO
  obtain ⟨Khom, hKhom⟩ := cost_homPreimageP hO
  obtain ⟨Kca, hKca⟩ := cost_combineSLPsAddP hO hA
  let C_step : ℕ := Kpst + Ksub + Kr + Khom + Kca + 2
  let E_step : ℕ := 4 * Kca
  let F_step : ℕ := max (4 * Kpst) (max (4 * Ksub) (max (4 * Kr) (max (5 * Khom) (18 * Kca))))
  let C_loc : ℕ := max C_end C_step
  let E_loc : ℕ := max E_end E_step
  let F_loc : ℕ := max F_end F_step
  refine ⟨C_loc, E_loc, F_loc, fun C_rec E F f a ℓ M_amb rec gReds uReds pts orbs
      hg hn hIn hglen hulen horbs2 horbs_sum horbs_nd hcov hrec => ?_⟩
  let n := f.natDegree
  let r := pts.length
  set X₀ := M_amb + inSize f a + 2
  have hX1 : 1 ≤ X₀ := by omega
  have hX2 : 2 ≤ X₀ := by omega
  have hn_X : n ≤ X₀ := (natDegree_le_inSize f a).trans (by omega)
  have hsq_n : n * n ≤ X₀ ^ 2 := (Nat.mul_le_mul hn_X hn_X).trans_eq (sq X₀).symm
  have hr_le_n : r ≤ n := by simpa [r, Fintype.card_fin] using hIn.2.1.length_le_card
  have hG_pts : ∀ g ∈ genGroup gReds, ∀ x ∈ pts, g x ∈ pts := hIn.2.2.2.2.2.2.1
  have hAG : genGroup gReds ≤ GalLab f ℓ := hIn.2.2.1
  have hUG : genGroup uReds ≤ genGroup gReds := hIn.2.2.2.1
  have hU_idx : (genGroup uReds).relIndex (GalLab f ℓ) ≤ M_amb := normalSubInvInput_u_relIndex_gal hIn
  have hU_G_idx : (genGroup uReds).relIndex (genGroup gReds) ≤ M_amb := normalSubInvInput_u_relIndex_g hIn
  have hUNorm : ∀ g ∈ genGroup gReds, ∀ u ∈ genGroup uReds, g * u * g⁻¹ ∈ genGroup uReds :=
    hIn.2.2.2.2.2.1
  have hcb_M : bitLen ((1 + M_amb : ℕ) : ℤ) ≤ 10 * n + 4 * Nat.size (M_amb + 2) + 20 :=
    bitLen_constBound_of_add_one le_rfl
  have horbs_ne : orbs ≠ [] := by intro h; simp [h] at horbs2
  have horbs_ne_mem : ∀ y ∈ orbs, y ≠ [] := fun y hy => (horbs_nd y hy).1
  set P_loc := 2 ^ (E_loc * r) * X₀ ^ F_loc
  set P_rec := 2 ^ (E * (r - 1)) * X₀ ^ F
  have h4_X : 4 ≤ X₀ ^ 2 := by
    calc 4 = 2 * 2 := rfl
      _ ≤ X₀ * X₀ := Nat.mul_le_mul hX2 hX2
      _ = X₀ ^ 2 := (sq X₀).symm
  have hn2_X : n + 2 ≤ X₀ := by
    have hn_in : n ≤ inSize f a := natDegree_le_inSize f a
    have hX0 : M_amb + inSize f a + 2 = X₀ := rfl
    omega
  have hM_X : M_amb ≤ X₀ := by
    have hX0 : M_amb + inSize f a + 2 = X₀ := rfl
    omega
  have hlocal_step : Kpst * X₀ ^ (4 * Kpst) + Ksub * X₀ ^ (4 * Ksub) + Kr * X₀ ^ (4 * Kr) +
      Khom * X₀ ^ (5 * Khom) + Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca) ≤
      C_loc * P_loc := by
    have hp1 : 1 ≤ 2 ^ (E_loc * r) := Nat.one_le_two_pow
    have hF1 : X₀ ^ (4 * Kpst) ≤ X₀ ^ F_loc := Nat.pow_le_pow_right hX1 (by dsimp only [F_loc, F_step]; omega)
    have hF2 : X₀ ^ (4 * Ksub) ≤ X₀ ^ F_loc := Nat.pow_le_pow_right hX1 (by dsimp only [F_loc, F_step]; omega)
    have hF3 : X₀ ^ (4 * Kr) ≤ X₀ ^ F_loc := Nat.pow_le_pow_right hX1 (by dsimp only [F_loc, F_step]; omega)
    have hF4 : X₀ ^ (5 * Khom) ≤ X₀ ^ F_loc := Nat.pow_le_pow_right hX1 (by dsimp only [F_loc, F_step]; omega)
    have hF5 : X₀ ^ (18 * Kca) ≤ X₀ ^ F_loc := Nat.pow_le_pow_right hX1 (by dsimp only [F_loc, F_step]; omega)
    have hE5 : 2 ^ ((4 * Kca) * r) ≤ 2 ^ (E_loc * r) :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_right r (by dsimp only [E_loc, E_step]; omega))
    calc Kpst * X₀ ^ (4 * Kpst) + Ksub * X₀ ^ (4 * Ksub) + Kr * X₀ ^ (4 * Kr) +
          Khom * X₀ ^ (5 * Khom) + Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca)
        ≤ Kpst * P_loc + Ksub * P_loc + Kr * P_loc + Khom * P_loc + Kca * P_loc := by
            refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_) ?_
            · calc Kpst * X₀ ^ (4 * Kpst) ≤ Kpst * X₀ ^ F_loc := Nat.mul_le_mul_left _ hF1
                _ = Kpst * (1 * X₀ ^ F_loc) := by ring
                _ ≤ Kpst * P_loc := by dsimp only [P_loc]; gcongr
            · calc Ksub * X₀ ^ (4 * Ksub) ≤ Ksub * X₀ ^ F_loc := Nat.mul_le_mul_left _ hF2
                _ = Ksub * (1 * X₀ ^ F_loc) := by ring
                _ ≤ Ksub * P_loc := by dsimp only [P_loc]; gcongr
            · calc Kr * X₀ ^ (4 * Kr) ≤ Kr * X₀ ^ F_loc := Nat.mul_le_mul_left _ hF3
                _ = Kr * (1 * X₀ ^ F_loc) := by ring
                _ ≤ Kr * P_loc := by dsimp only [P_loc]; gcongr
            · calc Khom * X₀ ^ (5 * Khom) ≤ Khom * X₀ ^ F_loc := Nat.mul_le_mul_left _ hF4
                _ = Khom * (1 * X₀ ^ F_loc) := by ring
                _ ≤ Khom * P_loc := by dsimp only [P_loc]; gcongr
            · calc Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca)
                  ≤ Kca * 2 ^ (E_loc * r) * X₀ ^ F_loc := by gcongr
                _ = Kca * P_loc := by dsimp only [P_loc]; exact mul_assoc _ _ _
      _ = (Kpst + Ksub + Kr + Khom + Kca) * P_loc := by ring
      _ ≤ C_loc * P_loc := Nat.mul_le_mul_right P_loc (by dsimp only [C_loc, C_step]; omega)
  intro seen osRest
  induction osRest generalizing seen with
  | nil =>
    intro mReds ts_GM zOpt hPart hLoop
    simp only [List.append_nil] at hPart
    subst hPart
    have hend := hEnd f a ℓ M_amb gReds uReds pts seen mReds ts_GM zOpt hg hn hIn hglen hulen
      horbs_ne horbs_nd hcov hLoop
    refine ⟨hend.1, hend.2.trans ?_⟩
    simp only [List.length_nil, mul_zero, zero_add, mul_one]
    have hc_le : C_end * 2 ^ (E_end * r) * X₀ ^ F_end ≤ C_loc * P_loc := by
      calc C_end * 2 ^ (E_end * r) * X₀ ^ F_end
          ≤ C_loc * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
            · exact le_max_left _ _
        _ = C_loc * P_loc := by ring
    exact (hc_le.trans_eq (mul_assoc _ _ _).symm).trans (Nat.le_add_right _ _)
  | cons o osRest ih =>
    intro mReds ts_GM zOpt hPart hLoop
    have ho_mem : o ∈ orbs := hPart ▸ List.mem_append_right seen List.mem_cons_self
    have ho_lt_r : o.length < r := by
      calc o.length < (orbs.map List.length).sum :=
            list_mem_length_lt_sum orbs horbs2 horbs_ne_mem o ho_mem
        _ = r := horbs_sum
    have hseen'_part : (seen ++ [o]) ++ osRest = orbs := by simpa [List.append_assoc] using hPart
    have hm_len := hLoop.1
    have hUM : genGroup uReds ≤ genGroup mReds := hLoop.2.1
    have hMG : genGroup mReds ≤ genGroup gReds := hLoop.2.2.1
    have htrGM : IsLeftTransversal (genGroup gReds) (genGroup mReds) ts_GM := hLoop.2.2.2.1
    have hhdGM : ts_GM.head? = some 1 := hLoop.2.2.2.2.1
    have hseen_eq : ∀ x ∈ seen, 2 ≤ x.length → ∀ m ∈ genGroup mReds, ∃ u ∈ genGroup uReds,
        ∀ y ∈ (x.map fun i : Fin pts.length => pts[i]), m y = u y := hLoop.2.2.2.2.2.1
    have hU_M_idx : (genGroup uReds).relIndex (genGroup mReds) ≤ M_amb := by
      have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) (genGroup mReds) (genGroup gReds) hUM hMG
      have h1 : (genGroup uReds).relIndex (genGroup mReds) ≤ (genGroup uReds).relIndex (genGroup gReds) := by
        rw [← hmul]; exact Nat.le_mul_of_pos_right _ (relIndex_pos' (genGroup mReds) (genGroup gReds))
      exact h1.trans hU_G_idx
    have hU_M_pos : 1 ≤ (genGroup uReds).relIndex (genGroup mReds) := relIndex_pos' _ _
    have hM_G_idx : (genGroup mReds).relIndex (genGroup gReds) ≤ M_amb := by
      have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) (genGroup mReds) (genGroup gReds) hUM hMG
      have h1 : (genGroup mReds).relIndex (genGroup gReds) ≤ (genGroup uReds).relIndex (genGroup gReds) := by
        rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) (genGroup mReds))
      exact h1.trans hU_G_idx
    dsimp only [intransFoldAuxP]
    split_ifs with ho1
    · have hLoop' : FoldLoopInv f ℓ M_amb gReds uReds pts (seen ++ [o]) mReds ts_GM zOpt := by
        refine ⟨hm_len, hUM, hMG, htrGM, hhdGM, fun x hx hx2 => ?_, hLoop.2.2.2.2.2.2⟩
        rcases List.mem_append.1 hx with hxs | hxo
        · exact hseen_eq x hxs hx2
        · simp only [List.mem_singleton] at hxo; subst hxo; omega
      have hih := ih (seen ++ [o]) mReds ts_GM zOpt hseen'_part hLoop'
      refine ⟨hih.1, hih.2.trans ?_⟩
      gcongr
      simp only [List.length_cons]
      exact Nat.le_add_right _ _
    · have ho_props := horbs_nd o ho_mem
      have ho_2 : 2 ≤ o.length := by omega
      let oPts := o.map fun i : Fin pts.length => pts[i]
      have hoPts_len : oPts.length = o.length := List.length_map _
      have hoPts_lt : oPts.length < pts.length := hoPts_len.symm ▸ ho_lt_r
      have hoPts_ne : oPts ≠ [] := by intro h; simp [oPts] at h; exact ho_props.1 h
      have hoPts_nd : oPts.Nodup :=
        ho_props.2.1.map fun i j hij => Fin.ext (hIn.2.1.getElem_inj_iff.1 hij)
      have hoPts_sub : ∀ x ∈ oPts, x ∈ pts := by
        intro x hx; obtain ⟨i, _, rfl⟩ := List.mem_map.1 hx; exact List.getElem_mem i.isLt
      have hG_oPts : ∀ g ∈ genGroup gReds, ∀ x ∈ oPts, g x ∈ oPts := by
        intro g hg x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        have hinv : ∀ y ∈ pts, g y ∈ pts ∧ g⁻¹ y ∈ pts := fun y hy =>
          ⟨hG_pts g hg y hy, hG_pts g⁻¹ (Subgroup.inv_mem _ hg) y hy⟩
        have happ := restrictPerm_apply hIn.2.1 hinv i
        have hgi : restrictPerm pts g i ∈ o := ho_props.2.2 g hg i hi
        exact happ ▸ List.mem_map.2 ⟨restrictPerm pts g i, hgi, rfl⟩
      have hM_oPts : ∀ m ∈ genGroup mReds, ∀ x ∈ oPts, m x ∈ oPts :=
        fun m hm => hG_oPts m (hMG hm)
      set kGens := (pointStabChainP n mReds oPts).run O
      have hk_spec := pointStabChainP_spec O n mReds oPts
      have hk_eq : genGroup kGens = genGroup mReds ⊓ fixKer (.star oPts) := by
        change genGroup ((pointStabChainP n mReds oPts).run O) = _
        rw [hk_spec.1, fixKer_star_eq_iInf_stabilizer]
      have hk_len : kGens.length ≤ n * n := hk_spec.2
      let tildeU0 := uReds ++ kGens
      let tildeU : Subgroup (Perm (Fin n)) :=
        genGroup uReds ⊔ (genGroup mReds ⊓ fixKer (.star oPts))
      have htildeU0_eq : genGroup tildeU0 = tildeU := by
        rw [genGroup_append_eq, hk_eq]
      have htildeU_M : tildeU ≤ genGroup mReds := sup_le hUM inf_le_left
      have hU_tildeU : genGroup uReds ≤ tildeU := le_sup_left
      have htilde_norm : ∀ m ∈ genGroup mReds, ∀ v ∈ tildeU, m * v * m⁻¹ ∈ tildeU := by
        intro m hm v hv
        let N : Subgroup (Perm (Fin n)) :=
          { carrier := { x | x ∈ genGroup mReds ∧ ∀ y ∈ genGroup mReds, y * x * y⁻¹ ∈ tildeU }
            one_mem' := ⟨Subgroup.one_mem _, fun y _ => by simp⟩
            mul_mem' := fun {a b} ha hb => ⟨Subgroup.mul_mem _ ha.1 hb.1, fun y hy => by
              rw [show y * (a * b) * y⁻¹ = (y * a * y⁻¹) * (y * b * y⁻¹) by group]
              exact Subgroup.mul_mem _ (ha.2 y hy) (hb.2 y hy)⟩
            inv_mem' := fun {a} ha => ⟨Subgroup.inv_mem _ ha.1, fun y hy => by
              rw [show y * a⁻¹ * y⁻¹ = (y * a * y⁻¹)⁻¹ by group]
              exact Subgroup.inv_mem _ (ha.2 y hy)⟩ }
        have hle : tildeU ≤ N := sup_le
          (fun u hu => ⟨hUM hu, fun y hy => Subgroup.mem_sup_left (hUNorm y (hMG hy) u hu)⟩)
          (fun k hk => ⟨hk.1, fun y hy => Subgroup.mem_sup_right ⟨Subgroup.mul_mem _ (Subgroup.mul_mem _ hy hk.1) (Subgroup.inv_mem _ hy), fun z hz => by
            rw [RootTree.leaves_star] at hz
            have hzy : y⁻¹ z ∈ oPts := hM_oPts y⁻¹ (Subgroup.inv_mem _ hy) z hz
            have hkf : k (y⁻¹ z) = y⁻¹ z := by
              have hh := hk.2 (y⁻¹ z); rw [RootTree.leaves_star] at hh; exact hh hzy
            change y (k (y⁻¹ z)) = z
            rw [hkf, ← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]⟩⟩)
        exact (hle hv).2 m hm
      have hc_pst : (pointStabChainP n mReds oPts).cost O ≤ Kpst * X₀ ^ (4 * Kpst) := by
        refine (hKpst n mReds oPts).trans (Nat.mul_le_mul_left Kpst ?_)
        have ho_n : oPts.length ≤ X₀ ^ 2 := by
          have : oPts.length ≤ n := hoPts_lt.le.trans hr_le_n
          exact (this.trans hn_X).trans (le_self_pow₀ hX1 (by decide))
        have h4 := four_terms_sq_le_pow4 hX2 (hm_len.trans hsq_n) ho_n
        have harg : n + mReds.length + oPts.length + 2 ≤ X₀ ^ 4 := by
          have : n + 2 ≤ X₀ := by dsimp only [X₀]; exact (Nat.add_le_add_right (natDegree_le_inSize f a) 2).trans (by omega)
          omega
        exact (Nat.pow_le_pow_left harg Kpst).trans (by rw [← pow_mul])
      have hc_sub : (isSubgroupGenP n mReds tildeU0).cost O ≤ Ksub * X₀ ^ (4 * Ksub) := by
        refine (hKsub n mReds tildeU0).trans (Nat.mul_le_mul_left Ksub ?_)
        have htlen : tildeU0.length ≤ n * n + n * n := by
          simp only [tildeU0, List.length_append]; exact Nat.add_le_add hulen hk_len
        have h4 : 4 ≤ X₀ ^ 2 := by nlinarith
        have harg : n + mReds.length + tildeU0.length + 2 ≤ X₀ ^ 4 := by
          have hn2 : n + 2 ≤ X₀ := by dsimp only [X₀]; exact (Nat.add_le_add_right (natDegree_le_inSize f a) 2).trans (by omega)
          have hm' : mReds.length ≤ X₀ ^ 2 := hm_len.trans hsq_n
          have ht' : tildeU0.length ≤ 2 * X₀ ^ 2 := htlen.trans (by omega)
          have hsq : X₀ ≤ X₀ ^ 2 := le_self_pow₀ hX1 (by decide)
          calc n + mReds.length + tildeU0.length + 2 ≤ 4 * X₀ ^ 2 := by omega
            _ ≤ X₀ ^ 2 * X₀ ^ 2 := Nat.mul_le_mul_right _ h4
            _ = X₀ ^ 4 := by ring
        exact (Nat.pow_le_pow_left harg Ksub).trans (by rw [← pow_mul])
      simp only [Prog.cost_bind, Prog.run_bind]
      cases hbDone : (isSubgroupGenP n mReds tildeU0).run O with
      | true =>
        simp only [↓reduceIte]
        have hM_le_tU : genGroup mReds ≤ tildeU := by
          simpa [htildeU0_eq] using (isSubgroupGenP_spec O n mReds tildeU0).1 hbDone
        have hagree_o : ∀ m ∈ genGroup mReds, ∃ u ∈ genGroup uReds, ∀ x ∈ oPts, m x = u x :=
          fold_orbit_agree hMG hUG hG_oPts hM_le_tU
        have hLoop' : FoldLoopInv f ℓ M_amb gReds uReds pts (seen ++ [o]) mReds ts_GM zOpt := by
          refine ⟨hm_len, hUM, hMG, htrGM, hhdGM, fun x hx hx2 => ?_, hLoop.2.2.2.2.2.2⟩
          rcases List.mem_append.1 hx with hxs | hxo
          · exact hseen_eq x hxs hx2
          · simp only [List.mem_singleton] at hxo; subst hxo; exact hagree_o
        have hih := ih (seen ++ [o]) mReds ts_GM zOpt hseen'_part hLoop'
        have hlocal : Kpst * X₀ ^ (4 * Kpst) + Ksub * X₀ ^ (4 * Ksub) ≤ C_loc * P_loc := by
          have hp1 : 1 ≤ 2 ^ (E_loc * r) := Nat.one_le_two_pow
          have hF1 : X₀ ^ (4 * Kpst) ≤ X₀ ^ F_loc :=
            Nat.pow_le_pow_right hX1 (by dsimp only [F_loc, F_step]; omega)
          have hF2 : X₀ ^ (4 * Ksub) ≤ X₀ ^ F_loc :=
            Nat.pow_le_pow_right hX1 (by dsimp only [F_loc, F_step]; omega)
          calc Kpst * X₀ ^ (4 * Kpst) + Ksub * X₀ ^ (4 * Ksub)
              ≤ Kpst * X₀ ^ F_loc + Ksub * X₀ ^ F_loc := by gcongr
            _ = (Kpst + Ksub) * 1 * X₀ ^ F_loc := by ring
            _ ≤ C_loc * 2 ^ (E_loc * r) * X₀ ^ F_loc := by
                gcongr; dsimp only [C_loc, C_step]; omega
            _ = C_loc * P_loc := by ring
        set qM := (genGroup uReds).relIndex (genGroup mReds)
        have hmul_idx : (qM * osRest.length + 1) + 1 ≤ qM * (osRest.length + 1) + 1 := by
          calc qM * osRest.length + 1 + 1 ≤ qM * osRest.length + qM + 1 := by omega
            _ = qM * (osRest.length + 1) + 1 := by ring
        have hih_cost : (intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).cost O ≤
            C_loc * (qM * osRest.length + 1) * P_loc + C_rec * (2 * qM - 1) * P_rec :=
          hih.2.trans_eq (by dsimp only [P_loc, P_rec]; rw [mul_assoc (C_loc * _), mul_assoc (C_rec * _)])
        refine ⟨hih.1, ?_⟩
        calc (pointStabChainP n mReds oPts).cost O +
              ((isSubgroupGenP n mReds tildeU0).cost O +
                (intransFoldAuxP f a M_amb rec gReds uReds pts mReds ts_GM zOpt osRest).cost O)
            ≤ Kpst * X₀ ^ (4 * Kpst) + (Ksub * X₀ ^ (4 * Ksub) +
                (C_loc * (qM * osRest.length + 1) * P_loc +
                C_rec * (2 * qM - 1) * P_rec)) :=
              Nat.add_le_add hc_pst (Nat.add_le_add hc_sub hih_cost)
          _ = (Kpst * X₀ ^ (4 * Kpst) + Ksub * X₀ ^ (4 * Ksub)) +
                C_loc * (qM * osRest.length + 1) * P_loc + C_rec * (2 * qM - 1) * P_rec := by ring
          _ ≤ C_loc * P_loc + C_loc * (qM * osRest.length + 1) * P_loc +
                C_rec * (2 * qM - 1) * P_rec := Nat.add_le_add_right (Nat.add_le_add_right hlocal _) _
          _ = C_loc * ((qM * osRest.length + 1) + 1) * P_loc + C_rec * (2 * qM - 1) * P_rec := by ring
          _ ≤ C_loc * (qM * (osRest.length + 1) + 1) * P_loc + C_rec * (2 * qM - 1) * P_rec := by gcongr
          _ = C_loc * (qM * (o :: osRest).length + 1) * 2 ^ (E_loc * pts.length) * X₀ ^ F_loc +
                C_rec * (2 * qM - 1) * 2 ^ (E * (pts.length - 1)) * X₀ ^ F := by
              dsimp only [P_loc, P_rec]; rw [← mul_assoc (C_loc * _), ← mul_assoc (C_rec * _)]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have htU_ne_M : tildeU ≠ genGroup mReds := by
          intro heq
          have hT := (isSubgroupGenP_spec O n mReds tildeU0).2 (by rw [htildeU0_eq, heq])
          rw [hbDone] at hT; exact Bool.false_ne_true hT
        have h2_tUM : 2 ≤ tildeU.relIndex (genGroup mReds) :=
          two_le_relIndex_of_lt htildeU_M htU_ne_M
        have hsims := simsReduceP_spec O tildeU0
        set tildeUGens := (simsReduceP tildeU0).run O
        have htildeUGens_eq : genGroup tildeUGens = tildeU := by
          simpa [tildeUGens, htildeU0_eq] using hsims.1
        have htildeUGens_len : tildeUGens.length ≤ n * n := by
          simpa [tildeUGens] using hsims.2
        have htU_gal_mul : tildeU.relIndex (GalLab f ℓ) * oPts.length ≤ M_amb := by
          have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) tildeU (GalLab f ℓ)
            hU_tildeU (htildeU_M.trans (hMG.trans hAG))
          have h1 : tildeU.relIndex (GalLab f ℓ) ≤ (genGroup uReds).relIndex (GalLab f ℓ) := by
            rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) tildeU)
          exact (Nat.mul_le_mul h1 hoPts_lt.le).trans hIn.2.2.2.2.1
        have hrec_in : NormalSubInvInput f ℓ M_amb mReds tildeUGens oPts := by
          refine ⟨hoPts_ne, hoPts_nd, hMG.trans hAG, ?_, ?_, ?_, hM_oPts, ?_⟩
          · rw [htildeUGens_eq]; exact htildeU_M
          · rw [htildeUGens_eq]; exact htU_gal_mul
          · rw [htildeUGens_eq]; exact htilde_norm
          · rw [htildeUGens_eq]; exact le_sup_right
        have hrec_q_le : (genGroup tildeUGens).relIndex (genGroup mReds) ≤
            (genGroup uReds).relIndex (genGroup gReds) := by
          have hrel_tU : (genGroup tildeUGens).relIndex (genGroup mReds) =
              tildeU.relIndex (genGroup mReds) :=
            congrArg (fun H : Subgroup (Perm (Fin f.natDegree)) => H.relIndex (genGroup mReds))
              htildeUGens_eq
          have h1 : tildeU.relIndex (genGroup mReds) ≤ (genGroup uReds).relIndex (genGroup mReds) := by
            have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) tildeU (genGroup mReds)
              hU_tildeU htildeU_M
            rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) tildeU)
          have h2 : (genGroup uReds).relIndex (genGroup mReds) ≤
              (genGroup uReds).relIndex (genGroup gReds) := by
            have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) (genGroup mReds) (genGroup gReds)
              hUM hMG
            rw [← hmul]; exact Nat.le_mul_of_pos_right _ (relIndex_pos' (genGroup mReds) (genGroup gReds))
          rw [hrel_tU]; exact h1.trans h2
        have hzo_res := hrec mReds tildeUGens oPts hoPts_lt hrec_q_le hrec_in hm_len htildeUGens_len
        set z_o := (rec mReds tildeUGens oPts).run O
        obtain ⟨hz_oW, hz_oV, hz_oCB, hz_oG, hz_oD, hz_oStab⟩ := hzo_res.1
        have hhom_iff := fold_homPreimage_iff hoPts_nd hUM rfl hM_oPts htildeUGens_eq
        have htU_M_idx : tildeU.relIndex (genGroup mReds) ≤ M_amb := by
          have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) tildeU (genGroup mReds)
            hU_tildeU htildeU_M
          have h1 : tildeU.relIndex (genGroup mReds) ≤ (genGroup uReds).relIndex (genGroup mReds) := by
            rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' (genGroup uReds) tildeU)
          exact h1.trans hU_M_idx
        have hpr_spec := homPreimageP_spec O mReds (restrictPerm oPts) hhom_iff.1
          (tildeUGens.map (restrictPerm oPts)) M_amb tildeU htildeU_M
          (fun m hm => (hhom_iff.2 m hm).symm) htU_M_idx
        set pr := (homPreimageP n oPts.length mReds (restrictPerm oPts)
          (tildeUGens.map (restrictPerm oPts)) M_amb).run O
        let mNext := pr.1
        let ts_MM := pr.2
        let ts_GM' := composeTransversals ts_GM ts_MM
        have hmNext_eq : genGroup mNext = tildeU := hpr_spec.1
        have hmNext_len : mNext.length ≤ n * n := hpr_spec.2.1
        have htrMM : IsLeftTransversal (genGroup mReds) tildeU ts_MM := hpr_spec.2.2.1
        have hhdMM : ts_MM.head? = some 1 := hpr_spec.2.2.2.1
        have htrGM' : IsLeftTransversal (genGroup gReds) (genGroup mNext) ts_GM' := by
          rw [hmNext_eq]; exact isLeftTransversal_compose htildeU_M hMG htrGM htrMM
        have hhdGM' : ts_GM'.head? = some 1 := composeTransversals_head? hhdGM hhdMM
        have hmNext_agree : ∀ m ∈ genGroup mNext, ∃ u ∈ genGroup uReds, ∀ x ∈ oPts, m x = u x :=
          fold_orbit_agree (hmNext_eq ▸ htildeU_M.trans hMG) hUG hG_oPts (by
            rw [hmNext_eq]; exact sup_le le_sup_left fun k hk =>
              Subgroup.mem_sup_right ⟨Subgroup.mem_sup_right hk, hk.2⟩)
        have hzo_V_pts : z_o.VarsIn pts := SLP.varsIn_mono hoPts_sub hz_oV
        have h16_mono_o : 16 ^ oPts.length ≤ 16 ^ (r - 1) :=
          Nat.pow_le_pow_right (by decide : 0 < 16) (by omega)
        have hrel_eq_tU : (genGroup mNext).relIndex (genGroup mReds) =
            tildeU.relIndex (genGroup mReds) :=
          congrArg (fun H : Subgroup (Perm (Fin f.natDegree)) => H.relIndex (genGroup mReds)) hmNext_eq
        have hrel_eq_gens : (genGroup tildeUGens).relIndex (genGroup mReds) =
            tildeU.relIndex (genGroup mReds) :=
          congrArg (fun H : Subgroup (Perm (Fin f.natDegree)) => H.relIndex (genGroup mReds)) htildeUGens_eq
        have hzo_G' : z_o.gates.length + 3 ≤
            400 * (genGroup mNext).relIndex (genGroup mReds) * 16 ^ (r - 1) * (n + 2) := by
          rw [hrel_eq_tU, ← hrel_eq_gens]
          exact hz_oG.trans (Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_left _ h16_mono_o))
        have hzo_D' : z_o.deg ≤
            400 * (genGroup mNext).relIndex (genGroup mReds) * 16 ^ (r - 1) * (n + 2) := by
          rw [hrel_eq_tU, ← hrel_eq_gens]
          exact hz_oD.trans (Nat.mul_le_mul_right (n + 2) (Nat.mul_le_mul_left _ h16_mono_o))
        have hzo_Stab' : ∀ m ∈ genGroup mReds,
            slpVal ℓ (z_o.relabel m) = slpVal ℓ z_o ↔ m ∈ genGroup mNext := by
          intro m hm; exact (hz_oStab m hm).trans (by rw [htildeUGens_eq, ← hmNext_eq])
        have h2_mNext_M : 2 ≤ (genGroup mNext).relIndex (genGroup mReds) := by
          rw [hrel_eq_tU]; exact h2_tUM
        let zOptProg : GProg (Option (SLP f.natDegree)) :=
          Option.rec (pure (some z_o))
            (fun z₁ => do
              let zNew ← combineSLPsAddP f a M_amb z₁ z_o ts_GM'.tail
              pure (some zNew))
            zOpt
        have hzOpt'_spec :
            FoldLoopInv f ℓ M_amb gReds uReds pts (seen ++ [o]) mNext ts_GM' (zOptProg.run O) := by
          refine ⟨hmNext_len, hmNext_eq ▸ hU_tildeU, hmNext_eq ▸ (htildeU_M.trans hMG),
            htrGM', hhdGM', fun x hx hx2 => ?_, ?_⟩
          · rcases List.mem_append.1 hx with hxs | hxo
            · exact fun m hm => hseen_eq x hxs hx2 m (htildeU_M (hmNext_eq ▸ hm))
            · simp only [List.mem_singleton] at hxo; subst hxo; exact hmNext_agree
          cases zOpt with
          | none =>
            have hMG_eq : genGroup mReds = genGroup gReds := hLoop.2.2.2.2.2.2
            simp only [zOptProg, Prog.run_pure']
            refine ⟨by rw [← hMG_eq]; exact h2_mNext_M, hz_oW, hzo_V_pts, hz_oCB, ?_, ?_, ?_⟩
            · rw [← hMG_eq]; exact hzo_G'
            · rw [← hMG_eq]; exact hzo_D'
            · intro g hg; exact hzo_Stab' g (hMG_eq.symm ▸ hg)
          | some z₁ =>
            obtain ⟨h2_MG, hz₁W, hz₁V, hz₁CB, hz₁G, hz₁D, hz₁Stab⟩ := hLoop.2.2.2.2.2.2
            simp only [zOptProg, Prog.run_bind, Prog.run_pure']
            set zNew := (combineSLPsAddP f a M_amb z₁ z_o ts_GM'.tail).run O
            have hmNext_G : genGroup mNext ≤ genGroup gReds := hmNext_eq ▸ (htildeU_M.trans hMG)
            have hmNext_gal : (genGroup mNext).relIndex (GalLab f ℓ) ≤ M_amb := by
              have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) (genGroup mNext) (GalLab f ℓ)
                (hmNext_eq ▸ hU_tildeU) (hmNext_G.trans hAG)
              have h1 : (genGroup mNext).relIndex (GalLab f ℓ) ≤
                  (genGroup uReds).relIndex (GalLab f ℓ) := by
                rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' _ _)
              exact h1.trans hU_idx
            have hFixU : ∀ u ∈ genGroup mNext,
                slpVal ℓ (z₁.relabel u) = slpVal ℓ z₁ ∧ slpVal ℓ (z_o.relabel u) = slpVal ℓ z_o :=
              fun u hu => ⟨(hz₁Stab u (hmNext_G hu)).2 (htildeU_M (hmNext_eq ▸ hu)),
                (hzo_Stab' u (htildeU_M (hmNext_eq ▸ hu))).2 hu⟩
            have hMove : ∀ g ∈ genGroup gReds, g ∉ genGroup mNext →
                slpVal ℓ (z₁.relabel g) ≠ slpVal ℓ z₁ ∨ slpVal ℓ (z_o.relabel g) ≠ slpVal ℓ z_o := by
              intro g hg hgn
              by_cases hgM : g ∈ genGroup mReds
              · exact Or.inr (mt (hzo_Stab' g hgM).1 hgn)
              · exact Or.inl (mt (hz₁Stab g hg).1 hgM)
            have hcomb := combineSLPsAddP_spec hO hg hAG hmNext_G hmNext_gal htrGM' hhdGM'
              hz₁W hz_oW hz₁V hzo_V_pts hz₁CB hz_oCB hFixU hMove
            have hts_len : ts_GM'.tail.length ≤ M_amb := by
              have h1 := isLeftTransversal_tail_length_le hmNext_G htrGM'
              have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) (genGroup mNext) (genGroup gReds)
                (hmNext_eq ▸ hU_tildeU) hmNext_G
              have h2 : (genGroup mNext).relIndex (genGroup gReds) ≤
                  (genGroup uReds).relIndex (genGroup gReds) := by
                rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' _ _)
              exact h1.trans (h2.trans hU_G_idx)
            have hbit : bitLen ((1 + ts_GM'.tail.length : ℕ) : ℤ) ≤
                10 * n + 4 * Nat.size (M_amb + 2) + 20 :=
              bitLen_constBound_of_add_one (by omega)
            have hmul_idx := Subgroup.relIndex_mul_relIndex (genGroup mNext) (genGroup mReds)
              (genGroup gReds) (hmNext_eq ▸ htildeU_M) hMG
            have h2_mNext_G : 2 ≤ (genGroup mNext).relIndex (genGroup gReds) := by
              have hp : 1 ≤ (genGroup mReds).relIndex (genGroup gReds) := relIndex_pos' _ _
              rw [← hmul_idx]; exact Nat.le_trans h2_mNext_M (Nat.le_mul_of_pos_right _ hp)
            have ha_b_sum : (genGroup mReds).relIndex (genGroup gReds) +
                (genGroup mNext).relIndex (genGroup mReds) ≤
                (genGroup mNext).relIndex (genGroup gReds) := by
              rw [← hmul_idx, mul_comm ((genGroup mNext).relIndex (genGroup mReds))]
              exact fold_add_le_mul h2_MG h2_mNext_M
            have ha_b_max : max ((genGroup mReds).relIndex (genGroup gReds))
                ((genGroup mNext).relIndex (genGroup mReds)) + 1 ≤
                (genGroup mNext).relIndex (genGroup gReds) := by
              rw [← hmul_idx, mul_comm ((genGroup mNext).relIndex (genGroup mReds))]
              exact max_add_one_le_mul h2_MG h2_mNext_M
            refine ⟨h2_mNext_G, hcomb.1, hcomb.2.1,
              SLP.constBitsLe_mono (max_le le_rfl (max_le le_rfl hbit)) hcomb.2.2.1, ?_, ?_, hcomb.2.2.2.2.2⟩
            · rw [hcomb.2.2.2.1]
              exact fold_comb_gates_le (S₁ := 16 ^ (r - 1)) (S₂ := n + 2) ha_b_sum hz₁G hzo_G'
            · have hS1 : 1 ≤ 16 ^ (r - 1) := Nat.one_le_pow _ 16 (by decide)
              have hS2 : 1 ≤ n + 2 := by omega
              exact hcomb.2.2.2.2.1.trans
                (fold_comb_deg_le (S₁ := 16 ^ (r - 1)) (S₂ := n + 2) hS1 hS2 ha_b_max hz₁D hzo_D')
        have hih := ih (seen ++ [o]) mNext ts_GM' _ hseen'_part hzOpt'_spec
        have hc_sims : (simsReduceP tildeU0).cost O ≤ Kr * X₀ ^ (4 * Kr) := by
          refine (hKr n tildeU0).trans (Nat.mul_le_mul_left Kr ?_)
          have hpow4 : n + tildeU0.length + 2 ≤ X₀ ^ 4 := by
            simp only [tildeU0, List.length_append]
            exact fold_sims_arg_le hX1 h4_X hn2_X (hulen.trans hsq_n) (hk_len.trans hsq_n)
          exact (Nat.pow_le_pow_left hpow4 Kr).trans (by rw [← pow_mul])
        have hc_hom : (homPreimageP n oPts.length mReds (restrictPerm oPts)
            (tildeUGens.map (restrictPerm oPts)) M_amb).cost O ≤ Khom * X₀ ^ (5 * Khom) := by
          have h0 := hKhom n oPts.length mReds (restrictPerm oPts)
            (tildeUGens.map (restrictPerm oPts)) M_amb
          have hcap : max M_amb 1 ≤ X₀ := by dsimp only [X₀]; omega
          have ho_X : oPts.length ≤ X₀ := (hoPts_lt.le.trans hr_le_n).trans hn_X
          have hmap_len : (tildeUGens.map (restrictPerm oPts)).length = tildeUGens.length :=
            List.length_map _
          have harg : n + oPts.length + mReds.length + (tildeUGens.map (restrictPerm oPts)).length + 2 ≤
              X₀ ^ 4 := by
            rw [hmap_len]
            exact fold_hom_arg_le hX1 h4_X hn2_X ho_X (hm_len.trans hsq_n) (htildeUGens_len.trans hsq_n)
          calc _ ≤ Khom * (max M_amb 1) ^ Khom *
                (n + oPts.length + mReds.length + (tildeUGens.map (restrictPerm oPts)).length + 2) ^ Khom := h0
            _ ≤ Khom * X₀ ^ Khom * (X₀ ^ 4) ^ Khom := by gcongr
            _ = Khom * X₀ ^ (5 * Khom) := by rw [← pow_mul, mul_assoc, ← pow_add]; ring_nf
        have hc_combOpt : zOptProg.cost O ≤ Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca) := by
          cases zOpt with
          | none => simp only [zOptProg, Prog.cost_pure']; exact Nat.zero_le _
          | some z₁ =>
            obtain ⟨_, hz₁W, hz₁V, hz₁CB, hz₁G, hz₁D, _⟩ := hLoop.2.2.2.2.2.2
            simp only [zOptProg, Prog.cost_bind, Prog.cost_pure', add_zero]
            have h16_r : 16 ^ (r - 1) ≤ 16 ^ r := Nat.pow_le_pow_right (by decide : 0 < 16) (Nat.sub_le _ 1)
            have hz₁_sd := slp_size_deg_le_of_out (a := a) (r := r) hM_G_idx hz₁CB
              (hz₁G.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_r)))
              (hz₁D.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_r)))
            have hmNext_M_idx : (genGroup mNext).relIndex (genGroup mReds) ≤ M_amb := by
              rw [hrel_eq_tU]; exact htU_M_idx
            have hz_o_sd := slp_size_deg_le_of_out (a := a) (r := r) hmNext_M_idx hz_oCB
              (hzo_G'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_r)))
              (hzo_D'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h16_r)))
            have hts_len : ts_GM'.tail.length ≤ M_amb := by
              have h1 := isLeftTransversal_tail_length_le (hmNext_eq ▸ (htildeU_M.trans hMG)) htrGM'
              have hmul := Subgroup.relIndex_mul_relIndex (genGroup uReds) (genGroup mNext) (genGroup gReds)
                (hmNext_eq ▸ hU_tildeU) (hmNext_eq ▸ (htildeU_M.trans hMG))
              have h2 : (genGroup mNext).relIndex (genGroup gReds) ≤
                  (genGroup uReds).relIndex (genGroup gReds) := by
                rw [← hmul]; exact Nat.le_mul_of_pos_left _ (relIndex_pos' _ _)
              exact h1.trans (h2.trans hU_G_idx)
            have h16p : 1 ≤ 16 ^ r := Nat.one_le_pow _ 16 (by decide)
            have harg := fold_comb_arg_le (rfl : M_amb + inSize f a + 2 = X₀) hX1 h16p
              hz₁_sd.1 hz_o_sd.1 hz₁_sd.2 hz_o_sd.2 (hts_len.trans hM_X)
            calc (combineSLPsAddP f a M_amb z₁ z_o ts_GM'.tail).cost O
                ≤ Kca * (M_amb + z₁.size + z_o.size + z₁.deg + z_o.deg + ts_GM'.tail.length +
                    inSize f a + 2) ^ Kca := hKca f a M_amb z₁ z_o ts_GM'.tail hz₁W hz_oW
              _ ≤ Kca * (2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca)) :=
                  Nat.mul_le_mul_left Kca (scale_16r_x3_pow_le hX2 harg)
              _ = Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca) := by ring
        have hc_rec_o : (rec mReds tildeUGens oPts).cost O ≤
            C_rec * (genGroup mNext).relIndex (genGroup mReds) * P_rec := by
          have h2E : 2 ^ (E * oPts.length) ≤ 2 ^ (E * (r - 1)) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left E (by omega))
          rw [hrel_eq_tU, ← hrel_eq_gens]
          dsimp only [P_rec]; rw [← mul_assoc (C_rec * _)]
          exact hzo_res.2.trans (Nat.mul_le_mul_right (X₀ ^ F)
            (Nat.mul_le_mul_left (C_rec * (genGroup tildeUGens).relIndex (genGroup mReds)) h2E))
        have hrem_mul : (genGroup uReds).relIndex (genGroup mNext) *
            (genGroup mNext).relIndex (genGroup mReds) =
            (genGroup uReds).relIndex (genGroup mReds) :=
          Subgroup.relIndex_mul_relIndex _ _ _ (hmNext_eq ▸ hU_tildeU) (hmNext_eq ▸ htildeU_M)
        have hrem_next_pos : 1 ≤ (genGroup uReds).relIndex (genGroup mNext) := relIndex_pos' _ _
        have hrec_comb : (genGroup mNext).relIndex (genGroup mReds) +
            (2 * (genGroup uReds).relIndex (genGroup mNext) - 1) ≤
            2 * (genGroup uReds).relIndex (genGroup mReds) - 1 := by
          rw [← hrem_mul, mul_comm ((genGroup uReds).relIndex (genGroup mNext))]
          exact arith_fold_mul h2_mNext_M hrem_next_pos
        have hloc_comb : 1 + ((genGroup uReds).relIndex (genGroup mNext) * osRest.length + 1) ≤
            (genGroup uReds).relIndex (genGroup mReds) * (osRest.length + 1) + 1 := by
          set qNext := (genGroup uReds).relIndex (genGroup mNext)
          set qM := (genGroup uReds).relIndex (genGroup mReds)
          have hle2 : 2 * qNext ≤ qM := by
            rw [← hrem_mul, mul_comm 2 qNext]; exact Nat.mul_le_mul_left qNext h2_mNext_M
          have hle1 : qNext * osRest.length ≤ qM * osRest.length :=
            Nat.mul_le_mul_right _ (by omega)
          calc 1 + (qNext * osRest.length + 1) ≤ qM * osRest.length + 2 := by omega
            _ ≤ qM * osRest.length + qM + 1 := by omega
            _ = qM * (osRest.length + 1) + 1 := by ring
        have hih_cost : (intransFoldAuxP f a M_amb rec gReds uReds pts mNext ts_GM' (zOptProg.run O) osRest).cost O ≤
            C_loc * ((genGroup uReds).relIndex (genGroup mNext) * osRest.length + 1) * P_loc +
              C_rec * (2 * (genGroup uReds).relIndex (genGroup mNext) - 1) * P_rec :=
          hih.2.trans_eq (by dsimp only [P_loc, P_rec]; rw [mul_assoc (C_loc * _), mul_assoc (C_rec * _)])
        cases zOpt with
        | none =>
          simp only [zOptProg, Prog.run_bind, Prog.run_pure', Prog.cost_bind, Prog.cost_pure']
            at hih hc_combOpt hih_cost ⊢
          refine ⟨hih.1, ?_⟩
          have hc0 : (0 : ℕ) ≤ Kca * 2 ^ ((4 * Kca) * r) * X₀ ^ (18 * Kca) := Nat.zero_le _
          have hbound := fold_false_comb_cost
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc_pst hc_sub) hc_sims) hc_hom) hc0)
            hlocal_step hc_rec_o hih_cost hloc_comb hrec_comb
          calc _ = (pointStabChainP n mReds oPts).cost O +
                ((isSubgroupGenP n mReds tildeU0).cost O +
                  ((simsReduceP tildeU0).cost O +
                    ((rec mReds tildeUGens oPts).cost O +
                      ((homPreimageP n oPts.length mReds (restrictPerm oPts)
                        (tildeUGens.map (restrictPerm oPts)) M_amb).cost O +
                        (0 + (intransFoldAuxP f a M_amb rec gReds uReds pts mNext ts_GM' (some z_o) osRest).cost O))))) := by
                  simp only [zero_add]; rfl
            _ ≤ C_loc * ((genGroup uReds).relIndex (genGroup mReds) * (o :: osRest).length + 1) * P_loc +
                  C_rec * (2 * (genGroup uReds).relIndex (genGroup mReds) - 1) * P_rec := hbound
            _ = _ := by dsimp only [P_loc, P_rec]; rw [← mul_assoc (C_loc * _), ← mul_assoc (C_rec * _)]
        | some z₁ =>
          simp only [zOptProg, Prog.run_bind, Prog.run_pure', Prog.cost_bind, Prog.cost_pure']
            at hih hc_combOpt hih_cost ⊢
          refine ⟨hih.1, ?_⟩
          have hbound := fold_false_comb_cost
            (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hc_pst hc_sub) hc_sims) hc_hom) hc_combOpt)
            hlocal_step hc_rec_o hih_cost hloc_comb hrec_comb
          calc _ = (pointStabChainP n mReds oPts).cost O +
                ((isSubgroupGenP n mReds tildeU0).cost O +
                  ((simsReduceP tildeU0).cost O +
                    ((rec mReds tildeUGens oPts).cost O +
                      ((homPreimageP n oPts.length mReds (restrictPerm oPts)
                        (tildeUGens.map (restrictPerm oPts)) M_amb).cost O +
                        ((combineSLPsAddP f a M_amb z₁ z_o ts_GM'.tail).cost O +
                          (intransFoldAuxP f a M_amb rec gReds uReds pts mNext ts_GM'
                            (some ((combineSLPsAddP f a M_amb z₁ z_o ts_GM'.tail).run O)) osRest).cost O))))) := by
                  simp only [zero_add]; rfl
            _ ≤ C_loc * ((genGroup uReds).relIndex (genGroup mReds) * (o :: osRest).length + 1) * P_loc +
                  C_rec * (2 * (genGroup uReds).relIndex (genGroup mReds) - 1) * P_rec := hbound
            _ = _ := by dsimp only [P_loc, P_rec]; rw [← mul_assoc (C_loc * _), ← mul_assoc (C_rec * _)]

end IntransFold

end GaloisGroups.E2E.Primitive

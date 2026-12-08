import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.WreathLift.Case2ChiefBase

/-!
# Explicit Finite-Group Chief Series Completeness and Cost (`Case2ChiefSeries`)

Proves `explicitChiefStep_spec`, `explicitChiefSeriesP_spec`, `chiefSubgroups_spec`, and
`cost_explicitChiefSeriesP` (`poly(|H_els|, m)`) building on `Case2ChiefBase`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E
open scoped commutatorElement

section ChiefSeriesProofs

private lemma permListSetEq_iff {m : ℕ} (L₁ L₂ : List (Perm (Fin m))) :
    permListSetEq L₁ L₂ = true ↔ ∀ x, x ∈ L₁ ↔ x ∈ L₂ := by
  simp only [permListSetEq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff]
  exact ⟨fun ⟨h1, h2⟩ x => ⟨fun hx => h1 x hx, fun hx => h2 x hx⟩,
    fun h => ⟨fun x hx => (h x).1 hx, fun x hx => (h x).2 hx⟩⟩

private lemma dedupPermListSets_spec {m : ℕ} (ls : List (List (Perm (Fin m)))) :
    let sf := dedupPermListSets ls
    (∀ L ∈ sf, L ∈ ls) ∧
    (∀ X ∈ ls, ∃ L ∈ sf, permListSetEq L X = true) ∧
    sf.Pairwise fun L₁ L₂ => permListSetEq L₁ L₂ = false := by
  have key : ∀ (rem acc : List (List (Perm (Fin m)))),
      (∀ L ∈ acc, L ∈ ls) →
      acc.Pairwise (fun L₁ L₂ => permListSetEq L₁ L₂ = false) →
      (∀ X ∈ rem, X ∈ ls) →
      let out := rem.foldl (fun cur L =>
        if cur.any (fun prev => permListSetEq prev L) then cur else cur ++ [L]) acc
      (∀ L ∈ out, L ∈ ls) ∧
      (∀ X ∈ acc, ∃ L ∈ out, permListSetEq L X = true) ∧
      (∀ X ∈ rem, ∃ L ∈ out, permListSetEq L X = true) ∧
      out.Pairwise (fun L₁ L₂ => permListSetEq L₁ L₂ = false) := by
    intro rem
    induction rem with
    | nil =>
      intro acc hacc hpw _
      refine ⟨hacc, fun X hX => ⟨X, hX, (permListSetEq_iff X X).2 fun _ => Iff.rfl⟩,
        (fun _ hX => by cases hX), hpw⟩
    | cons X tl ih =>
      intro acc hacc hpw hrem
      have hX_ls : X ∈ ls := hrem X List.mem_cons_self
      have htl_ls : ∀ Y ∈ tl, Y ∈ ls := fun Y hY => hrem Y (List.mem_cons_of_mem _ hY)
      simp only [List.foldl_cons]
      split_ifs with hany
      · obtain ⟨o1, o2, o3, o4⟩ := ih acc hacc hpw htl_ls
        refine ⟨o1, o2, fun Y hY => ?_, o4⟩
        rcases List.mem_cons.1 hY with rfl | hY
        · obtain ⟨prev, hprev, heq⟩ := List.any_eq_true.1 hany
          obtain ⟨L, hL_out, hL_eq⟩ := o2 prev hprev
          refine ⟨L, hL_out, (permListSetEq_iff L Y).2 fun z => ?_⟩
          exact ((permListSetEq_iff L prev).1 hL_eq z).trans ((permListSetEq_iff prev Y).1 heq z)
        · exact o3 Y hY
      · have hany_f : ∀ prev ∈ acc, permListSetEq prev X = false := by
          intro prev hprev
          by_contra hnt
          have htrue : permListSetEq prev X = true := Bool.eq_true_of_not_eq_false hnt
          exact hany (List.any_eq_true.2 ⟨prev, hprev, htrue⟩)
        have hpw' : (acc ++ [X]).Pairwise (fun L₁ L₂ => permListSetEq L₁ L₂ = false) :=
          List.pairwise_append.2 ⟨hpw, List.pairwise_singleton _ _, fun a ha b hb => by
            rw [List.mem_singleton] at hb; subst hb; exact hany_f a ha⟩
        have hacc' : ∀ L ∈ acc ++ [X], L ∈ ls := fun L hL => by
          rw [List.mem_append, List.mem_singleton] at hL
          rcases hL with hL | rfl <;> [exact hacc L hL; exact hX_ls]
        obtain ⟨o1, o2, o3, o4⟩ := ih (acc ++ [X]) hacc' hpw' htl_ls
        refine ⟨o1, fun Y hY => o2 Y (List.mem_append_left _ hY), fun Y hY => ?_, o4⟩
        rcases List.mem_cons.1 hY with rfl | hY
        · exact o2 Y (List.mem_append_right _ List.mem_cons_self)
        · exact o3 Y hY
  obtain ⟨o1, _, o3, o4⟩ := key ls [] (fun _ h => by cases h) List.Pairwise.nil fun _ h => h
  exact ⟨o1, o3, o4⟩

private lemma nonabelian_quot_simple_facts {m : ℕ} {H_els topEls botEls : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (htop : ExplicitSubgroup H_els topEls)
    (hbot : ExplicitSubgroup H_els botEls) (hbsub : ∀ b ∈ botEls, b ∈ topEls)
    (htop_norm : ∀ h ∈ H_els, ∀ g ∈ topEls, h * g * h⁻¹ ∈ topEls)
    (hbnorm : ∀ h ∈ H_els, ∀ b ∈ botEls, h * b * h⁻¹ ∈ botEls)
    (hmin : ∀ K : Subgroup (Perm (Fin m)), genGroup botEls ≤ K → K ≤ genGroup topEls →
      (∀ h ∈ H_els, ∀ k ∈ K, h * k * h⁻¹ ∈ K) → K = genGroup botEls ∨ K = genGroup topEls)
    (hnonab : ∃ a ∈ topEls, ∃ b ∈ topEls, a * b * a⁻¹ * b⁻¹ ∉ botEls)
    {sf : List (List (Perm (Fin m)))}
    (hsf_ne : sf ≠ [])
    (hsf_sub : ∀ T_a ∈ sf, ExplicitSubgroup H_els T_a ∧
      (∀ b ∈ botEls, b ∈ T_a) ∧ (∀ t ∈ T_a, t ∈ topEls) ∧
      botEls.length < T_a.length ∧ (∀ g ∈ topEls, ∀ t ∈ T_a, g * t * g⁻¹ ∈ T_a))
    (_hsf_inter : ∀ (a b : Fin sf.length), a ≠ b → ∀ x ∈ sf[a], x ∈ sf[b] → x ∈ botEls)
    (hsf_comm : ∀ (a b : Fin sf.length), a ≠ b →
      ∀ x ∈ sf[a], ∀ y ∈ sf[b], x * y * x⁻¹ * y⁻¹ ∈ botEls)
    (_hsf_conj : ∀ h ∈ H_els, ∀ a : Fin sf.length,
      ∃ b : Fin sf.length, ∀ t, h * t * h⁻¹ ∈ sf[b] ↔ t ∈ sf[a])
    (hsf_join : ⨆ a : Fin sf.length, genGroup sf[a] = genGroup topEls) :
    (∀ a : Fin sf.length,
      genGroup sf[a] ⊓ (genGroup botEls ⊔ ⨆ b : { b : Fin sf.length // b ≠ a },
        genGroup sf[b.1]) = genGroup botEls) ∧
    (⨅ a : Fin sf.length, (genGroup botEls ⊔ ⨆ b : { b : Fin sf.length // b ≠ a },
        genGroup sf[b.1]) = genGroup botEls) := by
  let B_T : Subgroup (genGroup topEls) := (genGroup botEls).subgroupOf (genGroup topEls)
  have hB_norm : B_T.Normal := ⟨fun ⟨n, hn⟩ hnb ⟨g, hg⟩ =>
    (hbot.mem_genGroup_iff _).2 (hbnorm g (htop.2.1 g ((htop.mem_genGroup_iff g).1 hg))
      n ((hbot.mem_genGroup_iff n).1 hnb))⟩
  let Q := genGroup topEls ⧸ B_T
  let mk : genGroup topEls →* Q := QuotientGroup.mk' B_T
  let Tbar : Fin sf.length → Subgroup Q := fun a =>
    ((genGroup sf[a]).subgroupOf (genGroup topEls)).map mk
  have hTbar_mem : ∀ (a : Fin sf.length) (x : genGroup topEls),
      mk x ∈ Tbar a ↔ x.1 ∈ sf[a] := by
    intro a x
    have ha_sub := hsf_sub sf[a] (List.getElem_mem _)
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hker : y⁻¹ * x ∈ B_T := by
        rw [← QuotientGroup.ker_mk' B_T, MonoidHom.mem_ker, map_mul, map_inv, hyx, inv_mul_cancel]
      have hmul : x.1 = y.1 * (y⁻¹ * x).1 := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv]; group
      have hy_mem : y.1 ∈ sf[a] := (ha_sub.1.mem_genGroup_iff y.1).1 hy
      have hk_mem : (y⁻¹ * x).1 ∈ sf[a] := ha_sub.2.1 _ ((hbot.mem_genGroup_iff _).1 hker)
      rw [hmul]
      exact (ha_sub.1.2.2.2 _ hy_mem _ hk_mem).1
    · intro hx
      exact ⟨x, (ha_sub.1.mem_genGroup_iff x.1).2 hx, rfl⟩
  have hTbar_comm : ∀ (a b : Fin sf.length), a ≠ b →
      ∀ u ∈ Tbar a, ∀ v ∈ Tbar b, u * v = v * u := by
    intro a b hab u hu v hv
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B_T u
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective B_T v
    have hx_sf : x.1 ∈ sf[a] := (hTbar_mem a x).1 hu
    have hy_sf : y.1 ∈ sf[b] := (hTbar_mem b y).1 hv
    have hdiv : (y * x)⁻¹ * (x * y) ∈ B_T := by
      change (y.1 * x.1)⁻¹ * (x.1 * y.1) ∈ genGroup botEls
      have heq : (y.1 * x.1)⁻¹ * (x.1 * y.1) = x.1⁻¹ * y.1⁻¹ * x.1 * y.1 := by group
      rw [heq]
      have hx_inv : x.1⁻¹ ∈ sf[a] := ((hsf_sub _ (List.getElem_mem _)).1.2.2.2 _ hx_sf _ hx_sf).2
      have hy_inv : y.1⁻¹ ∈ sf[b] := ((hsf_sub _ (List.getElem_mem _)).1.2.2.2 _ hy_sf _ hy_sf).2
      exact (hbot.mem_genGroup_iff _).2 (hsf_comm a b hab x.1⁻¹ hx_inv y.1⁻¹ hy_inv)
    have heq_mk : mk (y * x) = mk (x * y) := by
      rw [QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      exact hdiv
    simpa only [map_mul] using heq_mk.symm
  have hTbar_join : ⨆ a : Fin sf.length, Tbar a = ⊤ := by
    apply eq_top_iff.2
    intro q _
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B_T q
    have hx_join : x.1 ∈ ⨆ a : Fin sf.length, genGroup sf[a] := by
      rw [hsf_join]; exact x.2
    have hsub : ⨆ a : Fin sf.length, genGroup sf[a] ≤
        ((⨆ a : Fin sf.length, Tbar a).comap mk).map (genGroup topEls).subtype := by
      refine iSup_le fun a g hg => ?_
      have hg_top : g ∈ genGroup topEls :=
        ((hsf_sub _ (List.getElem_mem _)).1.le_of_subset htop (hsf_sub _ (List.getElem_mem _)).2.2.1) hg
      exact ⟨⟨g, hg_top⟩, le_iSup Tbar a ⟨⟨g, hg_top⟩, hg, rfl⟩, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsub hx_join
    have hy_eq : y = x := Subtype.ext hyx
    rw [hy_eq] at hy
    exact hy
  -- Show `Tbar a ⊓ Subgroup.center Q = ⊥` for all `a`
  have hQ_nontriv_comm : ∃ u v : Q, u * v ≠ v * u := by
    obtain ⟨a, ha, b, hb, hab⟩ := hnonab
    let aT : genGroup topEls := ⟨a, (htop.mem_genGroup_iff a).2 ha⟩
    let bT : genGroup topEls := ⟨b, (htop.mem_genGroup_iff b).2 hb⟩
    refine ⟨mk aT, mk bT, fun heq => ?_⟩
    rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at heq
    have hinv : (aT.1 * bT.1)⁻¹ * (bT.1 * aT.1) = b⁻¹ * a⁻¹ * b * a := by
      dsimp [aT, bT]; group
    change (aT.1 * bT.1)⁻¹ * (bT.1 * aT.1) ∈ genGroup botEls at heq
    rw [hinv, hbot.mem_genGroup_iff] at heq
    have heq2 : ((a * b) * (b⁻¹ * a⁻¹ * b * a) * (a * b)⁻¹)⁻¹ = a * b * a⁻¹ * b⁻¹ := by group
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ botEls := by
      have hab_H : a * b ∈ H_els := (hH.2.2.2 a (htop.2.1 a ha) b (htop.2.1 b hb)).1
      rw [← heq2]
      have h1 := hbnorm _ hab_H _ heq
      exact (hbot.2.2.2 _ h1 _ h1).2
    exact hab hmem
  have hcenter_inf : ∀ a : Fin sf.length, Tbar a ⊓ Subgroup.center Q = ⊥ := by
    intro a
    by_contra hne_bot
    let Z_pre : Subgroup (Perm (Fin m)) :=
      ((Subgroup.center Q).comap mk).map (genGroup topEls).subtype
    have hZ_bot : genGroup botEls ≤ Z_pre := fun b hb => by
      have hbT : b ∈ genGroup topEls := hbot.le_of_subset htop hbsub hb
      refine ⟨⟨b, hbT⟩, ?_, rfl⟩
      change mk ⟨b, hbT⟩ ∈ Subgroup.center Q
      rw [Subgroup.mem_center_iff]
      intro g
      have hb_ker : mk ⟨b, hbT⟩ = 1 := by
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hb
      simp [hb_ker]
    have hZ_top : Z_pre ≤ genGroup topEls := fun _ hx => by
      obtain ⟨y, _, rfl⟩ := hx; exact y.2
    have hZ_Hnorm : ∀ h ∈ H_els, ∀ k ∈ Z_pre, h * k * h⁻¹ ∈ Z_pre := by
      intro h hh k hk
      obtain ⟨y, hyZ, rfl⟩ := hk
      have hy_conj : h * y.1 * h⁻¹ ∈ genGroup topEls :=
        (htop.mem_genGroup_iff _).2 (htop_norm h hh y.1 ((htop.mem_genGroup_iff _).1 y.2))
      refine ⟨⟨h * y.1 * h⁻¹, hy_conj⟩, ?_, rfl⟩
      change mk ⟨h * y.1 * h⁻¹, hy_conj⟩ ∈ Subgroup.center Q
      rw [Subgroup.mem_center_iff]
      intro g
      obtain ⟨gT, rfl⟩ := QuotientGroup.mk'_surjective B_T g
      have hconj_g : h⁻¹ * gT.1 * h ∈ genGroup topEls :=
        (htop.mem_genGroup_iff _).2 (htop_norm h⁻¹ (hH.2.2.2 h hh h hh).2 gT.1
          ((htop.mem_genGroup_iff _).1 gT.2))
      have hy_comm := Subgroup.mem_center_iff.1 hyZ (mk ⟨h⁻¹ * gT.1 * h, hconj_g⟩)
      rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq] at hy_comm
      rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
      change (gT.1 * (h * y.1 * h⁻¹))⁻¹ * ((h * y.1 * h⁻¹) * gT.1) ∈ genGroup botEls
      have hsub_comm : ((h⁻¹ * gT.1 * h) * y.1)⁻¹ * (y.1 * (h⁻¹ * gT.1 * h)) ∈ genGroup botEls := hy_comm
      have hid : (gT.1 * (h * y.1 * h⁻¹))⁻¹ * ((h * y.1 * h⁻¹) * gT.1) =
          h * (((h⁻¹ * gT.1 * h) * y.1)⁻¹ * (y.1 * (h⁻¹ * gT.1 * h))) * h⁻¹ := by group
      rw [hid, hbot.mem_genGroup_iff]
      exact hbnorm h hh _ ((hbot.mem_genGroup_iff _).1 hsub_comm)
    rcases hmin Z_pre hZ_bot hZ_top hZ_Hnorm with hZ_eq_bot | hZ_eq_top
    · apply hne_bot
      rw [eq_bot_iff]
      intro q ⟨_, hqZ⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B_T q
      have hxZ : x.1 ∈ Z_pre := ⟨x, hqZ, rfl⟩
      rw [hZ_eq_bot] at hxZ
      rw [Subgroup.mem_bot, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      exact hxZ
    · obtain ⟨u, v, huv⟩ := hQ_nontriv_comm
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective B_T u
      have hxZ : x.1 ∈ Z_pre := by rw [hZ_eq_top]; exact x.2
      obtain ⟨y, hyZ, hyx⟩ := hxZ
      have hy_eq : y = x := Subtype.ext hyx
      subst hy_eq
      exact huv ((Subgroup.mem_center_iff.1 hyZ v).symm)
  have hK_inf : ∀ a : Fin sf.length,
      genGroup sf[a] ⊓ (genGroup botEls ⊔ ⨆ b : { b : Fin sf.length // b ≠ a },
        genGroup sf[b.1]) = genGroup botEls := by
    intro a
    apply le_antisymm
    · intro x ⟨hxa, hxk⟩
      have hx_top : x ∈ genGroup topEls :=
        ((hsf_sub _ (List.getElem_mem _)).1.le_of_subset htop (hsf_sub _ (List.getElem_mem _)).2.2.1) hxa
      let xT : genGroup topEls := ⟨x, hx_top⟩
      have hmk_a : mk xT ∈ Tbar a := ⟨xT, hxa, rfl⟩
      have hmk_k : mk xT ∈ ⨆ b : { b : Fin sf.length // b ≠ a }, Tbar b.1 := by
        have hle : genGroup botEls ⊔ ⨆ b : { b : Fin sf.length // b ≠ a }, genGroup sf[b.1] ≤
            ((⨆ b : { b : Fin sf.length // b ≠ a }, Tbar b.1).comap mk).map
              (genGroup topEls).subtype := by
          refine sup_le (fun b hb => ?_) (iSup_le fun b g hg => ?_)
          · have hb_top : b ∈ genGroup topEls := hbot.le_of_subset htop hbsub hb
            refine ⟨⟨b, hb_top⟩, ?_, rfl⟩
            rw [SetLike.mem_coe, Subgroup.mem_comap]
            have h1 : mk ⟨b, hb_top⟩ = 1 := by
              rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hb
            rw [h1]; exact Subgroup.one_mem _
          · have hg_top : g ∈ genGroup topEls :=
              ((hsf_sub _ (List.getElem_mem _)).1.le_of_subset htop (hsf_sub _ (List.getElem_mem _)).2.2.1) hg
            refine ⟨⟨g, hg_top⟩, ?_, rfl⟩
            exact le_iSup (fun c : { b : Fin sf.length // b ≠ a } => Tbar c.1) b ⟨⟨g, hg_top⟩, hg, rfl⟩
        obtain ⟨y, hy, hyx⟩ := hle hxk
        have hy_eq : y = xT := Subtype.ext hyx
        simpa [hy_eq] using hy
      have hmk_center : mk xT ∈ Subgroup.center Q := by
        rw [Subgroup.mem_center_iff]
        intro g
        have hcomm_in : g ∈ { z : Q | mk xT * z = z * mk xT } := by
          let C_set : Subgroup Q :=
            { carrier := { z : Q | mk xT * z = z * mk xT }
              one_mem' := by simp
              mul_mem' := fun {u v} hu hv => by calc mk xT * (u * v) = (mk xT * u) * v := by group
                _ = (u * mk xT) * v := by rw [hu]
                _ = u * (mk xT * v) := by group
                _ = u * (v * mk xT) := by rw [hv]
                _ = (u * v) * mk xT := by group
              inv_mem' := fun {u} hu => by
                calc mk xT * u⁻¹ = u⁻¹ * (u * mk xT) * u⁻¹ := by group
                  _ = u⁻¹ * (mk xT * u) * u⁻¹ := by rw [hu]
                  _ = u⁻¹ * mk xT := by group }
          have hTbar_le : ∀ b : Fin sf.length, Tbar b ≤ C_set := by
            intro b z hz
            by_cases hba : b = a
            · subst hba
              -- Commutes with `Tbar b` because `mk xT ∈ ⨆ c ≠ b, Tbar c`!
              let Cb : Subgroup Q :=
                { carrier := { w : Q | w * z = z * w }
                  one_mem' := by simp
                  mul_mem' := fun {u v} hu hv => by calc (u * v) * z = u * (v * z) := by group
                    _ = u * (z * v) := by rw [hv]
                    _ = (u * z) * v := by group
                    _ = (z * u) * v := by rw [hu]
                    _ = z * (u * v) := by group
                  inv_mem' := fun {u} hu => by
                    calc u⁻¹ * z = u⁻¹ * (z * u) * u⁻¹ := by group
                      _ = u⁻¹ * (u * z) * u⁻¹ := by rw [hu]
                      _ = z * u⁻¹ := by group }
              have hle_b : ⨆ c : { c : Fin sf.length // c ≠ b }, Tbar c.1 ≤ Cb :=
                iSup_le fun c w hw => hTbar_comm c.1 b c.2 w hw z hz
              exact hle_b hmk_k
            · exact hTbar_comm a b (Ne.symm hba) (mk xT) hmk_a z hz
          have htop_le : (⊤ : Subgroup Q) ≤ C_set := by
            rw [← hTbar_join]; exact iSup_le hTbar_le
          exact htop_le trivial
        exact hcomm_in.symm
      have hmk_bot : mk xT = 1 := by
        have hmem : mk xT ∈ Tbar a ⊓ Subgroup.center Q := ⟨hmk_a, hmk_center⟩
        rw [hcenter_inf a, Subgroup.mem_bot] at hmem
        exact hmem
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk_bot
      exact hmk_bot
    · refine le_inf (hbot.le_of_subset (hsf_sub _ (List.getElem_mem _)).1 (hsf_sub _ (List.getElem_mem _)).2.1)
        le_sup_left
  -- Prove `⨅ a, (genGroup botEls ⊔ ⨆ b ≠ a, genGroup sf[b]) = genGroup botEls`
  have hK_all_inf : ⨅ a : Fin sf.length, (genGroup botEls ⊔
      ⨆ b : { b : Fin sf.length // b ≠ a }, genGroup sf[b.1]) = genGroup botEls := by
    apply le_antisymm
    · intro x hx
      have hx_top : x ∈ genGroup topEls := by
        have h0 : 0 < sf.length := List.length_pos_iff.2 hsf_ne
        have ha0 := Subgroup.mem_iInf.1 hx ⟨0, h0⟩
        exact (sup_le (hbot.le_of_subset htop hbsub) (iSup_le fun b =>
          (hsf_sub _ (List.getElem_mem _)).1.le_of_subset htop (hsf_sub _ (List.getElem_mem _)).2.2.1)) ha0
      let xT : genGroup topEls := ⟨x, hx_top⟩
      have hx_join : mk xT ∈ ⨆ a : Fin sf.length, Tbar a := hTbar_join ▸ trivial
      -- Express `mk xT` as a product `(l.map f).prod` of components `f a ∈ Tbar a`!
      have hprod_rep : ∃ f : ∀ a : Fin sf.length, Tbar a,
          mk xT = ((List.finRange sf.length).map fun a => (f a : Q)).prod := by
        let R : Subgroup Q :=
          { carrier := { q | ∃ f : ∀ a : Fin sf.length, Tbar a,
              q = ((List.finRange sf.length).map fun a => (f a : Q)).prod }
            one_mem' := ⟨fun _ => 1, by
              have hconst : ((List.finRange sf.length).map fun _ : Fin sf.length => (1 : Q)) =
                  List.replicate sf.length 1 := by
                apply List.ext_getElem (by simp)
                intro i hi _
                simp
              have h1fun : (fun a : Fin sf.length => ((1 : Tbar a) : Q)) = fun _ => 1 :=
                funext fun _ => rfl
              rw [h1fun, hconst, List.prod_replicate, one_pow]⟩
            mul_mem' := fun {q₁ q₂} ⟨f₁, h₁⟩ ⟨f₂, h₂⟩ => by
              subst h₁ h₂
              refine ⟨fun a => f₁ a * f₂ a, ?_⟩
              exact list_prod_mul_of_comm (fun a => (f₁ a : Q)) (fun a => (f₂ a : Q))
                (fun a b hab => hTbar_comm a b hab _ (f₁ a).2 _ (f₂ b).2)
                (fun a b hab => hTbar_comm a b hab _ (f₁ a).2 _ (f₁ b).2)
                (List.finRange sf.length) (List.nodup_finRange sf.length)
            inv_mem' := fun {q} ⟨f, hq⟩ => by
              -- Invert product using pairwise commutation of `f a`
              have hinv_prod : ((List.finRange sf.length).map fun a => ((f a)⁻¹ : Q)).prod *
                  ((List.finRange sf.length).map fun a => (f a : Q)).prod = 1 := by
                rw [list_prod_mul_of_comm (fun a => ((f a)⁻¹ : Q)) (fun a => (f a : Q))
                  (fun a b hab => hTbar_comm a b hab _ ((f a)⁻¹).2 _ (f b).2)
                  (fun a b hab => hTbar_comm a b hab _ ((f a)⁻¹).2 _ ((f b)⁻¹).2)
                  (List.finRange sf.length) (List.nodup_finRange sf.length)]
                have hconst : ((List.finRange sf.length).map fun _ : Fin sf.length => (1 : Q)) =
                    List.replicate sf.length 1 := by
                  apply List.ext_getElem (by simp)
                  intro i hi _
                  simp
                have hfun : (fun a : Fin sf.length => ((f a)⁻¹ : Q) * (f a : Q)) = fun _ => 1 :=
                  funext fun a => inv_mul_cancel (f a : Q)
                rw [hfun, hconst, List.prod_replicate, one_pow]
              exact ⟨fun a => (f a)⁻¹, hq ▸ inv_eq_of_mul_eq_one_left hinv_prod⟩ }
        have hle_R : ⨆ a : Fin sf.length, Tbar a ≤ R := iSup_le fun a q hq => by
          let g : ∀ b : Fin sf.length, Tbar b := fun b => if hba : b = a then ⟨q, hba ▸ hq⟩ else 1
          refine ⟨g, ?_⟩
          have h1 := list_prod_erase_eq a (fun b => (g b : Q))
            (fun b c hbc => hTbar_comm b c hbc _ (g b).2 _ (g c).2)
            (List.finRange sf.length) (List.nodup_finRange sf.length) (List.mem_finRange a)
          have her : (((List.finRange sf.length).erase a).map fun b => (g b : Q)).prod = 1 := by
            have aux : ∀ (l : List (Fin sf.length)), (∀ b ∈ l, (g b : Q) = 1) →
                (l.map fun b => (g b : Q)).prod = 1 := by
              intro l hl
              induction l with
              | nil => simp
              | cons b tl ih =>
                simp only [List.map_cons, List.prod_cons]
                rw [hl b List.mem_cons_self, one_mul]
                exact ih fun c hc => hl c (List.mem_cons_of_mem _ hc)
            exact aux _ fun b hb => by
              have hne : b ≠ a := ((List.Nodup.mem_erase_iff (List.nodup_finRange _)).1 hb).1
              simp [g, hne]
          rw [h1, her, mul_one]
          dsimp only [g]
          rw [dite_eq_left rfl]
        exact hle_R hx_join
      obtain ⟨f, hf_eq⟩ := hprod_rep
      have hf_one : ∀ a : Fin sf.length, (f a : Q) = 1 := fun a => by
        have h1 := list_prod_erase_eq a (fun b => (f b : Q))
          (fun b c hbc => hTbar_comm b c hbc _ (f b).2 _ (f c).2)
          (List.finRange sf.length) (List.nodup_finRange sf.length) (List.mem_finRange a)
        have hrest : (((List.finRange sf.length).erase a).map fun b => (f b : Q)).prod ∈
            ⨆ b : { b : Fin sf.length // b ≠ a }, Tbar b.1 := by
          have hall : ∀ l : List (Fin sf.length), (∀ b ∈ l, b ≠ a) →
              (l.map fun b => (f b : Q)).prod ∈ ⨆ b : { b : Fin sf.length // b ≠ a }, Tbar b.1 := by
            intro l hl
            induction l with
            | nil => simp only [List.map_nil, List.prod_nil]; exact Subgroup.one_mem _
            | cons b tl ih =>
              simp only [List.map_cons, List.prod_cons]
              have hba := hl b List.mem_cons_self
              exact Subgroup.mul_mem _
                (le_iSup (fun c : { c : Fin sf.length // c ≠ a } => Tbar c.1) ⟨b, hba⟩ (f b).2)
                (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))
          exact hall _ fun b hb => ((List.Nodup.mem_erase_iff (List.nodup_finRange _)).1 hb).1
        have hxa_mem := Subgroup.mem_iInf.1 hx a
        have hx_in_k : mk xT ∈ ⨆ b : { b : Fin sf.length // b ≠ a }, Tbar b.1 := by
          have hle : genGroup botEls ⊔ ⨆ b : { b : Fin sf.length // b ≠ a }, genGroup sf[b.1] ≤
              ((⨆ b : { b : Fin sf.length // b ≠ a }, Tbar b.1).comap mk).map
                (genGroup topEls).subtype := by
            refine sup_le (fun b hb => ?_) (iSup_le fun b g hg => ?_)
            · have hb_top := hbot.le_of_subset htop hbsub hb
              refine ⟨⟨b, hb_top⟩, ?_, rfl⟩
              rw [SetLike.mem_coe, Subgroup.mem_comap]
              have h0 : mk ⟨b, hb_top⟩ = 1 := by
                rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hb
              rw [h0]; exact Subgroup.one_mem _
            · have hg_top := ((hsf_sub _ (List.getElem_mem _)).1.le_of_subset htop
                (hsf_sub _ (List.getElem_mem _)).2.2.1) hg
              refine ⟨⟨g, hg_top⟩, ?_, rfl⟩
              exact le_iSup (fun c : { b : Fin sf.length // b ≠ a } => Tbar c.1) b ⟨⟨g, hg_top⟩, hg, rfl⟩
          obtain ⟨y, hy, hyx⟩ := hle hxa_mem
          have hy_eq : y = xT := Subtype.ext hyx
          simpa [hy_eq] using hy
        have hfa_in : (f a : Q) ∈ Tbar a ⊓ ⨆ b : { b : Fin sf.length // b ≠ a }, Tbar b.1 := by
          refine ⟨(f a).2, ?_⟩
          have hfeq : (f a : Q) = mk xT * ((((List.finRange sf.length).erase a).map fun b => (f b : Q)).prod)⁻¹ := by
            rw [hf_eq, h1]; group
          rw [hfeq]
          exact Subgroup.mul_mem _ hx_in_k (Subgroup.inv_mem _ hrest)
        -- And `Tbar a ⊓ ⨆ b ≠ a, Tbar b ≤ Tbar a ⊓ Subgroup.center Q = ⊥`!
        have hfa_center : (f a : Q) ∈ Subgroup.center Q := by
          rw [Subgroup.mem_center_iff]
          intro g
          let Ca : Subgroup Q :=
            { carrier := { z : Q | (f a : Q) * z = z * (f a : Q) }
              one_mem' := by simp
              mul_mem' := fun {u v} hu hv => by calc (f a : Q) * (u * v) = ((f a : Q) * u) * v := by group
                _ = (u * (f a : Q)) * v := by rw [hu]
                _ = u * ((f a : Q) * v) := by group
                _ = u * (v * (f a : Q)) := by rw [hv]
                _ = (u * v) * (f a : Q) := by group
              inv_mem' := fun {u} hu => by calc (f a : Q) * u⁻¹ = u⁻¹ * (u * (f a : Q)) * u⁻¹ := by group
                _ = u⁻¹ * ((f a : Q) * u) * u⁻¹ := by rw [hu]
                _ = u⁻¹ * (f a : Q) := by group }
          have hle_R : ⨆ b : Fin sf.length, Tbar b ≤ Ca := by
            refine iSup_le fun b z hz => ?_
            by_cases hba : b = a
            · subst hba
              let Cb : Subgroup Q :=
                { carrier := { w : Q | w * z = z * w }
                  one_mem' := by simp
                  mul_mem' := fun {u v} hu hv => by calc (u * v) * z = u * (v * z) := by group
                    _ = u * (z * v) := by rw [hv]
                    _ = (u * z) * v := by group
                    _ = (z * u) * v := by rw [hu]
                    _ = z * (u * v) := by group
                  inv_mem' := fun {u} hu => by calc u⁻¹ * z = u⁻¹ * (z * u) * u⁻¹ := by group
                    _ = u⁻¹ * (u * z) * u⁻¹ := by rw [hu]
                    _ = z * u⁻¹ := by group }
              have hle_b : ⨆ c : { c : Fin sf.length // c ≠ b }, Tbar c.1 ≤ Cb :=
                iSup_le fun c w hw => hTbar_comm c.1 b c.2 w hw z hz
              exact hle_b hfa_in.2
            · exact hTbar_comm a b (Ne.symm hba) (f a : Q) (f a).2 z hz
          rw [hTbar_join] at hle_R
          exact (hle_R trivial).symm
        have hbot_mem : (f a : Q) ∈ Tbar a ⊓ Subgroup.center Q := ⟨(f a).2, hfa_center⟩
        rw [hcenter_inf a, Subgroup.mem_bot] at hbot_mem
        exact hbot_mem
      have hmk_one : mk xT = 1 := by
        rw [hf_eq]
        have hmap1 : ((List.finRange sf.length).map fun a => (f a : Q)) =
            List.replicate sf.length 1 := by
          apply List.ext_getElem (by simp)
          intro i hi1 hi2
          simp [hf_one]
        rw [hmap1, List.prod_replicate, one_pow]
      rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk_one
      exact hmk_one
    · exact le_iInf fun _ => le_sup_left
  exact ⟨hK_inf, hK_all_inf⟩

set_option maxHeartbeats 400000 in
private theorem explicitChiefStep_nonabelian_sf {m : ℕ}
    {H_els topEls botEls T1 : List (Perm (Fin m))}
    {sf : List (List (Perm (Fin m)))}
    (hH : ExplicitSubgroup H_els H_els) (htop_sub : ExplicitSubgroup H_els topEls)
    (hbot : ExplicitSubgroup H_els botEls) (hbsub : ∀ b ∈ botEls, b ∈ topEls)
    (htop_norm : ∀ h ∈ H_els, ∀ g ∈ topEls, h * g * h⁻¹ ∈ topEls)
    (hbnorm : ∀ h ∈ H_els, ∀ b ∈ botEls, h * b * h⁻¹ ∈ botEls)
    (hmin : ∀ (K : Subgroup (Perm (Fin m))),
      genGroup botEls ≤ K → K ≤ genGroup topEls →
      (∀ h ∈ H_els, ∀ k ∈ K, h * k * h⁻¹ ∈ K) → K = genGroup botEls ∨ K = genGroup topEls)
    (hnonab : ∃ a ∈ topEls, ∃ b ∈ topEls, a * b * a⁻¹ * b⁻¹ ∉ botEls)
    (hT1_top_sub : ExplicitSubgroup topEls T1) (hT1_H : ExplicitSubgroup H_els T1)
    (hT1_bsub : ∀ b ∈ botEls, b ∈ T1)
    (hT1_norm : ∀ h ∈ topEls, ∀ x ∈ T1, h * x * h⁻¹ ∈ T1)
    (hT1_blt : botEls.length < T1.length)
    (hT1_isMin : ∀ (K : Subgroup (Perm (Fin m))),
      genGroup botEls ≤ K → K ≤ genGroup T1 →
      (∀ g ∈ topEls, ∀ k ∈ K, g * k * g⁻¹ ∈ K) → K = genGroup botEls ∨ K = genGroup T1)
    (hsf_conj_rep : ∀ L ∈ sf, ∃ h ∈ H_els, L = T1.map fun t => h * t * h⁻¹)
    (hsf_cov : ∀ X ∈ H_els.map fun h => T1.map fun t => h * t * h⁻¹,
      ∃ L ∈ sf, permListSetEq L X = true)
    (hsf_pw : List.Pairwise (fun L₁ L₂ => permListSetEq L₁ L₂ = false) sf) :
    ExplicitNonabelianStepSpec H_els topEls botEls sf := by
  have hsf_ne : sf ≠ [] := by
    intro hemp
    have hT1_conjs : (T1.map fun t => (1 : Perm (Fin m)) * t * (1 : Perm (Fin m))⁻¹) ∈
        H_els.map fun h => T1.map fun t => h * t * h⁻¹ :=
      List.mem_map.2 ⟨1, hH.2.2.1, rfl⟩
    obtain ⟨L, hL, _⟩ := hsf_cov _ hT1_conjs
    rw [hemp] at hL; cases hL
  have hsf_sub : ∀ T_a ∈ sf, ExplicitSubgroup H_els T_a ∧
      (∀ b ∈ botEls, b ∈ T_a) ∧ (∀ t ∈ T_a, t ∈ topEls) ∧
      botEls.length < T_a.length ∧
      (∀ g ∈ topEls, ∀ t ∈ T_a, g * t * g⁻¹ ∈ T_a) := by
    intro T_a hTa
    obtain ⟨h, hh, rfl⟩ := hsf_conj_rep T_a hTa
    obtain ⟨hsub_conj, hiff_conj⟩ := perm_conj_subgroup h hH hh hT1_H
    refine ⟨hsub_conj, fun b hb => ?_, fun t ht => ?_, ?_, fun g hg t ht => ?_⟩
    · have hb' : h⁻¹ * b * h ∈ T1 := hT1_bsub _ (hbnorm h⁻¹ (hH.2.2.2 h hh h hh).2 b hb)
      simpa [mul_assoc] using (hiff_conj (h⁻¹ * b * h)).2 hb'
    · rw [List.mem_map] at ht; obtain ⟨t₀, ht₀, rfl⟩ := ht
      exact htop_norm h hh t₀ (hT1_top_sub.2.1 t₀ ht₀)
    · rw [List.length_map]; exact hT1_blt
    · rw [List.mem_map] at ht; obtain ⟨t₀, ht₀, rfl⟩ := ht
      have hg' : h⁻¹ * g * h ∈ topEls := htop_norm h⁻¹ (hH.2.2.2 h hh h hh).2 g hg
      have hmul : g * (h * t₀ * h⁻¹) * g⁻¹ = h * ((h⁻¹ * g * h) * t₀ * (h⁻¹ * g * h)⁻¹) * h⁻¹ := by group
      rw [hmul]; exact (hiff_conj _).2 (hT1_norm _ hg' t₀ ht₀)
  have hsf_Hconj : ∀ (h : Perm (Fin m)), h ∈ H_els → ∀ a : Fin sf.length,
      ∃ b : Fin sf.length, ∀ t, h * t * h⁻¹ ∈ sf[b] ↔ t ∈ sf[a] := by
    intro h hh a
    obtain ⟨ha_g, hha, ha_eq⟩ := hsf_conj_rep sf[a] (List.getElem_mem _)
    have hmul_in : (T1.map fun t => (h * ha_g) * t * (h * ha_g)⁻¹) ∈
        H_els.map fun h => T1.map fun t => h * t * h⁻¹ :=
      List.mem_map.2 ⟨h * ha_g, (hH.2.2.2 h hh ha_g hha).1, rfl⟩
    obtain ⟨L, hL_sf, hL_eq⟩ := hsf_cov _ hmul_in
    obtain ⟨b, hb, rfl⟩ := List.getElem_of_mem hL_sf
    refine ⟨⟨b, hb⟩, fun t => ?_⟩
    change h * t * h⁻¹ ∈ sf[b] ↔ t ∈ sf[a]
    rw [(permListSetEq_iff sf[b] _).1 hL_eq, ha_eq]
    constructor
    · intro ht
      rw [List.mem_map] at ht
      obtain ⟨t₀, ht₀, ht_eq⟩ := ht
      have ht₀_eq : t = ha_g * t₀ * ha_g⁻¹ := by
        have h1 := congrArg (fun z => h⁻¹ * z * h) ht_eq
        simpa [mul_assoc] using h1.symm
      rw [ht₀_eq]
      exact List.mem_map.2 ⟨t₀, ht₀, rfl⟩
    · intro ht
      rw [List.mem_map] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      exact List.mem_map.2 ⟨t₀, ht₀, by group⟩
  have hsf_trans : ∀ b : Fin sf.length, ∃ h ∈ H_els,
      ∀ t, h * t * h⁻¹ ∈ sf[b] ↔ t ∈ sf[0]'(Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt) := by
    intro b
    obtain ⟨h₀, hh₀, h0_eq⟩ := hsf_conj_rep (sf[0]'(Nat.lt_of_le_of_lt (Nat.zero_le _) b.isLt)) (List.getElem_mem _)
    obtain ⟨hb, hhb, hb_eq⟩ := hsf_conj_rep sf[b] (List.getElem_mem _)
    refine ⟨hb * h₀⁻¹, (hH.2.2.2 _ hhb _ (hH.2.2.2 _ hh₀ _ hh₀).2).1, fun t => ?_⟩
    rw [h0_eq, hb_eq]
    constructor
    · intro ht
      rw [List.mem_map] at ht
      obtain ⟨t₀, ht₀, ht_eq⟩ := ht
      have ht_id : t = h₀ * t₀ * h₀⁻¹ := by
        have h1 := congrArg (fun z => h₀ * hb⁻¹ * z * (h₀ * hb⁻¹)⁻¹) ht_eq
        simpa [mul_assoc] using h1.symm
      rw [ht_id]; exact List.mem_map.2 ⟨t₀, ht₀, rfl⟩
    · intro ht
      rw [List.mem_map] at ht
      obtain ⟨t₀, ht₀, rfl⟩ := ht
      exact List.mem_map.2 ⟨t₀, ht₀, by group⟩
  have hmin_top : ∀ (a : Fin sf.length) (K : Subgroup (Perm (Fin m))),
      genGroup botEls ≤ K → K ≤ genGroup sf[a] →
      (∀ g ∈ topEls, ∀ k ∈ K, g * k * g⁻¹ ∈ K) →
      K = genGroup botEls ∨ K = genGroup sf[a] := by
    intro a K hBK hKa hKnorm
    obtain ⟨h, hh, ha_eq⟩ := hsf_conj_rep sf[a] (List.getElem_mem _)
    let K' : Subgroup (Perm (Fin m)) :=
      { carrier := { k' | h * k' * h⁻¹ ∈ K }
        one_mem' := by change h * 1 * h⁻¹ ∈ K; simp [K.one_mem]
        mul_mem' := fun {u v} hu hv => by
          change h * (u * v) * h⁻¹ ∈ K
          have hm : h * (u * v) * h⁻¹ = (h * u * h⁻¹) * (h * v * h⁻¹) := by group
          rw [hm]; exact K.mul_mem hu hv
        inv_mem' := fun {u} hu => by
          change h * u⁻¹ * h⁻¹ ∈ K
          have hi : h * u⁻¹ * h⁻¹ = (h * u * h⁻¹)⁻¹ := by group
          rw [hi]; exact K.inv_mem hu }
    have hBK' : genGroup botEls ≤ K' := fun b hb => by
      change h * b * h⁻¹ ∈ K
      exact hBK ((hbot.mem_genGroup_iff _).2 (hbnorm h hh b ((hbot.mem_genGroup_iff b).1 hb)))
    have hKT1' : K' ≤ genGroup T1 := fun k' hk' => by
      have hk_a : h * k' * h⁻¹ ∈ sf[a] := ((hsf_sub _ (List.getElem_mem _)).1.mem_genGroup_iff _).1 (hKa hk')
      rw [ha_eq, List.mem_map] at hk_a
      obtain ⟨t, ht, htk⟩ := hk_a
      have heq : k' = t := by
        have h1 := congrArg (fun z => h⁻¹ * z * h) htk
        simpa [mul_assoc] using h1.symm
      exact (hT1_H.mem_genGroup_iff k').2 (heq ▸ ht)
    have hKnorm' : ∀ g ∈ topEls, ∀ k ∈ K', g * k * g⁻¹ ∈ K' := fun g hg k hk => by
      change h * (g * k * g⁻¹) * h⁻¹ ∈ K
      have hg' : h * g * h⁻¹ ∈ topEls := htop_norm h hh g hg
      have heq : h * (g * k * g⁻¹) * h⁻¹ = (h * g * h⁻¹) * (h * k * h⁻¹) * (h * g * h⁻¹)⁻¹ := by group
      rw [heq]; exact hKnorm _ hg' _ hk
    rcases hT1_isMin K' hBK' hKT1' hKnorm' with hEq | hEq
    · left
      ext x; constructor
      · intro hx
        have hxK' : h⁻¹ * x * h ∈ K' := by change h * (h⁻¹ * x * h) * h⁻¹ ∈ K; simpa [mul_assoc] using hx
        rw [hEq, hbot.mem_genGroup_iff] at hxK'
        have hid : x = h * (h⁻¹ * x * h) * h⁻¹ := by group
        rw [hid, hbot.mem_genGroup_iff]
        exact hbnorm h hh _ hxK'
      · exact fun hx => hBK hx
    · right
      ext x; constructor
      · exact fun hx => hKa hx
      · intro hx
        have hx_a : x ∈ sf[a] := ((hsf_sub _ (List.getElem_mem _)).1.mem_genGroup_iff x).1 hx
        rw [ha_eq, List.mem_map] at hx_a
        obtain ⟨t, ht, rfl⟩ := hx_a
        have htK' : t ∈ K' := hEq ▸ (hT1_H.mem_genGroup_iff t).2 ht
        exact htK'
  have hsf_inter : ∀ (a b : Fin sf.length), a ≠ b → ∀ x ∈ sf[a], x ∈ sf[b] → x ∈ botEls := by
    intro a b hab x hxa hxb
    have hne_set : permListSetEq sf[a] sf[b] = false := by
      rcases Nat.lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · exact List.pairwise_iff_getElem.1 hsf_pw a.1 b.1 a.isLt b.isLt hlt
      · exact absurd (Fin.ext heq) hab
      · have hba := List.pairwise_iff_getElem.1 hsf_pw b.1 a.1 b.isLt a.isLt hgt
        rw [Bool.eq_false_iff]
        intro htr
        apply (Bool.eq_false_iff.1 hba)
        exact (permListSetEq_iff sf[b.1] sf[a.1]).2 fun z => ((permListSetEq_iff sf[a.1] sf[b.1]).1 htr z).symm
    have hsub_a := (hsf_sub sf[a] (List.getElem_mem a.isLt)).1
    have hsub_b := (hsf_sub sf[b] (List.getElem_mem b.isLt)).1
    have hKnorm : ∀ g ∈ topEls, ∀ k ∈ genGroup sf[a] ⊓ genGroup sf[b], g * k * g⁻¹ ∈ genGroup sf[a] ⊓ genGroup sf[b] :=
      fun g hg k ⟨hka, hkb⟩ => ⟨
        (hsub_a.mem_genGroup_iff _).2 ((hsf_sub sf[a] (List.getElem_mem a.isLt)).2.2.2.2 g hg _ ((hsub_a.mem_genGroup_iff _).1 hka)),
        (hsub_b.mem_genGroup_iff _).2 ((hsf_sub sf[b] (List.getElem_mem b.isLt)).2.2.2.2 g hg _ ((hsub_b.mem_genGroup_iff _).1 hkb))⟩
    rcases hmin_top a (genGroup sf[a] ⊓ genGroup sf[b])
        (le_inf (hbot.le_of_subset hsub_a (hsf_sub sf[a] (List.getElem_mem a.isLt)).2.1)
          (hbot.le_of_subset hsub_b (hsf_sub sf[b] (List.getElem_mem b.isLt)).2.1))
        inf_le_left hKnorm with hEq | hEq
    · exact (hbot.mem_genGroup_iff x).1 (hEq ▸ ⟨(hsub_a.mem_genGroup_iff x).2 hxa, (hsub_b.mem_genGroup_iff x).2 hxb⟩)
    · exfalso
      have hle_ab : genGroup sf[a] ≤ genGroup sf[b] := by rw [← hEq]; exact inf_le_right
      have hsub_ab : ∀ z ∈ sf[a], z ∈ sf[b] := fun z hz =>
        (hsub_b.mem_genGroup_iff z).1 (hle_ab ((hsub_a.mem_genGroup_iff z).2 hz))
      obtain ⟨ha_g, _, ha_eq⟩ := hsf_conj_rep sf[a.1] (List.getElem_mem a.isLt)
      obtain ⟨hb_g, _, hb_eq⟩ := hsf_conj_rep sf[b.1] (List.getElem_mem b.isLt)
      have hlen_eq : sf[b].length ≤ sf[a].length := by
        rw [show (sf[b] : List _) = sf[b.1] from rfl,
            show (sf[a] : List _) = sf[a.1] from rfl,
            ha_eq, hb_eq, List.length_map, List.length_map]
      have hfull := (hsub_a.eq_of_subset_of_card_le hsub_b hsub_ab hlen_eq).2
      have htr : permListSetEq sf[a] sf[b] = true := (permListSetEq_iff _ _).2 hfull
      rw [hne_set] at htr; cases htr
  have hsf_comm : ∀ (a b : Fin sf.length), a ≠ b →
      ∀ x ∈ sf[a], ∀ y ∈ sf[b], x * y * x⁻¹ * y⁻¹ ∈ botEls := by
    intro a b hab x hx y hy
    have ha := hsf_sub sf[a] (List.getElem_mem a.isLt)
    have hb := hsf_sub sf[b] (List.getElem_mem b.isLt)
    have hx_top : x ∈ topEls := ha.2.2.1 x hx
    have hy_top : y ∈ topEls := hb.2.2.1 y hy
    have h1 : x * y * x⁻¹ * y⁻¹ ∈ sf[a] := by
      have hy1 : y * x⁻¹ * y⁻¹ ∈ sf[a] := ha.2.2.2.2 y hy_top x⁻¹ (ha.1.2.2.2 x hx x hx).2
      have heq : x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) := by group
      rw [heq]; exact (ha.1.2.2.2 x hx _ hy1).1
    have h2 : x * y * x⁻¹ * y⁻¹ ∈ sf[b] := by
      have hx1 : x * y * x⁻¹ ∈ sf[b] := hb.2.2.2.2 x hx_top y hy
      exact (hb.1.2.2.2 _ hx1 y⁻¹ (hb.1.2.2.2 y hy y hy).2).1
    exact hsf_inter a b hab _ h1 h2
  have hsf_join : ⨆ a : Fin sf.length, genGroup sf[a] = genGroup topEls := by
    let J : Subgroup (Perm (Fin m)) := ⨆ a : Fin sf.length, genGroup sf[a]
    have h0 : 0 < sf.length := List.length_pos_iff.2 hsf_ne
    have hBJ : genGroup botEls ≤ J :=
      (hbot.le_of_subset (hsf_sub _ (List.getElem_mem _)).1 (hsf_sub _ (List.getElem_mem _)).2.1).trans
        (le_iSup (fun a : Fin sf.length => genGroup sf[a]) ⟨0, h0⟩)
    have hJT : J ≤ genGroup topEls := iSup_le fun a =>
      (hsf_sub _ (List.getElem_mem _)).1.le_of_subset htop_sub (hsf_sub _ (List.getElem_mem _)).2.2.1
    have hJnorm : ∀ h ∈ H_els, ∀ k ∈ J, h * k * h⁻¹ ∈ J := fun h hh k hk => by
      let CJ : Subgroup (Perm (Fin m)) :=
        { carrier := { x | h * x * h⁻¹ ∈ J }
          one_mem' := by change h * 1 * h⁻¹ ∈ J; simp [J.one_mem]
          mul_mem' := fun {u v} hu hv => by
            change h * (u * v) * h⁻¹ ∈ J
            have hm : h * (u * v) * h⁻¹ = (h * u * h⁻¹) * (h * v * h⁻¹) := by group
            rw [hm]; exact J.mul_mem hu hv
          inv_mem' := fun {u} hu => by
            change h * u⁻¹ * h⁻¹ ∈ J
            have hi : h * u⁻¹ * h⁻¹ = (h * u * h⁻¹)⁻¹ := by group
            rw [hi]; exact J.inv_mem hu }
      have hle : J ≤ CJ := by
        refine iSup_le fun a x hx => ?_
        obtain ⟨b, hba⟩ := hsf_Hconj h hh a
        have hsub_a := (hsf_sub sf[a] (List.getElem_mem a.isLt)).1
        have hsub_b := (hsf_sub sf[b] (List.getElem_mem b.isLt)).1
        have hx_a : x ∈ sf[a] := (hsub_a.mem_genGroup_iff x).1 hx
        have hx_b : h * x * h⁻¹ ∈ sf[b] := (hba x).2 hx_a
        exact le_iSup (fun c : Fin sf.length => genGroup sf[c]) b ((hsub_b.mem_genGroup_iff _).2 hx_b)
      exact hle hk
    rcases hmin J hBJ hJT hJnorm with hEq | hEq
    · exfalso
      have hT0 := hsf_sub sf[0] (List.getElem_mem h0)
      have hle_bot : genGroup sf[0] ≤ genGroup botEls := by
        rw [← hEq]; exact le_iSup (fun a : Fin sf.length => genGroup sf[a]) ⟨0, h0⟩
      have hcard := Subgroup.card_dvd_of_le hle_bot
      rw [hT0.1.card_eq, hbot.card_eq] at hcard
      have hlt0 := hT0.2.2.2.1
      have hpos_bot : 0 < botEls.length := List.length_pos_iff.2 (List.ne_nil_of_mem hbot.2.2.1)
      have := Nat.le_of_dvd hpos_bot hcard
      omega
    · exact hEq
  have hsf_simple_min : ∀ (K : Subgroup (Perm (Fin m))) (a : Fin sf.length),
      genGroup botEls ≤ K → K ≤ genGroup sf[a] →
      (∀ t ∈ sf[a], ∀ k ∈ K, t * k * t⁻¹ ∈ K) →
      K = genGroup botEls ∨ K = genGroup sf[a] := by
    intro K a hBK hKa hK_Ta
    refine hmin_top a K hBK hKa fun g hg k hk => ?_
    have hg_top : g ∈ genGroup topEls := (htop_sub.mem_genGroup_iff g).2 hg
    rw [← hsf_join] at hg_top
    let CNorm : Subgroup (Perm (Fin m)) :=
      { carrier := { u | ∀ z ∈ K, u * z * u⁻¹ ∈ K }
        one_mem' := fun z hz => by simpa using hz
        mul_mem' := fun {u v} hu hv z hz => by
          have hm : (u * v) * z * (u * v)⁻¹ = u * (v * z * v⁻¹) * u⁻¹ := by group
          rw [hm]; exact hu _ (hv z hz)
        inv_mem' := fun {u} hu z hz => by
          have hord : 0 < orderOf u := orderOf_pos u
          have hu_inv : u⁻¹ = u ^ (orderOf u - 1) := by
            have h1 := pow_orderOf_eq_one u
            rw [← Nat.sub_add_cancel hord, pow_succ'] at h1
            exact inv_eq_of_mul_eq_one_right h1
          have hpow : ∀ n : ℕ, u ^ n * z * (u ^ n)⁻¹ ∈ K := by
            intro n
            induction n with
            | zero => simpa using hz
            | succ n ihn =>
              have hs : u ^ (n + 1) * z * (u ^ (n + 1))⁻¹ = u * (u ^ n * z * (u ^ n)⁻¹) * u⁻¹ := by
                rw [pow_succ', mul_inv_rev]; group
              rw [hs]; exact hu _ ihn
          have hres := hpow (orderOf u - 1)
          rwa [← hu_inv, inv_inv] at hres }
    have hle_norm : ⨆ b : Fin sf.length, genGroup sf[b] ≤ CNorm := by
      refine iSup_le fun b => ?_
      rw [genGroup_le_iff]; intro u hu z hz
      by_cases hba : b = a
      · subst hba; exact hK_Ta u hu z hz
      · have hz_a : z ∈ sf[a] := ((hsf_sub _ (List.getElem_mem _)).1.mem_genGroup_iff z).1 (hKa hz)
        have hcm : u * z * u⁻¹ * z⁻¹ ∈ botEls := hsf_comm b a hba u hu z hz_a
        have hcmK : u * z * u⁻¹ * z⁻¹ ∈ K := hBK ((hbot.mem_genGroup_iff _).2 hcm)
        have heq : u * z * u⁻¹ = (u * z * u⁻¹ * z⁻¹) * z := by group
        rw [heq]; exact K.mul_mem hcmK hz
    exact hle_norm hg_top k hk
  obtain ⟨hinf, hall_inf⟩ := nonabelian_quot_simple_facts hH htop_sub hbot hbsub htop_norm
    hbnorm hmin hnonab hsf_ne hsf_sub hsf_inter hsf_comm hsf_Hconj hsf_join
  exact ⟨hnonab, hsf_ne, hsf_sub, hsf_comm, hsf_inter, hsf_Hconj, hsf_trans,
    hsf_simple_min, hsf_join, hinf, hall_inf⟩

theorem explicitChiefStep_spec {m : ℕ} {H_els botEls : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) (hbot : ExplicitSubgroup H_els botEls)
    (hbnorm : ∀ h ∈ H_els, ∀ b ∈ botEls, h * b * h⁻¹ ∈ botEls)
    (hlt : botEls.length < H_els.length) :
    let st := explicitChiefStep H_els botEls
    ExplicitChiefStepSpec H_els st ∧ st.botEls = botEls := by
  intro st
  set outside := H_els.filter fun x => !(decide (x ∈ botEls))
  have hout_ne : outside ≠ [] := by
    intro hemp
    have hsub : ∀ x ∈ H_els, x ∈ botEls := by
      intro x hx
      by_contra hnx
      have hmem : x ∈ outside := List.mem_filter.2 ⟨hx, by simp [hnx]⟩
      rw [hemp] at hmem; cases hmem
    have hlen : H_els.length ≤ botEls.length := by
      have hin : H_els.toFinset ⊆ botEls.toFinset := fun x hx =>
        List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
      have hc := Finset.card_le_card hin
      rwa [List.toFinset_card_of_nodup hH.1, List.toFinset_card_of_nodup hbot.1] at hc
    omega
  set cands := outside.map fun x => explicitNormalClosure H_els (x :: botEls)
  have hcands_ne : cands ≠ [] := by simp [cands, hout_ne]
  have hpick := pickMinClosure_spec botEls cands hcands_ne
  set topEls := pickMinClosure botEls cands
  have htop_mem : topEls ∈ cands := hpick.1
  rw [List.mem_map] at htop_mem
  obtain ⟨x₀, hx₀_out, hx₀_eq⟩ := htop_mem
  have hx₀_H : x₀ ∈ H_els := (List.mem_filter.1 hx₀_out).1
  have hx₀_not : x₀ ∉ botEls := by simpa using (List.mem_filter.1 hx₀_out).2
  have hx₀_nc := explicitNormalClosure_spec hH (seeds := x₀ :: botEls) fun s hm => by
    rcases List.mem_cons.1 hm with rfl | hm <;> [exact hx₀_H; exact hbot.2.1 s hm]
  rw [hx₀_eq] at hx₀_nc
  obtain ⟨htop_sub, htop_seeds, htop_norm, htop_min⟩ := hx₀_nc
  have hbsub : ∀ b ∈ botEls, b ∈ topEls := fun b hb => htop_seeds b (List.mem_cons_of_mem _ hb)
  have hx₀_top : x₀ ∈ topEls := htop_seeds x₀ List.mem_cons_self
  have hblt : botEls.length < topEls.length := by
    have hin : botEls.toFinset ⊂ topEls.toFinset := Finset.ssubset_iff_subset_ne.2
      ⟨fun b hb => List.mem_toFinset.2 (hbsub b (List.mem_toFinset.1 hb)),
       fun hEq => hx₀_not (List.mem_toFinset.1 (hEq ▸ List.mem_toFinset.2 hx₀_top))⟩
    have hlt_c := Finset.card_lt_card hin
    rwa [List.toFinset_card_of_nodup hbot.1, List.toFinset_card_of_nodup htop_sub.1] at hlt_c
  have hmin : ∀ K : Subgroup (Perm (Fin m)), genGroup botEls ≤ K → K ≤ genGroup topEls →
      (∀ h ∈ H_els, ∀ k ∈ K, h * k * h⁻¹ ∈ K) →
      K = genGroup botEls ∨ K = genGroup topEls := by
    intro K hBK hKT hKnorm
    by_cases hKeq : K = genGroup botEls
    · exact Or.inl hKeq
    · right
      have hdiff : ∃ y ∈ K, y ∉ genGroup botEls := by
        by_contra hno; push Not at hno
        exact hKeq (le_antisymm hno hBK)
      obtain ⟨y, hyK, hynot⟩ := hdiff
      have hy_top : y ∈ topEls := (htop_sub.mem_genGroup_iff y).1 (hKT hyK)
      have hy_H : y ∈ H_els := htop_sub.2.1 y hy_top
      have hy_nbot : y ∉ botEls := fun hyb => hynot ((hbot.mem_genGroup_iff y).2 hyb)
      have hy_out : y ∈ outside := List.mem_filter.2 ⟨hy_H, by simp [hy_nbot]⟩
      set candY := explicitNormalClosure H_els (y :: botEls)
      have hcandY_mem : candY ∈ cands := List.mem_map.2 ⟨y, hy_out, rfl⟩
      have hcandY_len : topEls.length ≤ candY.length := hpick.2 candY hcandY_mem
      have hy_nc := explicitNormalClosure_spec hH (seeds := y :: botEls) fun s hm => by
        rcases List.mem_cons.1 hm with rfl | hm <;> [exact hy_H; exact hbot.2.1 s hm]
      have hcandY_le_K : genGroup candY ≤ K := hy_nc.2.2.2 K
        (fun s hm => by rcases List.mem_cons.1 hm with rfl | hm <;> [exact hyK; exact hBK ((hbot.mem_genGroup_iff s).2 hm)])
        hKnorm
      have hcandY_le_top : genGroup candY ≤ genGroup topEls := hcandY_le_K.trans hKT
      have hsub_candY : ∀ z ∈ candY, z ∈ topEls := fun z hz =>
        (htop_sub.mem_genGroup_iff z).1 (hcandY_le_top ((hy_nc.1.mem_genGroup_iff z).2 hz))
      have heq_candY := (hy_nc.1.eq_of_subset_of_card_le htop_sub hsub_candY hcandY_len).1
      rw [heq_candY] at hcandY_le_K
      exact le_antisymm hKT hcandY_le_K
  have hst_top : st.topEls = topEls := by
    dsimp only [st, explicitChiefStep]; split_ifs <;> rfl
  have hst_bot : st.botEls = botEls := by
    dsimp only [st, explicitChiefStep]; split_ifs <;> rfl
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hst_bot⟩
  · simpa [hst_top] using htop_sub
  · simpa [hst_bot] using hbot
  · simpa [hst_top, hst_bot] using hbsub
  · simpa [hst_top, hst_bot] using hblt
  · simpa [hst_top] using htop_norm
  · simpa [hst_bot] using hbnorm
  · simpa [hst_top, hst_bot] using hmin
  · rw [hst_top, hst_bot]
    dsimp only [st, explicitChiefStep]
    split_ifs with hisAb
    · change (topEls.all fun a => topEls.all fun b => decide (a * b * a⁻¹ * b⁻¹ ∈ botEls)) = true at hisAb
      have hab : ∀ a ∈ topEls, ∀ b ∈ topEls, a * b * a⁻¹ * b⁻¹ ∈ botEls := by
        simpa [List.all_eq_true] using hisAb
      have hdvd_len : botEls.length ∣ topEls.length := hbot.card_dvd htop_sub hbsub
      have hbot_pos : 0 < botEls.length := List.length_pos_iff.2 (List.ne_nil_of_mem hbot.2.2.1)
      have hquot_gt1 : 1 < topEls.length / botEls.length :=
        (Nat.lt_div_iff_mul_lt' hdvd_len 1).2 (by simpa using hblt)
      set p := (topEls.length / botEls.length).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd_q : p ∣ topEls.length / botEls.length := Nat.minFac_dvd _
      let B_T : Subgroup (genGroup topEls) := (genGroup botEls).subgroupOf (genGroup topEls)
      have hB_normal : B_T.Normal := ⟨fun ⟨n, _⟩ hn ⟨g, hgT⟩ => by
        change (g * n * g⁻¹) ∈ genGroup botEls
        exact (hbot.mem_genGroup_iff _).2 (hbnorm g (htop_sub.2.1 g ((htop_sub.mem_genGroup_iff g).1 hgT))
          n ((hbot.mem_genGroup_iff n).1 hn))⟩
      have hcard_Q : Nat.card (genGroup topEls ⧸ B_T) = topEls.length / botEls.length := by
        have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup B_T
        have hB_eq : Nat.card B_T = botEls.length := by
          rw [← hbot.card_eq]
          refine Nat.card_congr
            { toFun := fun x => ⟨x.1.1, x.2⟩
              invFun := fun y => ⟨⟨y.1, hbot.le_of_subset htop_sub hbsub y.2⟩, y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [htop_sub.card_eq, hB_eq] at hmul
        exact Nat.eq_div_of_mul_eq_left (Nat.pos_iff_ne_zero.1 hbot_pos) hmul.symm
      have hp_dvd_Q : p ∣ Nat.card (genGroup topEls ⧸ B_T) := by rwa [hcard_Q]
      let : Fact p.Prime := ⟨hp⟩
      let : Fintype (genGroup topEls ⧸ B_T) := Fintype.ofFinite _
      have hp_dvd_Q' : p ∣ Fintype.card (genGroup topEls ⧸ B_T) := by
        rw [← Nat.card_eq_fintype_card]; exact hp_dvd_Q
      obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Q'
      obtain ⟨xT, hxT_q⟩ := QuotientGroup.mk'_surjective B_T q
      set x : Perm (Fin m) := xT.1
      have hx_top : x ∈ topEls := (htop_sub.mem_genGroup_iff x).1 xT.2
      have hx_not_bot : x ∉ botEls := by
        intro hxb
        have hxT_mem : xT ∈ B_T := (hbot.mem_genGroup_iff x).2 hxb
        have hq1 : q = 1 := by
          rw [← hxT_q, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
          exact hxT_mem
        rw [hq1, orderOf_one] at hq_ord
        exact hp.ne_one hq_ord.symm
      have hxp_bot : x ^ p ∈ botEls := by
        have hqp : (QuotientGroup.mk' B_T xT) ^ p = 1 := by rw [hxT_q, ← hq_ord, pow_orderOf_eq_one]
        rw [← map_pow] at hqp
        have hmem_ker : xT ^ p ∈ (QuotientGroup.mk' B_T).ker := hqp
        rw [QuotientGroup.ker_mk' B_T] at hmem_ker
        exact (hbot.mem_genGroup_iff _).1 hmem_ker
      have hmk_comm : ∀ a b : genGroup topEls,
          QuotientGroup.mk' B_T a * QuotientGroup.mk' B_T b =
            QuotientGroup.mk' B_T b * QuotientGroup.mk' B_T a := fun a b => by
        rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply, QuotientGroup.eq]
        change (a.1 * b.1)⁻¹ * (b.1 * a.1) ∈ genGroup botEls
        have ha_top := (htop_sub.mem_genGroup_iff _).1 a.2
        have hb_top := (htop_sub.mem_genGroup_iff _).1 b.2
        have heq : (a.1 * b.1)⁻¹ * (b.1 * a.1) = b.1⁻¹ * a.1⁻¹ * b.1 * a.1 := by group
        rw [heq]
        exact (hbot.mem_genGroup_iff _).2 (hab b.1⁻¹ (htop_sub.2.2.2 _ hb_top _ hb_top).2
          a.1⁻¹ (htop_sub.2.2.2 _ ha_top _ ha_top).2)
      let Kp : Subgroup (Perm (Fin m)) :=
        { carrier := { g | g ∈ genGroup topEls ∧ g ^ p ∈ genGroup botEls }
          one_mem' := ⟨(genGroup topEls).one_mem, by simp [(genGroup botEls).one_mem]⟩
          mul_mem' := fun {a b} ha hb => by
            refine ⟨(genGroup topEls).mul_mem ha.1 hb.1, ?_⟩
            set aT : genGroup topEls := ⟨a, ha.1⟩
            set bT : genGroup topEls := ⟨b, hb.1⟩
            have haq : QuotientGroup.mk' B_T aT ^ p = 1 := by
              rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact ha.2
            have hbq : QuotientGroup.mk' B_T bT ^ p = 1 := by
              rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hb.2
            have hab_pow : (QuotientGroup.mk' B_T aT * QuotientGroup.mk' B_T bT) ^ p = 1 := by
              rw [Commute.mul_pow (hmk_comm aT bT), haq, hbq, one_mul]
            rw [← map_mul, ← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hab_pow
            exact hab_pow
          inv_mem' := fun {a} ha => ⟨(genGroup topEls).inv_mem ha.1, by
            rw [inv_pow]; exact (genGroup botEls).inv_mem ha.2⟩ }
      have hKp_eq : Kp = genGroup topEls := by
        have hBK : genGroup botEls ≤ Kp := fun b hb => ⟨hbot.le_of_subset htop_sub hbsub hb,
          (genGroup botEls).pow_mem hb p⟩
        have hKT : Kp ≤ genGroup topEls := fun _ hg => hg.1
        have hKnorm : ∀ h ∈ H_els, ∀ k ∈ Kp, h * k * h⁻¹ ∈ Kp := fun h hh k hk => by
          refine ⟨(htop_sub.mem_genGroup_iff _).2 (htop_norm h hh _ ((htop_sub.mem_genGroup_iff _).1 hk.1)), ?_⟩
          rw [← conj_pow]
          exact (hbot.mem_genGroup_iff _).2 (hbnorm h hh _ ((hbot.mem_genGroup_iff _).1 hk.2))
        rcases hmin Kp hBK hKT hKnorm with hEq | hEq
        · exfalso
          have hxKp : x ∈ Kp := ⟨xT.2, (hbot.mem_genGroup_iff _).2 hxp_bot⟩
          rw [hEq, hbot.mem_genGroup_iff] at hxKp
          exact hx_not_bot hxKp
        · exact hEq
      have hpow_all : ∀ a ∈ topEls, a ^ p ∈ botEls := fun a ha =>
        (hbot.mem_genGroup_iff _).1 ((hKp_eq ▸ (htop_sub.mem_genGroup_iff a).2 ha : a ∈ Kp).2)
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
        greedyModBasis_spec hH htop_sub hbot hbsub hblt hp hab hpow_all
      have hp_le_top : p ≤ topEls.length :=
        (Nat.le_of_dvd (by omega) hp_dvd_q).trans (Nat.div_le_self _ _)
      exact ⟨hp, hp_le_top, h1, h2, h3, hab, hpow_all, h4, h5, h6, h7⟩
    · change ¬ (topEls.all fun a => topEls.all fun b => decide (a * b * a⁻¹ * b⁻¹ ∈ botEls)) = true at hisAb
      have hnonab : ∃ a ∈ topEls, ∃ b ∈ topEls, a * b * a⁻¹ * b⁻¹ ∉ botEls := by
        by_contra hno; push Not at hno
        exact hisAb (by simp [List.all_eq_true]; exact hno)
      set topOut := topEls.filter fun y => !(decide (y ∈ botEls))
      have htopOut_ne : topOut ≠ [] := by
        intro hemp
        have hsub : ∀ x ∈ topEls, x ∈ botEls := by
          intro x hx; by_contra hnx
          have hm : x ∈ topOut := List.mem_filter.2 ⟨hx, by simp [hnx]⟩
          rw [hemp] at hm; cases hm
        have hin : topEls.toFinset ⊆ botEls.toFinset := fun x hx =>
          List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
        have hc := Finset.card_le_card hin
        rw [List.toFinset_card_of_nodup htop_sub.1, List.toFinset_card_of_nodup hbot.1] at hc
        omega
      set tCands := topOut.map fun y => explicitNormalClosure topEls (y :: botEls)
      have htCands_ne : tCands ≠ [] := by simp [tCands, htopOut_ne]
      have hT1_pick := pickMinClosure_spec topEls tCands htCands_ne
      set T1 := pickMinClosure topEls tCands
      have hT1_mem : T1 ∈ tCands := hT1_pick.1
      rw [List.mem_map] at hT1_mem
      obtain ⟨y₀, hy₀_out, hy₀_eq⟩ := hT1_mem
      have hy₀_top : y₀ ∈ topEls := (List.mem_filter.1 hy₀_out).1
      have hy₀_nbot : y₀ ∉ botEls := by simpa using (List.mem_filter.1 hy₀_out).2
      have htop_refl : ExplicitSubgroup topEls topEls :=
        ⟨htop_sub.1, fun _ hx => hx, htop_sub.2.2⟩
      have hT1_nc := explicitNormalClosure_spec htop_refl (seeds := y₀ :: botEls) fun s hm => by
        rcases List.mem_cons.1 hm with rfl | hm <;> [exact hy₀_top; exact hbsub s hm]
      rw [hy₀_eq] at hT1_nc
      obtain ⟨hT1_top_sub, hT1_seeds, hT1_norm, hT1_min⟩ := hT1_nc
      have hT1_H : ExplicitSubgroup H_els T1 :=
        ⟨hT1_top_sub.1, fun x hx => htop_sub.2.1 x (hT1_top_sub.2.1 x hx),
         hT1_top_sub.2.2.1, hT1_top_sub.2.2.2⟩
      have hT1_bsub : ∀ b ∈ botEls, b ∈ T1 := fun b hb => hT1_seeds b (List.mem_cons_of_mem _ hb)
      have hy₀_T1 : y₀ ∈ T1 := hT1_seeds y₀ List.mem_cons_self
      have hT1_blt : botEls.length < T1.length := by
        have hin : botEls.toFinset ⊂ T1.toFinset := Finset.ssubset_iff_subset_ne.2
          ⟨fun b hb => List.mem_toFinset.2 (hT1_bsub b (List.mem_toFinset.1 hb)),
           fun hEq => hy₀_nbot (List.mem_toFinset.1 (hEq ▸ List.mem_toFinset.2 hy₀_T1))⟩
        have hc := Finset.card_lt_card hin
        rwa [List.toFinset_card_of_nodup hbot.1, List.toFinset_card_of_nodup hT1_H.1] at hc
      have hT1_isMin : ∀ (K : Subgroup (Perm (Fin m))),
          genGroup botEls ≤ K → K ≤ genGroup T1 →
          (∀ g ∈ topEls, ∀ k ∈ K, g * k * g⁻¹ ∈ K) →
          K = genGroup botEls ∨ K = genGroup T1 := by
        intro K hBK hKT hKnorm
        by_cases hKeq : K = genGroup botEls
        · exact Or.inl hKeq
        · right
          obtain ⟨z, hzK, hz_nb⟩ : ∃ z ∈ K, z ∉ genGroup botEls := by
            by_contra hno; push Not at hno; exact hKeq (le_antisymm hno hBK)
          have hz_T1 : z ∈ T1 := (hT1_H.mem_genGroup_iff z).1 (hKT hzK)
          have hz_top : z ∈ topEls := hT1_top_sub.2.1 z hz_T1
          have hz_nbot : z ∉ botEls := fun hzb => hz_nb ((hbot.mem_genGroup_iff z).2 hzb)
          have hz_out : z ∈ topOut := List.mem_filter.2 ⟨hz_top, by simp [hz_nbot]⟩
          set candZ := explicitNormalClosure topEls (z :: botEls)
          have hcandZ_len : T1.length ≤ candZ.length :=
            hT1_pick.2 candZ (List.mem_map.2 ⟨z, hz_out, rfl⟩)
          have hz_nc := explicitNormalClosure_spec htop_refl (seeds := z :: botEls) fun s hm => by
            rcases List.mem_cons.1 hm with rfl | hm <;> [exact hz_top; exact hbsub s hm]
          have hcandZ_le_K : genGroup candZ ≤ K := hz_nc.2.2.2 K
            (fun s hm => by rcases List.mem_cons.1 hm with rfl | hm <;> [exact hzK; exact hBK ((hbot.mem_genGroup_iff s).2 hm)])
            hKnorm
          have hcandZ_sub : ∀ w ∈ candZ, w ∈ T1 := fun w hw =>
            (hT1_H.mem_genGroup_iff w).1 (hKT (hcandZ_le_K ((hz_nc.1.mem_genGroup_iff w).2 hw)))
          have heq := (hz_nc.1.eq_of_subset_of_card_le hT1_top_sub hcandZ_sub hcandZ_len).1
          rw [heq] at hcandZ_le_K
          exact le_antisymm hKT hcandZ_le_K
      obtain ⟨hsf_in_conjs, hsf_cov, hsf_pw⟩ := dedupPermListSets_spec
        (H_els.map fun h => T1.map fun t => h * t * h⁻¹)
      refine explicitChiefStep_nonabelian_sf hH htop_sub hbot hbsub htop_norm hbnorm hmin hnonab
        hT1_top_sub hT1_H hT1_bsub hT1_norm hT1_blt hT1_isMin (fun L hL => ?_) hsf_cov hsf_pw
      obtain ⟨h, hh, hL_eq⟩ := List.mem_map.1 (hsf_in_conjs L hL)
      exact ⟨h, hh, hL_eq.symm⟩

end ChiefSeriesProofs

section ChiefSeriesAPI

/-- Full specification of the descending chief series output by `explicitChiefSeriesP`. -/
def ExplicitChiefSeriesSpec {m : ℕ} (H_els : List (Perm (Fin m)))
    (chain : List (ExplicitChiefStep m)) : Prop :=
  (∀ st ∈ chain, ExplicitChiefStepSpec H_els st) ∧
  (chain = [] → H_els.length ≤ 1) ∧
  (1 < H_els.length → chain ≠ []) ∧
  (match chain.head? with
   | none => True
   | some st0 => ∀ x, x ∈ st0.topEls ↔ x ∈ H_els) ∧
  (match chain.getLast? with
   | none => True
   | some stL => stL.botEls = [1]) ∧
  chain.IsChain (fun a b => a.botEls = b.topEls)

/-- Soundness and completeness of `explicitChiefSeriesP` whenever `H_els` is an explicit
subgroup list (`ExplicitSubgroup H_els H_els`). -/
theorem explicitChiefSeriesP_spec (O : GOracle) {m : ℕ} {H_els : List (Perm (Fin m))}
    (hH : ExplicitSubgroup H_els H_els) :
    ExplicitChiefSeriesSpec H_els ((explicitChiefSeriesP m H_els).run O) := by
  have h1_sub : ExplicitSubgroup H_els [1] :=
    ⟨List.nodup_singleton 1, fun x hx => by rw [List.mem_singleton.1 hx]; exact hH.2.2.1,
      List.mem_cons_self, fun x hx y hy => by
        rw [List.mem_singleton.1 hx, List.mem_singleton.1 hy]; simp⟩
  have h1_norm : ∀ h ∈ H_els, ∀ b ∈ ([1] : List (Perm (Fin m))), h * b * h⁻¹ ∈ ([1] : List (Perm (Fin m))) :=
    fun h _ b hb => by rw [List.mem_singleton.1 hb]; simp
  have hloop : ∀ (fuel : ℕ) (botEls : List (Perm (Fin m))) (acc : List (ExplicitChiefStep m)),
      ExplicitSubgroup H_els botEls →
      (∀ h ∈ H_els, ∀ b ∈ botEls, h * b * h⁻¹ ∈ botEls) →
      H_els.length ≤ botEls.length + fuel →
      (∀ st ∈ acc, ExplicitChiefStepSpec H_els st) →
      acc.IsChain (fun a b => a.botEls = b.topEls) →
      (∀ st0, acc.head? = some st0 → st0.topEls = botEls) →
      (acc = [] → botEls = [1]) →
      (match acc.getLast? with | none => True | some stL => stL.botEls = [1]) →
      ExplicitChiefSeriesSpec H_els (explicitChiefLoop fuel H_els botEls acc) := by
    intro fuel
    induction fuel with
    | zero =>
      intro botEls acc hbot hbnorm hlen hacc hch hhd hemp hlast
      have hbot_le : botEls.length ≤ H_els.length := by
        have hin : botEls.toFinset ⊆ H_els.toFinset := fun x hx =>
          List.mem_toFinset.2 (hbot.2.1 x (List.mem_toFinset.1 hx))
        have hc := Finset.card_le_card hin
        rwa [List.toFinset_card_of_nodup hbot.1, List.toFinset_card_of_nodup hH.1] at hc
      have heq_len : botEls.length = H_els.length := by omega
      have hfull := (hbot.eq_of_subset_of_card_le hH hbot.2.1 heq_len.ge).2
      simp only [explicitChiefLoop]
      refine ⟨hacc, fun he => ?_, fun h1 => ?_, ?_, hlast, hch⟩
      · rw [hemp he, List.length_singleton] at heq_len; omega
      · intro he
        rw [hemp he, List.length_singleton] at heq_len; omega
      · cases hhd0 : acc.head? with
        | none => trivial
        | some st0 => dsimp only; rw [hhd st0 hhd0]; exact hfull
    | succ f ih =>
      intro botEls acc hbot hbnorm hlen hacc hch hhd hemp hlast
      simp only [explicitChiefLoop]
      by_cases hdone : H_els.length ≤ botEls.length
      · simp only [hdone, ↓reduceIte]
        have hfull := (hbot.eq_of_subset_of_card_le hH hbot.2.1 hdone).2
        refine ⟨hacc, fun he => ?_, fun h1 he => ?_, ?_, hlast, hch⟩
        · rw [hemp he, List.length_singleton] at hdone; exact hdone
        · rw [hemp he, List.length_singleton] at hdone; omega
        · cases hhd0 : acc.head? with
          | none => trivial
          | some st0 => dsimp only; rw [hhd st0 hhd0]; exact hfull
      · have hlt : botEls.length < H_els.length := by omega
        obtain ⟨hst_spec, hst_bot⟩ := explicitChiefStep_spec hH hbot hbnorm hlt
        set st := explicitChiefStep H_els botEls
        have hnot_le : ¬ st.topEls.length ≤ botEls.length := by
          have := hst_spec.2.2.2.1; rw [hst_bot] at this; omega
        simp only [hdone, ↓reduceIte, hnot_le]
        have htop_sub := hst_spec.1
        have htop_norm := hst_spec.2.2.2.2.1
        have hacc' : ∀ s ∈ st :: acc, ExplicitChiefStepSpec H_els s := fun s hs => by
          rcases List.mem_cons.1 hs with rfl | hs <;> [exact hst_spec; exact hacc s hs]
        have hch' : (st :: acc).IsChain (fun a b => a.botEls = b.topEls) := by
          cases acc with
          | nil => exact List.isChain_singleton _
          | cons b tl =>
            exact List.IsChain.cons hch (fun y hy => by
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
              subst hy; exact hst_bot.trans (hhd b rfl).symm)
        have hlast' : match (st :: acc).getLast? with | none => True | some stL => stL.botEls = [1] := by
          cases acc with
          | nil => simpa [hst_bot] using hemp rfl
          | cons b tl => simpa using hlast
        have hlen' : H_els.length ≤ st.topEls.length + f := by
          have := hst_spec.2.2.2.1; rw [hst_bot] at this; omega
        exact ih st.topEls (st :: acc) htop_sub htop_norm hlen' hacc' hch'
          (fun _ h => by injection h with h'; subst h'; rfl) (fun h => by cases h) hlast'
  have hone_le : 1 ≤ H_els.length := List.length_pos_iff.2 (List.ne_nil_of_mem hH.2.2.1)
  simpa [explicitChiefSeriesP, Prog.run_bind, Prog.run_pure'] using
    hloop H_els.length [1] [] h1_sub h1_norm (by simp) (fun _ h => by cases h)
      List.IsChain.nil (fun _ h => by cases h) (fun _ => rfl) trivial

/-- Polynomial cost of `explicitChiefSeriesP` in `|H_els|` and `m`. -/
theorem cost_explicitChiefSeriesP {O : GOracle} (hO : Level0Spec O) :
    ∃ K : ℕ, ∀ (m : ℕ) (H_els : List (Perm (Fin m))),
      (explicitChiefSeriesP m H_els).cost O ≤ K * (H_els.length + m + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  have hstep := hK₀ (.prim .step)
  obtain ⟨C, hstepC⟩ : ∃ C : ℕ, O.cost (.prim .step) ≤ C ∧ 1 ≤ C :=
    ⟨K₀ * 3 ^ K₀ + 1, hstep.trans (Nat.le_add_right _ _), by omega⟩
  refine ⟨6 * C + 7, fun m H_els => ?_⟩
  set N := H_els.length + m + 2
  have hN1 : 1 ≤ N := by omega
  simp only [explicitChiefSeriesP, Prog.cost_bind, Prog.cost_pure', add_zero]
  refine (cost_stepsLinP_le O _).trans ?_
  have h1 : (H_els.length + 1) ^ 5 * (m + 1) + 1 ≤ 2 * N ^ 6 := by
    have ha : H_els.length + 1 ≤ N := by omega
    have hb : m + 1 ≤ N := by omega
    have hpow : (H_els.length + 1) ^ 5 * (m + 1) ≤ N ^ 5 * N :=
      Nat.mul_le_mul (Nat.pow_le_pow_left ha 5) hb
    have hN6 : 1 ≤ N ^ 6 := Nat.one_le_pow 6 N hN1
    rw [← pow_succ, show 5 + 1 = 6 from rfl] at hpow
    omega
  have hmul : ((H_els.length + 1) ^ 5 * (m + 1) + 1) * O.cost (.prim .step) ≤
      (2 * C) * N ^ 6 := by
    calc ((H_els.length + 1) ^ 5 * (m + 1) + 1) * O.cost (.prim .step)
        ≤ (2 * N ^ 6) * C := Nat.mul_le_mul h1 hstepC.1
      _ = (2 * C) * N ^ 6 := by ring
  exact hmul.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hN1 (by omega)))

end ChiefSeriesAPI

end GaloisGroups.E2E.Primitive

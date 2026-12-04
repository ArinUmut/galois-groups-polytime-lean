import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.OrbitGeom
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.CoordGeom3

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

noncomputable section

/-! ### 3. `extractAffGeom2?` Soundness and Completeness (`q = 2, a0 ≥ 15`) -/

private theorem zmod2Ops_ok : checkFieldOps 2 zmod2Ops = true := by decide

theorem extractAffGeom2?_sound {n a0 : ℕ} [Fintype (GaloisField 2 1)] (hn : 0 < n) (hn2 : n = 2 ^ a0)
    {G : Subgroup (Perm (Fin n))}
    {out3 : List (List (Finset (Fin n)))} (hout : Geometry.OrbitOK G out3)
    {o4 : List (List (Fin 4 ↪ Fin n))}
    (ho4_cov : ∀ t : Fin 4 ↪ Fin n, ∃ B ∈ o4, t ∈ B)
    (ho4_eq : ∀ t₁ t₂ : Fin 4 ↪ Fin n, (∃ B ∈ o4, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂)
    {ac : AffCoords n 2 a0}
    (hExt : extractAffGeom2? hn a0 out3 o4 = some ac) :
    15 ≤ a0 ∧ checkFieldOps 2 ac.ops = true ∧
    ∃ (hOps : checkFieldOps 2 ac.ops = true)
      (e : let _ : Field (FFCarrier 2 ac.ops) := ac.ops.toField hOps;
        FFCarrier 2 ac.ops ≃+* GaloisField 2 1)
      (ι : Fin n ≃ (Fin a0 → GaloisField 2 1)),
      (∀ x j, ι x j = e ⟨ac.coord x j⟩) ∧
      (∀ v, ac.uncoord v = ι.symm (fun j => e ⟨v j⟩)) ∧
      ac.coord ac.origin = (fun _ => ac.ops.zero) ∧
      Geometry.tr ι G ≤ AGammaL (GaloisField 2 1) (Fin a0 → GaloisField 2 1) ∧
      (∀ x y z : Fin a0 → GaloisField 2 1, x ≠ y → x ≠ z → y ≠ z →
        ({x, y, z} : Finset (Fin a0 → GaloisField 2 1)) ∈ Geometry.Cstar (Geometry.tr ι G) →
        AffOnLine (K := GaloisField 2 1) x y z) ∧
      (∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
        mkWFromO4 hn o4 x y z = ι.symm (ι x + ι y + ι z)) := by
  unfold extractAffGeom2? at hExt
  by_cases ha15 : a0 < 15
  · rw [ite_eq_left ha15] at hExt; cases hExt
  rw [ite_eq_right ha15] at hExt
  by_cases hcstar : Geometry.cstarNEB out3 = true
  · rw [ite_eq_left hcstar] at hExt; cases hExt
  rw [ite_eq_right hcstar] at hExt
  set o : Fin n := ⟨0, hn⟩
  set W := mkWFromO4 hn o4
  by_cases hchk : (!checksBool o W) = true
  · rw [ite_eq_left hchk] at hExt; cases hExt
  rw [ite_eq_right hchk] at hExt
  by_cases horb : (!allOrb4Preserved o4 W) = true
  · rw [ite_eq_left horb] at hExt; cases hExt
  rw [ite_eq_right horb] at hExt
  set B := greedyBasis o W
  by_cases hblen : B.length ≠ a0
  · rw [dite_eq_left hblen] at hExt; cases hExt
  rw [dite_eq_right hblen] at hExt
  have hBlen : B.length = a0 := by omega
  let uncoord0 : (Fin a0 → Fin 2) → Fin n := fun v =>
    encode o W B (fun i => if (v ⟨i.1, by omega⟩).1 == 0 then 0 else 1)
  let init : Array (Fin a0 → Fin 2) := Array.replicate n (fun _ => 0)
  let coordArr := (List.finRange n).foldl (fun (arr : Array (Fin a0 → Fin 2)) idx =>
    let v := natToVec (q := 2) (by omega) a0 idx.1
    let x := uncoord0 v
    arr.set! x.1 v) init
  let coord0 : Fin n → Fin a0 → Fin 2 := fun x => coordArr.getD x.1 (fun _ => 0)
  have hExt' : (if (!((List.finRange n).all fun x => uncoord0 (coord0 x) == x)) = true then none
      else if (!((List.finRange a0).all fun j => coord0 o j == zmod2Ops.zero)) = true then none
      else some (AffCoords.mk zmod2Ops o coord0 uncoord0)) = some ac := hExt
  by_cases hinv : (!((List.finRange n).all fun x => uncoord0 (coord0 x) == x)) = true
  · rw [ite_eq_left hinv] at hExt'; cases hExt'
  rw [ite_eq_right hinv] at hExt'
  by_cases horig : (!((List.finRange a0).all fun j => coord0 o j == zmod2Ops.zero)) = true
  · rw [ite_eq_left horig] at hExt'; cases hExt'
  rw [ite_eq_right horig] at hExt'
  obtain ⟨rfl⟩ := Option.some.inj hExt'
  have hChecks : Checks o W := fun x y z => by
    simp only [checksBool, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_finRange,
      true_implies, decide_eq_true_eq] at hchk
    exact hchk x y z
  have hPres : ∀ g ∈ G, ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      W (g x) (g y) (g z) = g (W x y z) := by
    intro g hg x y z hxy hxz hyz
    have hW := (hChecks x y z).1 hxy hyz hxz
    have ht_inj : Function.Injective ![x, y, z, W x y z] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] at hij ⊢
      · exact absurd hij hxy
      · exact absurd hij hxz
      · exact absurd hij.symm hW.1
      · exact absurd hij.symm hxy
      · exact absurd hij hyz
      · exact absurd hij.symm hW.2.1
      · exact absurd hij.symm hxz
      · exact absurd hij.symm hyz
      · exact absurd hij.symm hW.2.2.1
      · exact absurd hij hW.1
      · exact absurd hij hW.2.1
      · exact absurd hij hW.2.2.1
    let t : Fin 4 ↪ Fin n := ⟨![x, y, z, W x y z], ht_inj⟩
    let t' : Fin 4 ↪ Fin n := t.trans g.toEmbedding
    obtain ⟨orb, horb_mem, ht_in, ht'_in⟩ := (ho4_eq t t').2 ⟨g, hg, rfl⟩
    simp only [allOrb4Preserved, Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, Bool.or_eq_true,
      List.any_eq_false, beq_iff_eq] at horb
    rcases horb orb horb_mem with hnone | hall
    · exact absurd (by simp [t] : W (t 0) (t 1) (t 2) = t 3) (hnone t ht_in)
    · simpa [t', t] using hall t' ht'_in
  have hCstarEmpty : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin n)) ∉ Geometry.Cstar G := by
    intro x y z hxy hxz hyz hmem
    apply hcstar
    simp only [Geometry.cstarNEB, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨x, y, z, ⟨hxy, hxz, hyz⟩, (Geometry.lineB_iff hout x y z).2 (Or.inr (Or.inr hmem))⟩
  have hOps : checkFieldOps 2 zmod2Ops = true := zmod2Ops_ok
  let _ : Field (FFCarrier 2 zmod2Ops) := zmod2Ops.toField hOps
  obtain ⟨e⟩ := exists_ringEquiv_galoisField (p := 2) (fDeg := 1) le_rfl (by norm_num) zmod2Ops hOps
  let ρ : Fin 2 ≃ GaloisField 2 1 :=
    { toFun := fun x => e ⟨x⟩
      invFun := fun y => (e.symm y).val
      left_inv := fun x => congrArg FFCarrier.val (e.symm_apply_apply ⟨x⟩)
      right_inv := fun y => e.apply_symm_apply y }
  have hρ0 : ρ 0 = 0 := map_zero e
  have hρ1 : ρ 1 = 1 := map_one e
  have hInvL : ∀ x : Fin n, uncoord0 (coord0 x) = x := by
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at hinv
    exact hinv
  have hUnc_bij : Function.Bijective uncoord0 := by
    have hbi := encode_bijective hChecks
    let ψ : (Fin a0 → Fin 2) ≃ (Fin B.length → ZMod 2) :=
      { toFun := fun v i => if (v ⟨i.1, by omega⟩).1 == 0 then 0 else 1
        invFun := fun c j => if c ⟨j.1, by omega⟩ = 0 then 0 else 1
        left_inv := fun v => funext fun j => by
          have hfin : (⟨j.1, by omega⟩ : Fin a0) = j := Fin.ext rfl
          change (if (if (v ⟨j.1, by omega⟩).1 == 0 then (0 : ZMod 2) else 1) = 0 then (0 : Fin 2) else 1) = v j
          rw [hfin]
          match h : v j with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        right_inv := fun c => funext fun i => by
          rcases zmod2_eq_zero_or_one (c i) with hc | hc <;> simp [hc] }
    have hcomp : uncoord0 = encode o W B ∘ ψ := rfl
    rw [hcomp]; exact hbi.comp ψ.bijective
  have hInvR : Function.LeftInverse coord0 uncoord0 := fun v =>
    hUnc_bij.1 (hInvL (uncoord0 v))
  let ι : Fin n ≃ (Fin a0 → GaloisField 2 1) :=
    { toFun := fun x j => ρ (coord0 x j)
      invFun := fun v => uncoord0 (fun j => ρ.symm (v j))
      left_inv := fun x => by
        change uncoord0 (fun j => ρ.symm (ρ (coord0 x j))) = x
        simp only [Equiv.symm_apply_apply]; exact hInvL x
      right_inv := fun v => funext fun j => by
        change ρ (coord0 (uncoord0 (fun k => ρ.symm (v k))) j) = v j
        rw [hInvR (fun k => ρ.symm (v k))]; exact ρ.apply_symm_apply (v j) }
  have hOrig : coord0 o = fun _ => zmod2Ops.zero := funext fun j => by
    simp only [Bool.not_eq_true', Bool.not_eq_false, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at horig
    exact horig j
  -- Prove `ι.symm (u + v) = addW o W (ι.symm u) (ι.symm v)`.
  let toZ2 : GaloisField 2 1 → ZMod 2 := fun c => if (ρ.symm c).1 == 0 then 0 else 1
  have hK2 : ∀ c : GaloisField 2 1, c = 0 ∨ c = 1 := fun c => by
    have h01 : ρ.symm c = 0 ∨ ρ.symm c = 1 := match ρ.symm c with
      | ⟨0, _⟩ => Or.inl rfl
      | ⟨1, _⟩ => Or.inr rfl
    rcases h01 with h | h
    · left; rw [← ρ.apply_symm_apply c, h, hρ0]
    · right; rw [← ρ.apply_symm_apply c, h, hρ1]
  have htoZ2_add : ∀ a b : GaloisField 2 1, toZ2 (a + b) = toZ2 a + toZ2 b := fun a b => by
    have h11 : (1 : GaloisField 2 1) + 1 = 0 := CharTwo.add_self_eq_zero 1
    have h0' : ρ.symm 0 = 0 := by rw [← hρ0, ρ.symm_apply_apply]
    have h1' : ρ.symm 1 = 1 := by rw [← hρ1, ρ.symm_apply_apply]
    rcases hK2 a with rfl | rfl <;> rcases hK2 b with rfl | rfl <;>
      simp [toZ2, h0', h1', h11] <;> decide
  have hadd : ∀ u v : Fin a0 → GaloisField 2 1, ι.symm (u + v) = addW o W (ι.symm u) (ι.symm v) := by
    intro u v
    apply toLab_injective hChecks
    rw [toLab_addW]
    change toLab hChecks (encode o W B (fun i => toZ2 ((u + v) ⟨i.1, by omega⟩))) =
      toLab hChecks (encode o W B (fun i => toZ2 (u ⟨i.1, by omega⟩))) +
      toLab hChecks (encode o W B (fun i => toZ2 (v ⟨i.1, by omega⟩)))
    rw [toLab_encode, toLab_encode, toLab_encode, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, htoZ2_add, add_smul]
  have hW_eq : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      W x y z = ι.symm (ι x + ι y + ι z) := fun x y z hxy hxz hyz => by
    rw [hadd, hadd, ι.symm_apply_apply, ι.symm_apply_apply, ι.symm_apply_apply]
    exact ((hChecks x y z).1 hxy hyz hxz).2.2.2.2.2.2
  have hcard2 : Nat.card (GaloisField 2 1) = 2 := by
    rw [GaloisField.card 2 1 (by norm_num)]; norm_num
  have hAGL : Geometry.tr ι G ≤ AGammaL (GaloisField 2 1) (Fin a0 → GaloisField 2 1) := by
    intro π hπ
    suffices hAGLπ : π ∈ AGL (GaloisField 2 1) (Fin a0 → GaloisField 2 1) by
      obtain ⟨L, hL, b, hb⟩ := hAGLπ
      exact ⟨L, GLV_le_GammaL (GaloisField 2 1) _ hL, b, hb⟩
    apply Geometry.mem_AGL_of_planes hcard2
    intro s hs
    obtain ⟨h4, hsum⟩ := hs
    obtain ⟨u, v, w, t, huv, huw, hut, hvw, hvt, hwt, rfl⟩ := Geometry.card_eq_four h4
    obtain ⟨_, hs4⟩ := Geometry.sum_four_id huv huw hut hvw hvt hwt
    rw [hs4] at hsum
    have ht_eq : t = u + v + w := Geometry.eq_of_add_two hcard2 (by rw [add_comm]; exact hsum)
    obtain ⟨g, hg, hgg⟩ := Geometry.exists_of_mem_tr hπ
    have hπeq : ∀ a, π a = ι (g (ι.symm a)) := fun a => by rw [← hgg]; simp
    have hπt : π t = π u + π v + π w := by
      rw [hπeq, hπeq, hπeq, hπeq, ht_eq]
      have h1 := hW_eq (ι.symm u) (ι.symm v) (ι.symm w)
        (ι.symm.injective.ne huv) (ι.symm.injective.ne huw) (ι.symm.injective.ne hvw)
      simp only [Equiv.apply_symm_apply] at h1
      rw [← h1, ← hPres g hg _ _ _ (ι.symm.injective.ne huv) (ι.symm.injective.ne huw)
        (ι.symm.injective.ne hvw),
        hW_eq _ _ _ (g.injective.ne (ι.symm.injective.ne huv))
          (g.injective.ne (ι.symm.injective.ne huw)) (g.injective.ne (ι.symm.injective.ne hvw)),
        Equiv.apply_symm_apply]
    have hne : ∀ {a b : Fin a0 → GaloisField 2 1}, a ≠ b → π a ≠ π b := fun h => π.injective.ne h
    obtain ⟨hc', hs'⟩ := Geometry.sum_four_id (hne huv) (hne huw) (hne hut) (hne hvw) (hne hvt) (hne hwt)
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    exact ⟨hc', by rw [hs', hπt, Geometry.add_self_two hcard2]⟩
  refine ⟨by omega, hOps, hOps, e, ι, fun _ _ => rfl, fun v => ?_, hOrig, hAGL, ?_, hW_eq⟩
  · change uncoord0 v = uncoord0 (fun j => ρ.symm (ρ (v j)))
    simp only [Equiv.symm_apply_apply]
  · intro x y z hxy hxz hyz hcs
    have h1 := (cstar_tr_iff ι G {x, y, z}).1 hcs
    have h1' : ({ι.symm x, ι.symm y, ι.symm z} : Finset (Fin n)) ∈ Geometry.Cstar G := by
      simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using h1
    exact absurd h1' (hCstarEmpty _ _ _ (ι.symm.injective.ne hxy) (ι.symm.injective.ne hxz)
      (ι.symm.injective.ne hyz))

private theorem singlesInSortedOrb_go_spec {n : ℕ} (key : (Fin 4 ↪ Fin n) → ℕ) :
    ∀ (l : List (Fin 4 ↪ Fin n)) (curK : ℕ) (curW : Fin n) (ok : Bool)
      (acc : List (ℕ × Fin n)),
      l.Pairwise (fun a b => key a ≤ key b) →
      (∀ s ∈ l, curK ≤ key s) →
      (∀ p ∈ acc, p.1 < curK) →
      ∀ (k : ℕ) (w : Fin n),
        (k, w) ∈ singlesInSortedOrb.go key curK curW ok acc l ↔
          (k, w) ∈ acc ∨
          (k = curK ∧ w = curW ∧ ok = true ∧ ∀ s ∈ l, key s = curK → s 3 = curW) ∨
          (curK < k ∧ (∃ s ∈ l, key s = k ∧ s 3 = w) ∧ ∀ s ∈ l, key s = k → s 3 = w)
  | [], curK, curW, ok, acc, _, _, _, k, w => by
    unfold singlesInSortedOrb.go
    split_ifs with hok
    · simp only [List.mem_cons, Prod.ext_iff, List.not_mem_nil, false_and, exists_false,
        and_false, or_false, hok, true_and, true_implies]
      tauto
    · simp [hok]
  | s :: ts, curK, curW, ok, acc, hpw, hle, hacc, k, w => by
    unfold singlesInSortedOrb.go
    obtain ⟨hs_le_ts, hts_pw⟩ := List.pairwise_cons.1 hpw
    have hs_ge : curK ≤ key s := hle s List.mem_cons_self
    by_cases heq : key s == curK
    · rw [ite_eq_left heq]
      have hsk : key s = curK := beq_iff_eq.1 heq
      rw [singlesInSortedOrb_go_spec key ts curK curW (ok && (s 3 == curW)) acc hts_pw
        (fun t ht => hle t (List.mem_cons_of_mem _ ht)) hacc k w]
      constructor
      · rintro (h | ⟨rfl, rfl, hok, hall⟩ | ⟨hgt, ⟨t, ht, htk, htw⟩, hall⟩)
        · exact Or.inl h
        · simp only [Bool.and_eq_true, beq_iff_eq] at hok
          refine Or.inr (Or.inl ⟨rfl, rfl, hok.1, fun t ht htk => ?_⟩)
          rcases List.mem_cons.1 ht with rfl | ht'
          · exact hok.2
          · exact hall t ht' htk
        · refine Or.inr (Or.inr ⟨hgt, ⟨t, List.mem_cons_of_mem _ ht, htk, htw⟩, fun u hu huk => ?_⟩)
          rcases List.mem_cons.1 hu with rfl | hu'
          · omega
          · exact hall u hu' huk
      · rintro (h | ⟨rfl, rfl, hok, hall⟩ | ⟨hgt, ⟨t, ht, htk, htw⟩, hall⟩)
        · exact Or.inl h
        · refine Or.inr (Or.inl ⟨rfl, rfl, by simp [hok, hall s List.mem_cons_self hsk],
            fun t ht htk => hall t (List.mem_cons_of_mem _ ht) htk⟩)
        · rcases List.mem_cons.1 ht with rfl | ht'
          · omega
          · exact Or.inr (Or.inr ⟨hgt, ⟨t, ht', htk, htw⟩, fun u hu huk => hall u (List.mem_cons_of_mem _ hu) huk⟩)
    · rw [ite_eq_right heq]
      have hlt : curK < key s := lt_of_le_of_ne hs_ge (Ne.symm (mt beq_iff_eq.2 heq))
      let acc' := if ok then (curK, curW) :: acc else acc
      have hacc' : ∀ p ∈ acc', p.1 < key s := fun p hp => by
        dsimp only [acc'] at hp; split_ifs at hp
        · rcases List.mem_cons.1 hp with rfl | hp'
          · exact hlt
          · exact lt_trans (hacc p hp') hlt
        · exact lt_trans (hacc p hp) hlt
      rw [singlesInSortedOrb_go_spec key ts (key s) (s 3) true acc' hts_pw hs_le_ts hacc' k w]
      constructor
      · rintro (h | ⟨rfl, rfl, _, hall⟩ | ⟨hgt, ⟨t, ht, htk, htw⟩, hall⟩)
        · dsimp only [acc'] at h; split_ifs at h with hok
          · rcases List.mem_cons.1 h with hpair | h'
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
              refine Or.inr (Or.inl ⟨rfl, rfl, hok, fun t ht htk => ?_⟩)
              rcases List.mem_cons.1 ht with rfl | ht'
              · omega
              · have := hs_le_ts t ht'; omega
            · exact Or.inl h'
          · exact Or.inl h
        · refine Or.inr (Or.inr ⟨hlt, ⟨s, List.mem_cons_self, rfl, rfl⟩, fun t ht htk => ?_⟩)
          rcases List.mem_cons.1 ht with rfl | ht'
          · rfl
          · exact hall t ht' htk
        · refine Or.inr (Or.inr ⟨lt_trans hlt hgt, ⟨t, List.mem_cons_of_mem _ ht, htk, htw⟩, fun u hu huk => ?_⟩)
          rcases List.mem_cons.1 hu with rfl | hu'
          · omega
          · exact hall u hu' huk
      · rintro (h | ⟨rfl, rfl, hok, _⟩ | ⟨hgt, ⟨t, ht, htk, htw⟩, hall⟩)
        · left; dsimp only [acc']; split_ifs
          · exact List.mem_cons_of_mem _ h
          · exact h
        · left; dsimp only [acc']; rw [ite_eq_left hok]; exact List.mem_cons_self
        · rcases lt_trichotomy k (key s) with hks | rfl | hks
          · exfalso
            rcases List.mem_cons.1 ht with rfl | ht'
            · omega
            · have := hs_le_ts t ht'; omega
          · right; left
            have hsw : s 3 = w := hall s List.mem_cons_self rfl
            exact ⟨rfl, hsw.symm, rfl, fun u hu huk => (hall u (List.mem_cons_of_mem _ hu) huk).trans hsw.symm⟩
          · right; right
            rcases List.mem_cons.1 ht with rfl | ht'
            · omega
            · exact ⟨hks, ⟨t, ht', htk, htw⟩, fun u hu huk => hall u (List.mem_cons_of_mem _ hu) huk⟩

private theorem singlesInSortedOrb_spec {n : ℕ} (key : (Fin 4 ↪ Fin n) → ℕ)
    (orb : List (Fin 4 ↪ Fin n)) (k : ℕ) (w : Fin n) :
    (k, w) ∈ singlesInSortedOrb key (orb.mergeSort (fun a b => decide (key a ≤ key b))) ↔
      (∃ t ∈ orb, key t = k ∧ t 3 = w) ∧ (∀ s ∈ orb, key s = k → s 3 = w) := by
  let sorted := orb.mergeSort (fun a b => decide (key a ≤ key b))
  have hperm : sorted.Perm orb := List.mergeSort_perm orb _
  have hpw : sorted.Pairwise (fun a b => key a ≤ key b) := by
    have h1 := List.pairwise_mergeSort (le := fun a b : Fin 4 ↪ Fin n => decide (key a ≤ key b))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by rcases le_total (key a) (key b) with h | h <;> simp [h]) orb
    exact h1.imp fun h => of_decide_eq_true h
  have hiff : ∀ P : (Fin 4 ↪ Fin n) → Prop,
      ((∃ t ∈ sorted, P t) ↔ ∃ t ∈ orb, P t) ∧ ((∀ s ∈ sorted, P s) ↔ ∀ s ∈ orb, P s) := fun P =>
    ⟨⟨fun ⟨t, ht, hp⟩ => ⟨t, hperm.subset ht, hp⟩, fun ⟨t, ht, hp⟩ => ⟨t, hperm.symm.subset ht, hp⟩⟩,
     ⟨fun h s hs => h s (hperm.symm.subset hs), fun h s hs => h s (hperm.subset hs)⟩⟩
  change (k, w) ∈ singlesInSortedOrb key sorted ↔ _
  cases hs : sorted with
  | nil =>
    unfold singlesInSortedOrb
    have hperm0 : orb.Perm [] := hs ▸ hperm.symm
    have horb0 : orb = [] := hperm0.eq_nil
    subst horb0; simp
  | cons t rest =>
    unfold singlesInSortedOrb
    rw [hs] at hpw
    obtain ⟨ht_le, hrest_pw⟩ := List.pairwise_cons.1 hpw
    rw [singlesInSortedOrb_go_spec key rest (key t) (t 3) true [] hrest_pw ht_le (by simp) k w]
    simp only [List.not_mem_nil, false_or, true_and]
    rw [← (hiff (fun x => key x = k ∧ x 3 = w)).1, ← (hiff (fun x => key x = k → x 3 = w)).2, hs]
    constructor
    · rintro (⟨rfl, rfl, hall⟩ | ⟨hgt, ⟨s, hs', hsk, hsw⟩, hall⟩)
      · refine ⟨⟨t, List.mem_cons_self, rfl, rfl⟩, fun s hs' hsk => ?_⟩
        rcases List.mem_cons.1 hs' with rfl | hs''
        · rfl
        · exact hall s hs'' hsk
      · refine ⟨⟨s, List.mem_cons_of_mem _ hs', hsk, hsw⟩, fun u hu huk => ?_⟩
        rcases List.mem_cons.1 hu with rfl | hu'
        · omega
        · exact hall u hu' huk
    · rintro ⟨⟨s, hs', hsk, hsw⟩, hall⟩
      rcases lt_trichotomy k (key t) with hlt | rfl | hgt
      · exfalso
        rcases List.mem_cons.1 hs' with rfl | hs''
        · omega
        · have := ht_le s hs''; omega
      · left
        have htw : t 3 = w := hall t List.mem_cons_self rfl
        exact ⟨rfl, htw.symm, fun u hu huk => (hall u (List.mem_cons_of_mem _ hu) huk).trans htw.symm⟩
      · right
        rcases List.mem_cons.1 hs' with rfl | hs''
        · omega
        · exact ⟨hgt, ⟨s, hs'', hsk, hsw⟩, fun u hu huk => hall u (List.mem_cons_of_mem _ hu) huk⟩

theorem extractAffGeom2?_complete (hWitt : WittGeneral) (hTrans : ClassicalPolarGeneration)
    {n a0 : ℕ} (hn : 0 < n) (ha15 : 15 ≤ a0) (hn2 : n = 2 ^ a0)
    (Q : QuadraticForm (GaloisField 2 1) (Fin a0 → GaloisField 2 1))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G : Subgroup (Perm (Fin n))} (ι : Fin n ≃ (Fin a0 → GaloisField 2 1))
    (hT : VTrans (GaloisField 2 1) a0 ≤ Geometry.tr ι G)
    (hAGL : Geometry.tr ι G ≤ AGammaL (GaloisField 2 1) (Fin a0 → GaloisField 2 1))
    (hOm : OmegaV (GaloisField 2 1) (Fin a0 → GaloisField 2 1) Q ≤ Geometry.tr ι G)
    {out3 : List (List (Finset (Fin n)))} (hout : Geometry.OrbitOK G out3)
    {o4 : List (List (Fin 4 ↪ Fin n))}
    (ho4_cov : ∀ t : Fin 4 ↪ Fin n, ∃ B ∈ o4, t ∈ B)
    (ho4_eq : ∀ t₁ t₂ : Fin 4 ↪ Fin n, (∃ B ∈ o4, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂)
    (ho4_closed : ∀ B ∈ o4, ∀ t ∈ B, ∀ π ∈ G, t.trans π.toEmbedding ∈ B) :
    (∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      mkWFromO4 hn o4 x y z = ι.symm (ι x + ι y + ι z)) ∧
    ∃ ac, extractAffGeom2? hn a0 out3 o4 = some ac := by
  let K := GaloisField 2 1
  let V := Fin a0 → K
  have hcard2 : Nat.card K = 2 := by rw [GaloisField.card 2 1 (by norm_num)]; norm_num
  have hK2 : ∀ c : K, c = 0 ∨ c = 1 := fun c => Geometry.eq_zero_or_one_of_card_two hcard2 c
  have h2 : ∀ v : V, v + v = 0 := Geometry.add_self_two hcard2
  -- 1. `Cstar G = ∅`, hence `cstarNEB out3 = false`.
  have hcstarF : Geometry.cstarNEB out3 = false := by
    rw [Bool.eq_false_iff]; intro htr
    simp only [Geometry.cstarNEB, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq] at htr
    obtain ⟨x, y, z, ⟨hxy, hxz, hyz⟩, hline⟩ := htr
    have hrel := (Geometry.lineB_iff hout x y z).1 hline
    rcases hrel with rfl | rfl | hcs
    · exact hxz rfl
    · exact hyz rfl
    · have haff := (Geometry.cstar_iff_aff ι (by omega) hAGL
        (fun a b c hab hac hbc hnc =>
          orth_hmany_of_omegaV hWitt hTrans le_rfl (by omega) Q hQnd ι hT hOm hab hac hbc hnc)
        hxy hxz hyz).1 hcs
      obtain ⟨t, ht⟩ := haff
      rcases hK2 t with rfl | rfl
      · exact hxz (ι.injective (by simpa using ht)).symm
      · exact hyz (ι.injective (by simpa using ht)).symm
  -- 2. Every `g ∈ G` satisfies `ι (g x) + ι (g y) + ι (g z) = ι (g (ι⁻¹(ι x + ι y + ι z)))`.
  have hG_add3 : ∀ g ∈ G, ∀ u v w : V,
      (ι.permCongr g) (u + v + w) = (ι.permCongr g) u + (ι.permCongr g) v + (ι.permCongr g) w := by
    intro g hg u v w
    obtain ⟨L, ⟨_, hLadd, _⟩, b, hgb⟩ := hAGL (Geometry.permCongr_mem_tr hg)
    rw [hgb, hgb, hgb, hgb, hLadd, hLadd]
    calc L u + L v + L w + b = L u + L v + L w + b + (b + b) := by rw [h2, add_zero]
      _ = (L u + b) + (L v + b) + (L w + b) := by abel
  -- 3. `W := mkWFromO4 hn o4` equals `ι.symm (ι x + ι y + ι z)` on all distinct triples `(x, y, z)`.
  set W := mkWFromO4 hn o4
  have hW_eq : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      W x y z = ι.symm (ι x + ι y + ι z) := by
    intro x y z hxy hxz hyz
    let wstar : Fin n := ι.symm (ι x + ι y + ι z)
    have hwx : wstar ≠ x := fun h => hyz (ι.injective (Geometry.eq_of_add_two hcard2 (by
      have := congrArg ι h; simp only [wstar, Equiv.apply_symm_apply] at this
      have h1 := congrArg (· + ι x) this
      rw [show ι x + ι y + ι z + ι x = (ι x + ι x) + (ι y + ι z) by abel, h2, zero_add] at h1
      exact h1)))
    have hwy : wstar ≠ y := fun h => hxz (ι.injective (Geometry.eq_of_add_two hcard2 (by
      have := congrArg ι h; simp only [wstar, Equiv.apply_symm_apply] at this
      have h1 := congrArg (· + ι y) this
      rw [show ι x + ι y + ι z + ι y = (ι y + ι y) + (ι x + ι z) by abel, h2, zero_add] at h1
      exact h1)))
    have hwz : wstar ≠ z := fun h => hxy (ι.injective (Geometry.eq_of_add_two hcard2 (by
      have := congrArg ι h; simp only [wstar, Equiv.apply_symm_apply] at this
      have h1 := congrArg (· + ι z) this
      rw [show ι x + ι y + ι z + ι z = (ι x + ι y) + (ι z + ι z) by abel, h2, add_zero] at h1
      exact h1)))
    let key : (Fin 4 ↪ Fin n) → ℕ := fun t => (t 0).1 * n * n + (t 1).1 * n + (t 2).1
    let kstar : ℕ := x.1 * n * n + y.1 * n + z.1
    have hpair_lt : ∀ a b : Fin n, a.1 * n + b.1 < n * n := fun a b => by
      calc a.1 * n + b.1 < a.1 * n + n := Nat.add_lt_add_left b.2 _
        _ = (a.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n a.2
    have hkstar_lt : kstar < n * n * n := by
      calc kstar = x.1 * (n * n) + (y.1 * n + z.1) := by dsimp only [kstar]; ring
        _ < x.1 * (n * n) + n * n := Nat.add_lt_add_left (hpair_lt y z) _
        _ = (x.1 + 1) * (n * n) := by ring
        _ ≤ n * (n * n) := Nat.mul_le_mul_right (n * n) x.2
        _ = n * n * n := by ring
    have hkey_eq : ∀ t : Fin 4 ↪ Fin n, key t = kstar ↔ t 0 = x ∧ t 1 = y ∧ t 2 = z := fun t => by
      constructor
      · intro hk
        have hlt_t := hpair_lt (t 1) (t 2)
        have hlt_yz := hpair_lt y z
        have hkey_rw : (t 0).1 * (n * n) + ((t 1).1 * n + (t 2).1) = x.1 * (n * n) + (y.1 * n + z.1) := by
          dsimp only [key, kstar] at hk; linarith
        have ht0 : (t 0).1 = x.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : ((t 0).1 + 1) * (n * n) ≤ x.1 * (n * n) := Nat.mul_le_mul_right _ hlt
            have : (t 0).1 * (n * n) + ((t 1).1 * n + (t 2).1) < ((t 0).1 + 1) * (n * n) := by
              rw [add_mul, one_mul]; exact Nat.add_lt_add_left hlt_t _
            omega
          · have h1 : (x.1 + 1) * (n * n) ≤ (t 0).1 * (n * n) := Nat.mul_le_mul_right _ hgt
            have : x.1 * (n * n) + (y.1 * n + z.1) < (x.1 + 1) * (n * n) := by
              rw [add_mul, one_mul]; exact Nat.add_lt_add_left hlt_yz _
            omega
        have hk' : (t 1).1 * n + (t 2).1 = y.1 * n + z.1 := by rw [ht0] at hkey_rw; omega
        have ht1 : (t 1).1 = y.1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : ((t 1).1 + 1) * n ≤ y.1 * n := Nat.mul_le_mul_right _ hlt
            have : (t 1).1 * n + (t 2).1 < ((t 1).1 + 1) * n := by
              rw [add_mul, one_mul]; exact Nat.add_lt_add_left (t 2).2 _
            omega
          · have h1 : (y.1 + 1) * n ≤ (t 1).1 * n := Nat.mul_le_mul_right _ hgt
            have : y.1 * n + z.1 < (y.1 + 1) * n := by
              rw [add_mul, one_mul]; exact Nat.add_lt_add_left z.2 _
            omega
        have ht2 : (t 2).1 = z.1 := by rw [ht1] at hk'; omega
        exact ⟨Fin.ext ht0, Fin.ext ht1, Fin.ext ht2⟩
      · rintro ⟨h0, h1, h2'⟩; simp [key, kstar, h0, h1, h2']
    have htstar_inj : Function.Injective ![x, y, z, wstar] := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three] at hij ⊢
      · exact absurd hij hxy
      · exact absurd hij hxz
      · exact absurd hij.symm hwx
      · exact absurd hij.symm hxy
      · exact absurd hij hyz
      · exact absurd hij.symm hwy
      · exact absurd hij.symm hxz
      · exact absurd hij.symm hyz
      · exact absurd hij.symm hwz
      · exact absurd hij hwx
      · exact absurd hij hwy
      · exact absurd hij hwz
    let tstar : Fin 4 ↪ Fin n := ⟨![x, y, z, wstar], htstar_inj⟩
    obtain ⟨orbStar, horbStar_mem, htstar_in⟩ := ho4_cov tstar
    have hsing_only : ∀ orb ∈ o4, ∀ w : Fin n,
        (kstar, w) ∈ singlesInSortedOrb key (orb.mergeSort (fun a b => decide (key a ≤ key b))) →
          w = wstar := by
      intro orb horb w hmem
      obtain ⟨⟨t, ht_in, htk, htw⟩, hall⟩ := (singlesInSortedOrb_spec key orb kstar w).1 hmem
      obtain ⟨ht0, ht1, ht2⟩ := (hkey_eq t).1 htk
      by_contra hne
      have hw_ne_x : w ≠ x := fun h => by
        have := t.injective (show t 3 = t 0 by rw [htw, h, ht0]); exact absurd this (by decide)
      have hw_ne_y : w ≠ y := fun h => by
        have := t.injective (show t 3 = t 1 by rw [htw, h, ht1]); exact absurd this (by decide)
      have hw_ne_z : w ≠ z := fun h => by
        have := t.injective (show t 3 = t 2 by rw [htw, h, ht2]); exact absurd this (by decide)
      have hw_ne_sum : ι w ≠ ι x + ι y + ι z := fun h => hne (ι.injective (by
        rw [h]; simp [wstar]))
      obtain ⟨g, hg, hgx, hgy, hgz, hgw⟩ := orth_two_stab_move hWitt hTrans (by omega) Q hQnd ι
        hT hOm hw_ne_x hw_ne_y hw_ne_z hw_ne_sum
      let s : Fin 4 ↪ Fin n := t.trans g.toEmbedding
      have hs_in : s ∈ orb := ho4_closed orb horb t ht_in g hg
      have hsk : key s = kstar := (hkey_eq s).2 ⟨by simp [s, ht0, hgx], by simp [s, ht1, hgy],
        by simp [s, ht2, hgz]⟩
      have hsw := hall s hs_in hsk
      exact hgw (by simpa [s, htw] using hsw)
    have hsing_hit : (kstar, wstar) ∈
        singlesInSortedOrb key (orbStar.mergeSort (fun a b => decide (key a ≤ key b))) := by
      refine (singlesInSortedOrb_spec key orbStar kstar wstar).2 ⟨⟨tstar, htstar_in,
        (hkey_eq tstar).2 ⟨rfl, rfl, rfl⟩, rfl⟩, fun s hs_in hsk => ?_⟩
      obtain ⟨hs0, hs1, hs2⟩ := (hkey_eq s).1 hsk
      obtain ⟨g, hg, hgs⟩ := (ho4_eq tstar s).1 ⟨orbStar, horbStar_mem, htstar_in, hs_in⟩
      have hgx : g x = x := by have := congrArg (fun f : Fin 4 ↪ Fin n => f 0) hgs; simpa [tstar, hs0] using this
      have hgy : g y = y := by have := congrArg (fun f : Fin 4 ↪ Fin n => f 1) hgs; simpa [tstar, hs1] using this
      have hgz : g z = z := by have := congrArg (fun f : Fin 4 ↪ Fin n => f 2) hgs; simpa [tstar, hs2] using this
      have hgw : g wstar = s 3 := by have := congrArg (fun f : Fin 4 ↪ Fin n => f 3) hgs; simpa [tstar] using this
      rw [← hgw]
      have hfix := hG_add3 g hg (ι x) (ι y) (ι z)
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hfix
      rw [hgx, hgy, hgz] at hfix
      exact ι.injective (by simpa [wstar] using hfix)
    -- Track slot `kstar` across `o4.foldl` inside `mkWFromO4`.
    let dflt : Fin n := ⟨0, hn⟩
    let innerStep : Array (Nat × Fin n) → (ℕ × Fin n) → Array (Nat × Fin n) := fun arr2 p =>
      if p.1 < arr2.size then
        let st := arr2.getD p.1 (0, dflt)
        if st.1 == 0 then arr2.set! p.1 (1, p.2)
        else if st.1 == 1 && st.2 != p.2 then arr2.set! p.1 (2, p.2)
        else arr2
      else arr2
    have hInner : ∀ (sing : List (ℕ × Fin n)) (arr : Array (Nat × Fin n)),
        arr.size = n * n * n →
        ((arr.getD kstar (0, dflt)).1 = 0 ∨ arr.getD kstar (0, dflt) = (1, wstar)) →
        (∀ w, (kstar, w) ∈ sing → w = wstar) →
        let out := sing.foldl innerStep arr
        out.size = n * n * n ∧
        ((out.getD kstar (0, dflt)).1 = 0 ∨ out.getD kstar (0, dflt) = (1, wstar)) ∧
        (arr.getD kstar (0, dflt) = (1, wstar) ∨ (kstar, wstar) ∈ sing →
          out.getD kstar (0, dflt) = (1, wstar)) := by
      intro sing
      induction sing with
      | nil =>
        intro arr hsz hst _
        exact ⟨hsz, hst, fun h => h.resolve_right (by simp)⟩
      | cons p ps ih =>
        intro arr hsz hst honly
        simp only [List.foldl_cons]
        have hsz1 : (innerStep arr p).size = n * n * n := by
          dsimp only [innerStep]; split_ifs <;> simp only [Array.set!, Array.size_setIfInBounds, hsz]
        have hst1 : ((innerStep arr p).getD kstar (0, dflt)).1 = 0 ∨
            (innerStep arr p).getD kstar (0, dflt) = (1, wstar) := by
          by_cases hpk : p.1 = kstar
          · have hpw : p.2 = wstar := honly p.2 (by rw [← hpk]; exact List.mem_cons_self)
            dsimp only [innerStep]
            rw [hpk, hsz, ite_eq_left hkstar_lt]
            rcases hst with h0 | h1
            · rw [show (arr.getD kstar (0, dflt)).1 == 0 from beq_iff_eq.2 h0]
              simp only [↓reduceIte]
              rw [getD_set!_self _ _ _ _ (by rw [hsz]; exact hkstar_lt), hpw]
              exact Or.inr rfl
            · rw [h1, hpw]; simp [h1]
          · dsimp only [innerStep]
            split_ifs
            · rw [getD_set!_ne _ _ _ _ _ hpk]; exact hst
            · rw [getD_set!_ne _ _ _ _ _ hpk]; exact hst
            · exact hst
            · exact hst
        have hhit1 : arr.getD kstar (0, dflt) = (1, wstar) ∨ p = (kstar, wstar) →
            (innerStep arr p).getD kstar (0, dflt) = (1, wstar) := by
          intro h
          by_cases hpk : p.1 = kstar
          · have hpw : p.2 = wstar := honly p.2 (by rw [← hpk]; exact List.mem_cons_self)
            dsimp only [innerStep]; rw [hpk, hsz, ite_eq_left hkstar_lt]
            rcases hst with h0 | h1
            · rw [show (arr.getD kstar (0, dflt)).1 == 0 from beq_iff_eq.2 h0]
              simp only [↓reduceIte]
              rw [getD_set!_self _ _ _ _ (by rw [hsz]; exact hkstar_lt), hpw]
            · rw [h1, hpw]; simp [h1]
          · rcases h with h1 | hp_eq
            · dsimp only [innerStep]
              split_ifs
              · rw [getD_set!_ne _ _ _ _ _ hpk]; exact h1
              · rw [getD_set!_ne _ _ _ _ _ hpk]; exact h1
              · exact h1
              · exact h1
            · exact absurd (congrArg Prod.fst hp_eq) hpk
        obtain ⟨hs2, hst2, hhit2⟩ := ih (innerStep arr p) hsz1 hst1
          (fun w hw => honly w (List.mem_cons_of_mem _ hw))
        refine ⟨hs2, hst2, fun h => hhit2 ?_⟩
        rcases h with h1 | hmem
        · exact Or.inl (hhit1 (Or.inl h1))
        · rcases List.mem_cons.1 hmem with rfl | hps
          · exact Or.inl (hhit1 (Or.inr rfl))
          · exact Or.inr hps
    let outerStep : Array (Nat × Fin n) → List (Fin 4 ↪ Fin n) → Array (Nat × Fin n) := fun arr orb =>
      (singlesInSortedOrb key (orb.mergeSort (fun a b => decide (key a ≤ key b)))).foldl innerStep arr
    have hOuter : ∀ (orbs : List (List (Fin 4 ↪ Fin n))) (arr : Array (Nat × Fin n)),
        (∀ orb ∈ orbs, orb ∈ o4) →
        arr.size = n * n * n →
        ((arr.getD kstar (0, dflt)).1 = 0 ∨ arr.getD kstar (0, dflt) = (1, wstar)) →
        let out := orbs.foldl outerStep arr
        out.size = n * n * n ∧
        ((out.getD kstar (0, dflt)).1 = 0 ∨ out.getD kstar (0, dflt) = (1, wstar)) ∧
        (arr.getD kstar (0, dflt) = (1, wstar) ∨ orbStar ∈ orbs →
          out.getD kstar (0, dflt) = (1, wstar)) := by
      intro orbs
      induction orbs with
      | nil =>
        intro arr _ hsz hst
        exact ⟨hsz, hst, fun h => h.resolve_right (by simp)⟩
      | cons orb rest ih =>
        intro arr hsub hsz hst
        simp only [List.foldl_cons]
        obtain ⟨hsz1, hst1, hhit1⟩ := hInner _ arr hsz hst
          (hsing_only orb (hsub orb List.mem_cons_self))
        obtain ⟨hsz2, hst2, hhit2⟩ := ih (outerStep arr orb)
          (fun o' ho' => hsub o' (List.mem_cons_of_mem _ ho')) hsz1 hst1
        refine ⟨hsz2, hst2, fun h => hhit2 ?_⟩
        rcases h with h1 | hmem
        · exact Or.inl (hhit1 (Or.inl h1))
        · rcases List.mem_cons.1 hmem with rfl | hrest
          · exact Or.inl (hhit1 (Or.inr hsing_hit))
          · exact Or.inr hrest
    obtain ⟨hszF, _, hhitF⟩ := hOuter o4 (Array.replicate (n * n * n) (0, dflt))
      (fun _ h => h) (by simp) (Or.inl (by simp [Array.getD]))
    have hval := hhitF (Or.inr horbStar_mem)
    change ((o4.foldl outerStep (Array.replicate (n * n * n) (0, dflt))).map Prod.snd).getD kstar dflt = wstar
    have hltF : kstar < (o4.foldl outerStep (Array.replicate (n * n * n) (0, dflt))).size := by
      rw [hszF]; exact hkstar_lt
    have hmap_getD : ((o4.foldl outerStep (Array.replicate (n * n * n) (0, dflt))).map Prod.snd).getD kstar dflt =
        ((o4.foldl outerStep (Array.replicate (n * n * n) (0, dflt))).getD kstar (0, dflt)).2 := by
      simp [Array.getD, hltF]
    rw [hmap_getD, hval]
  -- 4. `Checks o W` holds by char-2 addition (identical to `checks_of_AGL`).
  let o : Fin n := ⟨0, hn⟩
  have hChecks : Checks o W := by
    let F : Fin n → Fin n → Fin n → Fin n := fun x y z => ι.symm (ι x + ι y + ι z)
    have hadd : ∀ x y : Fin n, addW o W x y = F o x y := by
      intro x y; unfold addW
      by_cases hxy : x = y
      · subst hxy; simp only [if_true, F]; rw [add_assoc, h2, add_zero, Equiv.symm_apply_apply]
      by_cases hxo : x = o
      · subst hxo; simp only [hxy, if_false, if_true, F]; rw [h2, zero_add, Equiv.symm_apply_apply]
      by_cases hyo : y = o
      · subst hyo; simp only [hxy, hxo, ite_false, ite_true, F]
        rw [show ι o + ι x + ι o = ι x + (ι o + ι o) by abel, h2, add_zero, Equiv.symm_apply_apply]
      simp only [hxy, hxo, hyo, ite_false]
      exact hW_eq o x y (Ne.symm hxo) (Ne.symm hyo) hxy
    have hassoc : ∀ x y z : Fin n, addW o W (addW o W x y) z = F x y z := by
      intro x y z; rw [hadd, hadd]; simp only [F, Equiv.apply_symm_apply]; congr 1
      rw [show ι o + (ι o + ι x + ι y) + ι z = (ι o + ι o) + (ι x + ι y + ι z) by abel, h2, zero_add]
    intro x y z
    refine ⟨fun hxy hyz hxz => ?_, ?_, ?_⟩
    · have hwx : W x y z ≠ x := fun h => hyz (ι.injective (Geometry.eq_of_add_two hcard2 (by
        rw [hW_eq x y z hxy hxz hyz] at h
        have := congrArg ι h; simp only [Equiv.apply_symm_apply] at this
        have h1 := congrArg (· + ι x) this
        rw [show ι x + ι y + ι z + ι x = (ι x + ι x) + (ι y + ι z) by abel, h2, zero_add] at h1
        exact h1)))
      have hwy : W x y z ≠ y := fun h => hxz (ι.injective (Geometry.eq_of_add_two hcard2 (by
        rw [hW_eq x y z hxy hxz hyz] at h
        have := congrArg ι h; simp only [Equiv.apply_symm_apply] at this
        have h1 := congrArg (· + ι y) this
        rw [show ι x + ι y + ι z + ι y = (ι y + ι y) + (ι x + ι z) by abel, h2, zero_add] at h1
        exact h1)))
      have hwz : W x y z ≠ z := fun h => hxy (ι.injective (Geometry.eq_of_add_two hcard2 (by
        rw [hW_eq x y z hxy hxz hyz] at h
        have := congrArg ι h; simp only [Equiv.apply_symm_apply] at this
        have h1 := congrArg (· + ι z) this
        rw [show ι x + ι y + ι z + ι z = (ι x + ι y) + (ι z + ι z) by abel, h2, add_zero] at h1
        exact h1)))
      refine ⟨hwx, hwy, hwz, ?_, ?_, ?_, ?_⟩
      · rw [hW_eq x y z hxy hxz hyz, hW_eq y x z (Ne.symm hxy) hyz hxz, add_comm (ι x) (ι y)]
      · rw [hW_eq x y z hxy hxz hyz, hW_eq x z y hxz hxy (Ne.symm hyz), add_assoc, add_comm (ι y), ← add_assoc]
      · rw [hW_eq x y (W x y z) hxy (Ne.symm hwx) (Ne.symm hwy), hW_eq x y z hxy hxz hyz,
          Equiv.apply_symm_apply, show ι x + ι y + (ι x + ι y + ι z) = (ι x + ι x) + (ι y + ι y) + ι z by abel,
          h2, h2, zero_add, zero_add, Equiv.symm_apply_apply]
      · rw [hassoc, hW_eq x y z hxy hxz hyz]
    · rw [hassoc, hadd, hadd]; simp only [F, Equiv.apply_symm_apply]; congr 1
      rw [show ι o + ι x + (ι o + ι y + ι z) = (ι o + ι o) + (ι x + ι y + ι z) by abel, h2, zero_add]
    · rw [hadd, hadd]; simp only [F]; rw [add_assoc, add_comm (ι x), ← add_assoc]
  have hChecksB : checksBool o W = true := by
    simp only [checksBool, List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    exact hChecks
  -- 5. `allOrb4Preserved o4 W = true`.
  have hPresB : allOrb4Preserved o4 W = true := by
    simp only [allOrb4Preserved, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      List.any_eq_false, beq_iff_eq]
    intro orb horb
    by_cases hex : ∃ t ∈ orb, W (t 0) (t 1) (t 2) = t 3
    · right
      obtain ⟨t, ht_in, htw⟩ := hex
      intro s hs_in
      obtain ⟨g, hg, hgs⟩ := (ho4_eq t s).1 ⟨orb, horb, ht_in, hs_in⟩
      have hs0 : s 0 = g (t 0) := (congrArg (fun f : Fin 4 ↪ Fin n => f 0) hgs).symm
      have hs1 : s 1 = g (t 1) := (congrArg (fun f : Fin 4 ↪ Fin n => f 1) hgs).symm
      have hs2 : s 2 = g (t 2) := (congrArg (fun f : Fin 4 ↪ Fin n => f 2) hgs).symm
      have hs3 : s 3 = g (t 3) := (congrArg (fun f : Fin 4 ↪ Fin n => f 3) hgs).symm
      have ht01 : t 0 ≠ t 1 := t.injective.ne (by decide)
      have ht02 : t 0 ≠ t 2 := t.injective.ne (by decide)
      have ht12 : t 1 ≠ t 2 := t.injective.ne (by decide)
      rw [hs0, hs1, hs2, hs3, ← htw,
        hW_eq _ _ _ (g.injective.ne ht01) (g.injective.ne ht02) (g.injective.ne ht12),
        hW_eq _ _ _ ht01 ht02 ht12]
      have hga := hG_add3 g hg (ι (t 0)) (ι (t 1)) (ι (t 2))
      simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply] at hga
      exact ι.injective (by simpa using hga.symm)
    · left; push Not at hex; exact hex
  -- 6. `B.length = a0` and `coordArr` fills every `x : Fin n` with its exact inverse under `uncoord0`.
  set B := greedyBasis o W
  have hBlen : B.length = a0 := by
    have hpow : 2 ^ a0 = 2 ^ (greedyBasis o W).length := hn2.symm.trans (greedyBasis_spec hChecks).2
    exact (Nat.pow_right_injective (by norm_num) hpow).symm
  let uncoord0 : (Fin a0 → Fin 2) → Fin n := fun v =>
    encode o W B (fun i => if (v ⟨i.1, by omega⟩).1 == 0 then 0 else 1)
  have hUnc_bij : Function.Bijective uncoord0 := by
    have hbi := encode_bijective hChecks
    let ψ : (Fin a0 → Fin 2) ≃ (Fin B.length → ZMod 2) :=
      { toFun := fun v i => if (v ⟨i.1, by omega⟩).1 == 0 then 0 else 1
        invFun := fun c j => if c ⟨j.1, by omega⟩ = 0 then 0 else 1
        left_inv := fun v => funext fun j => by
          have hfin : (⟨j.1, by omega⟩ : Fin a0) = j := Fin.ext rfl
          change (if (if (v ⟨j.1, by omega⟩).1 == 0 then (0 : ZMod 2) else 1) = 0 then (0 : Fin 2) else 1) = v j
          rw [hfin]
          match h : v j with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        right_inv := fun c => funext fun i => by
          rcases zmod2_eq_zero_or_one (c i) with hc | hc <;> simp [hc] }
    exact hbi.comp ψ.bijective
  let fillStep : Array (Fin a0 → Fin 2) → Fin n → Array (Fin a0 → Fin 2) := fun arr idx =>
    let v := natToVec (q := 2) (by omega) a0 idx.1
    arr.set! (uncoord0 v).1 v
  have hFill : ∀ (l : List (Fin n)) (arr : Array (Fin a0 → Fin 2)),
      arr.size = n →
      (∀ x : Fin n, (∃ idx ∈ l, uncoord0 (natToVec (q := 2) (by omega) a0 idx.1) = x) →
        uncoord0 ((l.foldl fillStep arr).getD x.1 (fun _ => 0)) = x) := by
    have hAux : ∀ (l : List (Fin n)) (arr : Array (Fin a0 → Fin 2)),
        arr.size = n →
        let out := l.foldl fillStep arr
        out.size = n ∧
        (∀ x : Fin n, (∃ idx ∈ l, uncoord0 (natToVec (q := 2) (by omega) a0 idx.1) = x) →
          uncoord0 (out.getD x.1 (fun _ => 0)) = x) ∧
        (∀ x : Fin n, uncoord0 (arr.getD x.1 (fun _ => 0)) = x →
          uncoord0 (out.getD x.1 (fun _ => 0)) = x) := by
      intro l
      induction l with
      | nil =>
        intro arr hsz; exact ⟨hsz, fun _ ⟨_, hi, _⟩ => by simp at hi, fun _ h => h⟩
      | cons idx rest ih =>
        intro arr hsz
        simp only [List.foldl_cons]
        set v := natToVec (q := 2) (by omega) a0 idx.1
        have hsz1 : (fillStep arr idx).size = n := by
          simp [fillStep, Array.set!, Array.setIfInBounds, hsz]
        obtain ⟨hsz2, hrest, hpres⟩ := ih (fillStep arr idx) hsz1
        refine ⟨hsz2, fun x ⟨j, hj, hjx⟩ => ?_, fun x hx => ?_⟩
        · rcases List.mem_cons.1 hj with rfl | hjr
          · apply hpres x
            dsimp only [fillStep]
            rw [hjx, getD_set!_self _ _ _ _ (by omega)]; exact hjx
          · exact hrest x ⟨j, hjr, hjx⟩
        · apply hpres x
          dsimp only [fillStep]
          by_cases heq : (uncoord0 v).1 = x.1
          · rw [heq, getD_set!_self _ _ _ _ (by omega)]; exact Fin.ext heq
          · rw [getD_set!_ne _ _ _ _ _ heq]; exact hx
    intro l arr hsz; exact (hAux l arr hsz).2.1
  let coordArr := (List.finRange n).foldl fillStep (Array.replicate n (fun _ => 0))
  let coord : Fin n → Fin a0 → Fin 2 := fun x => coordArr.getD x.1 (fun _ => 0)
  have hInv : ∀ x : Fin n, uncoord0 (coord x) = x := fun x => by
    obtain ⟨v, hv⟩ := hUnc_bij.2 x
    have hidx_lt : vecToNat 2 a0 v < n := by rw [hn2]; exact vecToNat_lt (by omega) v
    refine hFill (List.finRange n) (Array.replicate n (fun _ => 0)) (by simp) x
      ⟨⟨vecToNat 2 a0 v, hidx_lt⟩, List.mem_finRange _, ?_⟩
    rw [natToVec_vecToNat (by omega) v]; exact hv
  have hInvB : ((List.finRange n).all fun x => uncoord0 (coord x) == x) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]; exact hInv
  have hOrig0 : uncoord0 (fun _ => 0) = o := by
    apply toLab_injective hChecks
    change toLab hChecks (encode o W B (fun _ => 0)) = toLab hChecks o
    rw [toLab_encode, toLab_o]; simp
  have hOrig : ∀ j : Fin a0, coord o j = zmod2Ops.zero := fun j => by
    have hEq : coord o = fun _ => 0 := hUnc_bij.1 ((hInv o).trans hOrig0.symm)
    rw [hEq]; rfl
  have hOrigB : ((List.finRange a0).all fun j => coord o j == zmod2Ops.zero) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]; exact hOrig
  refine ⟨hW_eq, ⟨zmod2Ops, o, coord, uncoord0⟩, ?_⟩
  unfold extractAffGeom2?
  rw [ite_eq_right (by omega : ¬ a0 < 15), ite_eq_right (by simp [hcstarF])]
  change (if (!checksBool o W) = true then none
      else if (!allOrb4Preserved o4 W) = true then none
      else if _hLen : B.length ≠ a0 then none
      else if (!((List.finRange n).all fun x => uncoord0 (coord x) == x)) = true then none
      else if (!((List.finRange a0).all fun j => coord o j == zmod2Ops.zero)) = true then none
      else some (AffCoords.mk zmod2Ops o coord uncoord0)) = some (AffCoords.mk zmod2Ops o coord uncoord0)
  rw [ite_eq_right (by simp [hChecksB]), ite_eq_right (by simp [hPresB]),
    dite_eq_right (by omega : ¬ B.length ≠ a0),
    ite_eq_right (by simp [hInvB]), ite_eq_right (by simp [hOrigB])]

/-! ### 4. `tupleOrbFastP_block_closed`, `g0OrbitOf_spec`, and `candidateOrbits_spec` -/

section TupleOrbClosed
open GaloisGroups.E2E.Core

theorem tupleOrbFastP_block_closed {O : GOracle} (hO : Level0Spec O)
    {f : Polynomial ℤ} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ) (t : ℕ) :
    ∀ B ∈ (tupleOrbFastP f a t).run O, ∀ x ∈ B, ∀ π ∈ GalLab f ℓ, x.trans π.toEmbedding ∈ B := by
  have hOrb_closed : ∀ (c : ℕ) (hc : 1 ≤ c),
      Function.Injective (fun x : Fin t ↪ Fin f.natDegree => exprVal ℓ (tupleExpr c x)) →
      let N := Fintype.card (Fin t ↪ Fin f.natDegree)
      let P := tPFast f t N c
      let cApprox := (labApproxP f a P).run O
      let valsSep := (tupleList t f.natDegree).map fun x =>
        (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
      ∀ B ∈ (orbitsWithValsFastP f a t c cApprox valsSep).run O,
        ∀ x ∈ B, ∀ π ∈ GalLab f ℓ, x.trans π.toEmbedding ∈ B := by
    intro c hc hinj
    have ⟨hm, _, _, _⟩ := hg
    set N := Fintype.card (Fin t ↪ Fin f.natDegree)
    set K := tKFast f t N c
    set P := tPFast f t N c
    set Psym := tSymPrec f t N c
    set Ωl := tupleList t f.natDegree
    set E := Ωl.map (tupleSLP c)
    set cApprox := (labApproxP f a P).run O
    set cSym := (if Psym ≤ P then pure cApprox else labApproxP f a Psym).run O
    have hcSym_eq : cSym = (labApproxP f a (max P Psym)).run O := by
      dsimp only [cSym]; split_ifs with hle
      · rw [max_eq_left hle]; rfl
      · have hlt : P ≤ Psym := by omega
        rw [max_eq_right hlt]
    have hElen : E.length = N := by simp only [E, Ωl, List.length_map, length_tupleList, N]
    have hV : ∀ Q ∈ E, ‖slpVal ℓ Q‖ ≤ 2 ^ tV f t c := fun Q hQ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
      rw [slpVal_tupleSLP]; exact norm_tupleVal_le hm ℓ c hc x
    have herr : ∀ Q ∈ E,
        ‖toC (Q.evalApprox Psym fun i => cSym.getD i (0, 0)) - slpVal ℓ Q‖ ≤
          ((2 : ℝ) ^ (Nat.size E.length + (tV f t c + 2) * E.length + 2))⁻¹ := fun Q hQ => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hQ
      rw [hcSym_eq, hElen, slpVal_tupleSLP]
      exact tupleVal_err_fast hO hg c x Psym (max P Psym)
        (Nat.size N + (tV f t c + 2) * N + 2) (le_max_right _ _)
        (by simp only [Psym, tSymPrec]; omega)
    set R := (symPolySLPFastOfApproxP cSym Psym E).run O
    have hR := symPolySLPFastOfApproxP_spec hO hg cSym Psym (tV f t c) E
      (tuple_stable_slp ℓ t c) hV herr
    rw [prod_tupleList_slp] at hR
    set v : (Fin t ↪ Fin f.natDegree) → ℂ := fun x => exprVal ℓ (tupleExpr c x)
    change R.map (Int.castRingHom ℂ) = ∏ x, (Polynomial.X - Polynomial.C (v x)) at hR
    have hRm : R.Monic := by
      refine Polynomial.monic_of_injective (Int.castRingHom ℂ).injective_int ?_
      rw [hR]; exact Polynomial.monic_prod_of_monic _ _ fun x _ => Polynomial.monic_X_sub_C _
    obtain ⟨hF1, hF2⟩ := hO.lll R hRm
    set F := ansFactorQ O R
    set g : (Fin t ↪ Fin f.natDegree) → ℚ × ℚ := fun x =>
      (tupleSLP c x).evalApprox P fun i => cApprox.getD i (0, 0)
    set valsSep := Ωl.map g
    set blk : Polynomial ℤ → List (Fin t ↪ Fin f.natDegree) := fun h =>
      (blockFastP K (K + 2) Ωl valsSep h).run O
    have hrun : (orbitsWithValsFastP f a t c cApprox valsSep).run O = F.map blk := by
      dsimp only [orbitsWithValsFastP]; rw [length_tupleList]
      by_cases hle : Psym ≤ P
      · have hc' : cSym = cApprox := by simp only [cSym, hle, ↓reduceIte, Prog.run_pure']
        have hle' : tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
            tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
        simp only [hle', ↓reduceIte, Prog.run_bind, Prog.run_pure']
        rw [← hc', run_factorQP, Prog.run_mapM]
      · have hc' : cSym = (labApproxP f a Psym).run O := by simp only [cSym, hle, ↓reduceIte]
        have hle' : ¬ tSymPrec f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c ≤
            tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c := hle
        simp only [hle', ↓reduceIte, Prog.run_bind]
        rw [← hc', run_factorQP, Prog.run_mapM]
    have haevalR : ∀ z : ℂ, Polynomial.aeval z R = ∏ x, (z - v x) := fun z => by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, algebraMap_int_eq, hR,
        Polynomial.eval_prod]; simp
    have hroots : ∀ h ∈ F, ∀ z : ℂ, Polynomial.aeval z h = 0 → ∃ x, z = v x := fun h hh z hz => by
      obtain ⟨q, hq⟩ : h ∣ R := hF2 ▸ List.dvd_prod hh
      have h0 : Polynomial.aeval z R = 0 := by rw [hq, map_mul, hz, zero_mul]
      rw [haevalR] at h0
      obtain ⟨x, -, hx⟩ := Finset.prod_eq_zero_iff.1 h0
      exact ⟨x, sub_eq_zero.1 hx⟩
    have hmemB : ∀ h ∈ F, ∀ y, y ∈ blk h ↔ Polynomial.aeval (v y) h = 0 := fun h hh y => by
      have hmbf := mem_blockFast_iff hO hg hc hinj (hF1 h hh).1 (hF1 h hh).2 (hroots h hh) y
      dsimp only at hmbf; simp only [blk, valsSep]
      rw [mem_run_blockFastP hO]
      exact ⟨fun ⟨_, hr⟩ => hmbf.1 hr, fun hy => ⟨mem_tupleList y, hmbf.2 hy⟩⟩
    dsimp only; rw [hrun]
    intro B hB x hx π hπ
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hB
    exact (hmemB h hh _).2 (factor_of_orbit ℓ tupleAct (tupleExpr c)
      (tupleExpr_equivariant ℓ t c) hinj ⟨π, hπ, rfl⟩ ((hmemB h hh x).1 hx))
  set Ωl := tupleList t f.natDegree
  set N := Ωl.length
  set cands := (List.range (t * N ^ 2 + 1)).map (· + 1)
  let body : ℕ → GProg (Option (ℕ × List (ℚ × ℚ) × List (ℚ × ℚ))) := fun c => do
    let mv ← injCheckFastP f a t c
    pure (mv.map fun cv => (c, cv.1, cv.2))
  obtain ⟨c₀, hc₀1, hc₀2, hc₀⟩ := exists_tuple_injective ℓ t
  have hmem_c0 : c₀ ∈ cands := by
    simp only [cands, List.mem_map, List.mem_range, N, Ωl, length_tupleList]
    exact ⟨c₀ - 1, by omega, by omega⟩
  have hsome_c0 : (body c₀).run O ≠ none := by
    simp only [body, Prog.run_bind, Prog.run_pure']
    have h1 := (injCheckFastP_spec hO hg t c₀ hc₀1).2 hc₀
    cases h : (injCheckFastP f a t c₀).run O <;> simp_all
  cases hnone : (body c₀).run O with
  | none => exact absurd hnone hsome_c0
  | some out₀ =>
    obtain ⟨out, hout⟩ := firstSomeM_isSome (g := body) hmem_c0 hnone
    obtain ⟨c, hc_mem, hc_run⟩ := firstSomeM_eq_some hout
    have hc1 : 1 ≤ c := by
      simp only [cands, List.mem_map, List.mem_range] at hc_mem
      obtain ⟨k, _, rfl⟩ := hc_mem; omega
    simp only [body, Prog.run_bind, Prog.run_pure'] at hc_run
    rcases Option.map_eq_some_iff.1 hc_run with ⟨cv, hcv, rfl⟩
    have hcv_some : ((injCheckFastP f a t c).run O).isSome = true := by simp [hcv]
    have hinj := (injCheckFastP_spec hO hg t c hc1).1 hcv_some
    have hcApprox_eq : cv.1 =
        (labApproxP f a (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv; obtain ⟨rfl⟩ := Option.some.inj hcv; rfl
    have hvals_eq : cv.2 = Ωl.map fun x => (tupleSLP c x).evalApprox
        (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)
        fun i => ((labApproxP f a (tPFast f t (Fintype.card (Fin t ↪ Fin f.natDegree)) c)).run O).getD i (0, 0) := by
      simp only [injCheckFastP, Prog.run_bind, Prog.run_pure', length_tupleList] at hcv
      split_ifs at hcv; obtain ⟨rfl⟩ := Option.some.inj hcv; simp [Ωl]
    have hrun : (tupleOrbFastP f a t).run O =
        (orbitsWithValsFastP f a t c cv.1 cv.2).run O := by
      simp only [tupleOrbFastP, Prog.run_bind]
      change (match (firstSomeM body cands).run O with
        | none => pure []
        | some (c, cApprox, vals) => orbitsWithValsFastP f a t c cApprox vals).run O = _
      rw [hout]
    rw [hrun, hcApprox_eq, hvals_eq]
    exact hOrb_closed c hc1 hinj

end TupleOrbClosed

theorem g0OrbitOf_spec {n : ℕ} {G : Subgroup (Perm (Fin n))}
    {o2 : List (List (Fin 2 ↪ Fin n))}
    (ho2_eq : ∀ t₁ t₂ : Fin 2 ↪ Fin n, (∃ B ∈ o2, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂)
    {origin z0 : Fin n} (hne : z0 ≠ origin) :
    (g0OrbitOf origin z0 o2).Nodup ∧
    ∀ y : Fin n, y ∈ g0OrbitOf origin z0 o2 ↔ ∃ g ∈ G, g origin = origin ∧ g z0 = y := by
  refine ⟨List.nodup_dedup _, fun y => ?_⟩
  unfold g0OrbitOf
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨orb, horb, hy⟩
    split_ifs at hy with hany
    · simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hany
      obtain ⟨t₁, ht₁_in, ht₁0, ht₁1⟩ := hany
      simp only [List.mem_map, List.mem_filter, beq_iff_eq] at hy
      obtain ⟨t₂, ⟨ht₂_in, ht₂0⟩, ht₂1⟩ := hy
      obtain ⟨g, hg, hgt⟩ := (ho2_eq t₁ t₂).1 ⟨orb, horb, ht₁_in, ht₂_in⟩
      refine ⟨g, hg, ?_, ?_⟩
      · have := congrArg (fun e : Fin 2 ↪ Fin n => e 0) hgt; simpa [ht₁0, ht₂0] using this
      · have := congrArg (fun e : Fin 2 ↪ Fin n => e 1) hgt; simpa [ht₁1, ht₂1] using this
    · simp at hy
  · rintro ⟨g, hg, hgo, hgz⟩
    have ht1_inj : Function.Injective ![origin, z0] := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij.symm hne
      · exact absurd hij hne
    let t₁ : Fin 2 ↪ Fin n := ⟨![origin, z0], ht1_inj⟩
    let t₂ : Fin 2 ↪ Fin n := t₁.trans g.toEmbedding
    obtain ⟨orb, horb, ht₁_in, ht₂_in⟩ := (ho2_eq t₁ t₂).2 ⟨g, hg, rfl⟩
    refine ⟨orb, horb, ?_⟩
    have hany : (orb.any fun t => t 0 == origin && t 1 == z0) = true := by
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
      exact ⟨t₁, ht₁_in, rfl, rfl⟩
    rw [if_pos hany]
    simp only [List.mem_map, List.mem_filter, beq_iff_eq]
    exact ⟨t₂, ⟨ht₂_in, by simp [t₂, t₁, hgo]⟩, by simp [t₂, t₁, hgz]⟩

theorem g0OrbitOf_length_eq {n : ℕ} {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    {G : Subgroup (Perm (Fin n))} (ι : Fin n ≃ (Fin a0 → K))
    {origin z0 : Fin n} (horig : ι origin = 0) (hne : z0 ≠ origin)
    {o2 : List (List (Fin 2 ↪ Fin n))}
    (ho2_eq : ∀ t₁ t₂ : Fin 2 ↪ Fin n, (∃ B ∈ o2, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂) :
    let G₀ := Geometry.tr ι G ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)
    (g0OrbitOf origin z0 o2).length = Nat.card (MulAction.orbit G₀ (ι z0)) := by
  intro G₀
  obtain ⟨hnd, hmem⟩ := g0OrbitOf_spec ho2_eq hne
  have hbij : ∀ y : Fin n, y ∈ g0OrbitOf origin z0 o2 ↔ ι y ∈ MulAction.orbit G₀ (ι z0) := fun y => by
    rw [hmem y]
    constructor
    · rintro ⟨g, hg, hgo, hgz⟩
      refine ⟨⟨ι.permCongr g, Geometry.permCongr_mem_tr hg, ?_⟩, ?_⟩
      · change ι (g (ι.symm 0)) = 0
        rw [← horig, Equiv.symm_apply_apply, hgo, horig]
      · change ι (g (ι.symm (ι z0))) = ι y
        rw [Equiv.symm_apply_apply, hgz]
    · rintro ⟨⟨g', hg'tr, hg'0⟩, hg'z⟩
      obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'tr
      change g' 0 = 0 at hg'0; change g' (ι z0) = ι y at hg'z
      refine ⟨g, hg, ?_, ?_⟩
      · apply ι.injective; rw [← hgg', horig]; exact hg'0
      · apply ι.injective; rw [← hgg']; exact hg'z
  rw [← List.toFinset_card_of_nodup hnd, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (fun y : (g0OrbitOf origin z0 o2).toFinset => (⟨ι y.1, (hbij y.1).1 (List.mem_toFinset.1 y.2)⟩ :
      MulAction.orbit G₀ (ι z0)))
    ⟨fun a b h => Subtype.ext (ι.injective (Subtype.mk.inj h)),
     fun ⟨v, hv⟩ => ⟨⟨ι.symm v, List.mem_toFinset.2 ((hbij (ι.symm v)).2 (by simpa using hv))⟩,
       Subtype.ext (ι.apply_symm_apply v)⟩⟩)

theorem candidateOrbits_sound {n q : ℕ} {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    {G : Subgroup (Perm (Fin n))} (ι : Fin n ≃ (Fin a0 → K))
    {origin : Fin n} (horig : ι origin = 0)
    {o2 : List (List (Fin 2 ↪ Fin n))}
    (ho2_eq : ∀ t₁ t₂ : Fin 2 ↪ Fin n, (∃ B ∈ o2, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂)
    {Z : List (Fin n)} (hZ : Z ∈ candidateOrbits n q origin o2) :
    let G₀ := Geometry.tr ι G ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)
    (∀ g ∈ G₀, ∀ z ∈ Z, ∃ z' ∈ Z, ι z' = g (ι z)) ∧
    (∀ v : Fin a0 → K, v ≠ 0 → n ≤ 4 * q * q * Nat.card (MulAction.orbit G₀ v)) := by
  intro G₀
  unfold candidateOrbits at hZ
  dsimp only at hZ
  split_ifs at hZ with hall
  · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne] at hZ
    obtain ⟨z0, hz0_ne, rfl⟩ := hZ
    obtain ⟨_, hmem⟩ := g0OrbitOf_spec ho2_eq hz0_ne
    refine ⟨fun g hg z hz => ?_, fun v hv => ?_⟩
    · obtain ⟨g', hg', hgg'⟩ := Geometry.exists_of_mem_tr hg.1
      have hg0 : g 0 = 0 := hg.2
      have hg'o : g' origin = origin := ι.injective (by rw [← hgg', horig]; exact hg0)
      obtain ⟨h, hh, hho, hhz⟩ := (hmem z).1 hz
      refine ⟨g' z, (hmem (g' z)).2 ⟨g' * h, G.mul_mem hg' hh,
        by change g' (h origin) = origin; rw [hho, hg'o],
        by change g' (h z0) = g' z; rw [hhz]⟩, by rw [← hgg']⟩
    · have hne : ι.symm v ≠ origin := fun h => hv (by rw [← ι.apply_symm_apply v, h, horig])
      simp only [List.all_eq_true, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        bne_iff_ne, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hall
      have hlen := hall (ι.symm v) hne
      rw [g0OrbitOf_length_eq ι horig hne ho2_eq, ι.apply_symm_apply] at hlen
      exact hlen
  · simp at hZ

theorem candidateOrbits_complete {n q : ℕ} {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    {G : Subgroup (Perm (Fin n))} (ι : Fin n ≃ (Fin a0 → K))
    {origin : Fin n} (horig : ι origin = 0)
    {o2 : List (List (Fin 2 ↪ Fin n))}
    (ho2_eq : ∀ t₁ t₂ : Fin 2 ↪ Fin n, (∃ B ∈ o2, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂)
    (horb : ∀ v : Fin a0 → K, v ≠ 0 →
      n ≤ 4 * q * q * Nat.card (MulAction.orbit
        ↥(Geometry.tr ι G ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)) v))
    {z0 : Fin n} (hz0 : z0 ≠ origin) :
    g0OrbitOf origin z0 o2 ∈ candidateOrbits n q origin o2 := by
  unfold candidateOrbits; dsimp only
  have hall : ((((List.finRange n).filter (· != origin)).map fun z => g0OrbitOf origin z o2).all
      fun Z => decide (n ≤ 4 * q * q * Z.length)) = true := by
    simp only [List.all_eq_true, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      bne_iff_ne, decide_eq_true_eq, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro z hz
    rw [g0OrbitOf_length_eq ι horig hz ho2_eq]
    exact horb (ι z) (fun h => hz (ι.injective (h.trans horig.symm)))
  rw [if_pos hall]
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, bne_iff_ne]
  exact ⟨z0, hz0, rfl⟩

end

end GaloisGroups.E2E.Primitive.PhaseC_HA


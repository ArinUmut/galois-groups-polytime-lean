import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.Prog

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

/-!
# Coordinate Extraction & Orbit-Table Specifications (`F3ClB1Recog/CoordProofs.lean`)

Proves:
* mixed-radix bijection `vecToNat` / `natToVec` and `buildUncoord?_{sound,complete}`;
* `mkGensV_eq_VTrans` and `affOnLineB_iff`;
* `extractAffGeom3?_{sound,complete}` (`q ≥ 3`) and `extractAffGeom2?_{sound,complete}` (`q = 2`);
* `g0OrbitOf_spec` and `candidateOrbits_spec`.
-/

noncomputable section

/-! ### 1. Mixed-radix encoding `vecToNat` / `natToVec`, `buildUncoord?`, `mkGensV`, `affOnLineB` -/

private theorem vecStep_foldl_eq {q a0 : ℕ} (v : Fin a0 → Fin q) :
    ∀ (l : List (Fin a0)) (acc : ℕ),
      l.foldl (fun a i => a * q + (v i).1) acc =
        acc * q ^ l.length + l.foldl (fun a i => a * q + (v i).1) 0
  | [], acc => by simp
  | j :: t, acc => by
    simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
    rw [vecStep_foldl_eq v t (acc * q + (v j).1), vecStep_foldl_eq v t (v j).1]
    rw [pow_succ']; ring

private theorem vecStep_foldl_lt {q a0 : ℕ} (hq : 0 < q) (v : Fin a0 → Fin q) :
    ∀ (l : List (Fin a0)), l.foldl (fun a i => a * q + (v i).1) 0 < q ^ l.length
  | [] => by simp
  | j :: t => by
    simp only [List.foldl_cons, List.length_cons, zero_mul, zero_add]
    rw [vecStep_foldl_eq v t (v j).1, pow_succ']
    have hlt := vecStep_foldl_lt hq v t
    have hvj : (v j).1 < q := (v j).2
    have hpos : 0 < q ^ t.length := Nat.pow_pos hq
    nlinarith

theorem vecToNat_lt {q a0 : ℕ} (hq : 0 < q) (v : Fin a0 → Fin q) :
    vecToNat q a0 v < q ^ a0 := by
  unfold vecToNat
  simpa [List.length_finRange] using vecStep_foldl_lt hq v (List.finRange a0)

theorem natToVec_vecToNat {q a0 : ℕ} (hq : 0 < q) (v : Fin a0 → Fin q) :
    natToVec hq a0 (vecToNat q a0 v) = v := by
  funext i
  apply Fin.ext
  change (vecToNat q a0 v / q ^ (a0 - 1 - i.1)) % q = (v i).1
  let L := List.finRange a0
  have hLlen : L.length = a0 := List.length_finRange
  have hsplit : L = L.take (i.1 + 1) ++ L.drop (i.1 + 1) := (List.take_append_drop _ _).symm
  have htake : L.take (i.1 + 1) = L.take i.1 ++ [i] := by
    rw [List.take_succ_eq_append_getElem (by omega : i.1 < L.length)]
    simp [L]
  have hdroplen : (L.drop (i.1 + 1)).length = a0 - 1 - i.1 := by
    rw [List.length_drop, hLlen]; omega
  have hvec : vecToNat q a0 v =
      ((L.take i.1).foldl (fun a j => a * q + (v j).1) 0 * q + (v i).1) * q ^ (a0 - 1 - i.1) +
        (L.drop (i.1 + 1)).foldl (fun a j => a * q + (v j).1) 0 := by
    change L.foldl (fun a j => a * q + (v j).1) 0 = _
    conv_lhs => rw [hsplit, List.foldl_append, htake, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [vecStep_foldl_eq v (L.drop (i.1 + 1)), hdroplen]
  have hrem_lt : (L.drop (i.1 + 1)).foldl (fun a j => a * q + (v j).1) 0 < q ^ (a0 - 1 - i.1) := by
    rw [← hdroplen]; exact vecStep_foldl_lt hq v (L.drop (i.1 + 1))
  have hpow_pos : 0 < q ^ (a0 - 1 - i.1) := Nat.pow_pos hq
  rw [hvec, mul_comm _ (q ^ (a0 - 1 - i.1)), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hrem_lt, add_zero,
    Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (v i).2]

theorem vecToNat_inj {q a0 : ℕ} (hq : 0 < q) :
    Function.Injective (vecToNat q a0) := fun u v h => by
  have := congrArg (natToVec hq a0) h
  rwa [natToVec_vecToNat hq u, natToVec_vecToNat hq v] at this

theorem vecToNat_natToVec {q a0 : ℕ} (hq : 0 < q) {m : ℕ} (hm : m < q ^ a0) :
    vecToNat q a0 (natToVec hq a0 m) = m := by
  let f : (Fin a0 → Fin q) → Fin (q ^ a0) := fun v => ⟨vecToNat q a0 v, vecToNat_lt hq v⟩
  have hf_inj : Function.Injective f := fun u v h => vecToNat_inj hq (congrArg Fin.val h)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).2
    ⟨hf_inj, by simp⟩
  obtain ⟨v, hv⟩ := hf_bij.2 ⟨m, hm⟩
  have hvm : vecToNat q a0 v = m := congrArg Fin.val hv
  rw [← hvm, natToVec_vecToNat hq v]

theorem buildUncoord?_sound {n q a0 : ℕ} (hn : 0 < n) (hq : 0 < q) (hnq : n = q ^ a0)
    (coord : Fin n → Fin a0 → Fin q) (uncoord : (Fin a0 → Fin q) → Fin n)
    (h : buildUncoord? n hn q a0 coord = some uncoord) :
    Function.LeftInverse uncoord coord ∧ Function.RightInverse uncoord coord := by
  unfold buildUncoord? at h
  dsimp only at h
  set filled := (List.finRange n).foldl (fun (arr : Array (Option (Fin n))) x =>
    let idx := vecToNat q a0 (coord x)
    if idx < n then arr.set! idx (some x) else arr) (Array.replicate n none)
  split_ifs at h with hall
  simp only [Option.some.injEq] at h
  subst h
  simp only [List.all_eq_true, List.mem_finRange, true_implies] at hall
  have hright : Function.RightInverse
      (fun v => (Array.ofFn fun i : Fin n => (filled.getD i.1 none).getD i).getD
        (vecToNat q a0 v) ⟨0, hn⟩) coord := by
    intro v
    have hlt : vecToNat q a0 v < n := by rw [hnq]; exact vecToNat_lt hq v
    let idx : Fin n := ⟨vecToNat q a0 v, hlt⟩
    have hidx := hall idx
    change coord ((Array.ofFn fun i : Fin n => (filled.getD i.1 none).getD i).getD idx.1 ⟨0, hn⟩) = v
    rw [getD_ofFn (fun i : Fin n => (filled.getD i.1 none).getD i) idx ⟨0, hn⟩]
    cases hf : filled.getD idx.1 none with
    | none => rw [hf] at hidx; simp at hidx
    | some x =>
      rw [hf] at hidx
      simp only [beq_iff_eq] at hidx
      exact vecToNat_inj hq hidx
  have hcoord_surj : Function.Surjective coord := fun v => ⟨_, hright v⟩
  have hcoord_bij : Function.Bijective coord :=
    (Fintype.bijective_iff_surjective_and_card coord).2 ⟨hcoord_surj, by simp [hnq]⟩
  exact ⟨fun x => hcoord_bij.1 (hright (coord x)), hright⟩

theorem buildUncoord?_complete {n q a0 : ℕ} (hn : 0 < n) (hq : 0 < q) (hnq : n = q ^ a0)
    (coord : Fin n → Fin a0 → Fin q) (hbij : Function.Bijective coord) :
    ∃ uncoord, buildUncoord? n hn q a0 coord = some uncoord := by
  let step : Array (Option (Fin n)) → Fin n → Array (Option (Fin n)) := fun arr x =>
    let idx := vecToNat q a0 (coord x)
    if idx < n then arr.set! idx (some x) else arr
  have hInv : ∀ (l : List (Fin n)) (arr : Array (Option (Fin n))),
      arr.size = n →
      (∀ i : Fin n, match arr.getD i.1 none with | some x => vecToNat q a0 (coord x) = i.1 | none => True) →
      let out := l.foldl step arr
      out.size = n ∧
      (∀ i : Fin n, match out.getD i.1 none with | some x => vecToNat q a0 (coord x) = i.1 | none => True) ∧
      (∀ x ∈ l, (out.getD (vecToNat q a0 (coord x)) none).isSome = true) ∧
      (∀ j : Fin n, (arr.getD j.1 none).isSome = true → (out.getD j.1 none).isSome = true) := by
    intro l
    induction l with
    | nil =>
      intro arr hsize hmatch
      exact ⟨hsize, hmatch, fun _ hx => by simp at hx, fun _ h => h⟩
    | cons a t ih =>
      intro arr hsize hmatch
      simp only [List.foldl_cons]
      have ha_lt : vecToNat q a0 (coord a) < n := by rw [hnq]; exact vecToNat_lt hq (coord a)
      have hstep_eq : step arr a = arr.set! (vecToNat q a0 (coord a)) (some a) := by
        simp [step, ha_lt]
      rw [hstep_eq]
      have hsize' : (arr.set! (vecToNat q a0 (coord a)) (some a)).size = n := by
        simp [Array.set!, Array.size_setIfInBounds, hsize]
      have hmatch' : ∀ i : Fin n,
          match (arr.set! (vecToNat q a0 (coord a)) (some a)).getD i.1 none with
          | some x => vecToNat q a0 (coord x) = i.1
          | none => True := fun i => by
        by_cases hi : vecToNat q a0 (coord a) = i.1
        · rw [hi, getD_set!_self _ _ _ _ (by omega)]; exact hi
        · rw [getD_set!_ne _ _ _ _ _ hi]; exact hmatch i
      obtain ⟨hs1, hm1, hl1, hp1⟩ := ih _ hsize' hmatch'
      refine ⟨hs1, hm1, fun x hx => ?_, fun j hj => ?_⟩
      · rcases List.mem_cons.1 hx with rfl | hxt
        · exact hp1 ⟨vecToNat q a0 (coord x), ha_lt⟩ (by
            rw [getD_set!_self _ _ _ _ (by omega)]; rfl)
        · exact hl1 x hxt
      · refine hp1 j ?_
        by_cases hi : vecToNat q a0 (coord a) = j.1
        · rw [hi, getD_set!_self _ _ _ _ (by omega)]; rfl
        · rw [getD_set!_ne _ _ _ _ _ hi]; exact hj
  obtain ⟨_, hmatch, hsome, _⟩ := hInv (List.finRange n) (Array.replicate n none)
    (by simp) (fun i => by simp [Array.getD])
  have hall : (List.finRange n).all (fun i =>
      match ((List.finRange n).foldl step (Array.replicate n none)).getD i.1 none with
      | some x => vecToNat q a0 (coord x) == i.1
      | none => false) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro i
    obtain ⟨x, hx⟩ := hbij.2 (natToVec hq a0 i.1)
    have hidx : vecToNat q a0 (coord x) = i.1 := by
      rw [hx]; exact vecToNat_natToVec hq (by omega)
    have his := hsome x (List.mem_finRange x)
    rw [hidx] at his
    have hm := hmatch i
    cases hf : ((List.finRange n).foldl step (Array.replicate n none)).getD i.1 none with
    | none => rw [hf] at his; simp at his
    | some y => rw [hf] at hm; simp [hm]
  unfold buildUncoord?
  exact ⟨_, by dsimp only; exact if_pos hall⟩

theorem mkGensV_eq_VTrans {n q p fDeg a0 : ℕ} [Fact p.Prime]
    (ops : FFOps q) (ρ : Fin q ≃ GaloisField p fDeg)
    (hAdd : ∀ x y, ρ (ops.add x y) = ρ x + ρ y)
    (coord : Fin n → Fin a0 → Fin q) (uncoord : (Fin a0 → Fin q) → Fin n)
    (ι : Fin n ≃ (Fin a0 → GaloisField p fDeg))
    (hCoord : ∀ x j, ι x j = ρ (coord x j))
    (hUncoord : ∀ v, uncoord v = ι.symm (fun j => ρ (v j))) :
    genGroup (mkGensV ops coord uncoord) =
      Geometry.tr ι.symm (VTrans (GaloisField p fDeg) a0) := by
  let K := GaloisField p fDeg
  let V := Fin a0 → K
  have hgen_eq : ∀ (i : Fin a0) (c : Fin q),
      Geometry.permOfFun (fun x => uncoord (fun j => if j == i then ops.add (coord x j) c else coord x j)) =
        ι.symm.permCongr (Equiv.addRight (Pi.single i (ρ c) : V)) := by
    intro i c
    let f : Fin n → Fin n := fun x => uncoord (fun j => if j == i then ops.add (coord x j) c else coord x j)
    have hf_eq : ∀ x, f x = ι.symm.permCongr (Equiv.addRight (Pi.single i (ρ c) : V)) x := fun x => by
      dsimp only [f]
      rw [hUncoord]
      change ι.symm _ = ι.symm (ι x + Pi.single i (ρ c))
      congr 1; funext j
      by_cases hji : j = i
      · subst hji; simp [hAdd, hCoord]
      · simp [beq_false_of_ne hji, Pi.single_eq_of_ne hji, hCoord]
    have hf_inj : Function.Injective f := fun x y h => by
      rw [hf_eq, hf_eq] at h; exact (ι.symm.permCongr _).injective h
    exact Equiv.ext fun x => (Geometry.permOfFun_apply hf_inj x).trans (hf_eq x)
  have hset : {g | g ∈ mkGensV ops coord uncoord} =
      (permCongrHom ι.symm).toMonoidHom '' Geometry.transSet K a0 := by
    ext g
    simp only [mkGensV, Set.mem_setOf_eq, List.mem_flatMap, List.mem_finRange, true_and,
      List.mem_map, Set.mem_image, Geometry.transSet]
    constructor
    · rintro ⟨i, c, rfl⟩
      refine ⟨Equiv.addRight (Pi.single i (ρ c)), ⟨i, ρ c, rfl⟩, (hgen_eq i c).symm⟩
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      refine ⟨i, ρ.symm t, ?_⟩
      rw [hgen_eq i (ρ.symm t), ρ.apply_symm_apply]; rfl
  have hcl : Subgroup.closure (Geometry.transSet K a0) = VTrans K a0 := by
    apply le_antisymm
    · rw [Subgroup.closure_le]
      rintro _ ⟨i, t, rfl⟩; exact ⟨Pi.single i t, rfl⟩
    · rintro _ ⟨b, rfl⟩
      let A : AddSubgroup V :=
        { carrier := {w | Equiv.addRight w ∈ Subgroup.closure (Geometry.transSet K a0)}
          zero_mem' := by
            show Equiv.addRight (0 : V) ∈ Subgroup.closure (Geometry.transSet K a0)
            have : Equiv.addRight (0 : V) = 1 := Equiv.ext fun x => add_zero x
            rw [this]; exact Subgroup.one_mem _
          add_mem' := fun {u w} hu hw => by
            show Equiv.addRight (u + w) ∈ Subgroup.closure (Geometry.transSet K a0)
            have : Equiv.addRight (u + w) = Equiv.addRight w * Equiv.addRight u :=
              Equiv.ext fun x => by simp [add_assoc, add_comm]
            rw [this]; exact Subgroup.mul_mem _ hw hu
          neg_mem' := fun {u} hu => by
            show Equiv.addRight (-u) ∈ Subgroup.closure (Geometry.transSet K a0)
            have : Equiv.addRight (-u) = (Equiv.addRight u)⁻¹ := Equiv.ext fun x => by simp
            rw [this]; exact Subgroup.inv_mem _ hu }
      have hbA : b ∈ A := by
        rw [← Finset.univ_sum_single b]
        exact AddSubgroup.sum_mem A fun i _ => Subgroup.subset_closure ⟨i, b i, rfl⟩
      exact hbA
  unfold genGroup Geometry.tr
  rw [hset, ← MonoidHom.map_closure, hcl]

theorem affOnLineB_iff {q a0 : ℕ} {K : Type*} [Field K]
    (ops : FFOps q) (hOps : checkFieldOps q ops = true)
    (e : let _ : Field (FFCarrier q ops) := ops.toField hOps; FFCarrier q ops ≃+* K)
    (u v w : Fin a0 → Fin q) :
    affOnLineB q a0 ops u v w = true ↔
      AffOnLine (K := K) (fun j => e ⟨u j⟩) (fun j => e ⟨v j⟩) (fun j => e ⟨w j⟩) := by
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let ρ : Fin q → K := fun x => e ⟨x⟩
  have hρ_inj : Function.Injective ρ := fun a b h => congrArg FFCarrier.val (e.injective h)
  have hρ_add : ∀ x y, ρ (ops.add x y) = ρ x + ρ y := fun x y => map_add e ⟨x⟩ ⟨y⟩
  have hρ_sub : ∀ x y, ρ (ops.sub x y) = ρ x - ρ y := fun x y => by
    change e ⟨ops.add x (ops.neg y)⟩ = e ⟨x⟩ - e ⟨y⟩
    have : (⟨ops.add x (ops.neg y)⟩ : FFCarrier q ops) = ⟨x⟩ + -⟨y⟩ := rfl
    rw [this, map_add, map_neg, sub_eq_add_neg]
  have hρ_mul : ∀ x y, ρ (ops.mul x y) = ρ x * ρ y := fun x y => map_mul e ⟨x⟩ ⟨y⟩
  have hρ_div : ∀ x y, y ≠ ops.zero → ρ (ops.div x y) = ρ x / ρ y := fun x y hy => by
    change e ⟨ops.mul x (ops.inv y)⟩ = e ⟨x⟩ / e ⟨y⟩
    have hinv : (⟨y⟩ : FFCarrier q ops)⁻¹ = ⟨ops.inv y⟩ := FFCarrier.ext (if_neg hy)
    have hmul : (⟨ops.mul x (ops.inv y)⟩ : FFCarrier q ops) =
        (⟨x⟩ : FFCarrier q ops) * (⟨y⟩ : FFCarrier q ops)⁻¹ := by
      rw [hinv]; rfl
    rw [hmul, map_mul, map_inv₀, div_eq_mul_inv]
  unfold affOnLineB
  cases hf : (List.finRange a0).find? (fun i => u i != v i) with
  | none =>
    have huv : ∀ i : Fin a0, u i = v i := fun i => by
      have h := List.find?_eq_none.1 hf i (List.mem_finRange i)
      simpa using h
    have huv' : (fun j => ρ (u j)) = (fun j => ρ (v j)) := funext fun j => congrArg ρ (huv j)
    change (List.finRange a0).all (fun j => w j == u j) = true ↔
      AffOnLine (K := K) (fun j => ρ (u j)) (fun j => ρ (v j)) (fun j => ρ (w j))
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    rw [huv']
    constructor
    · intro hw; exact ⟨0, funext fun j => by simp [hw j, huv j]⟩
    · rintro ⟨t, ht⟩ j; exact hρ_inj (by rw [huv j]; simpa using congrFun ht j)
  | some i =>
    have hi : u i ≠ v i := by simpa using List.find?_some hf
    have hsub_ne : ops.sub (v i) (u i) ≠ ops.zero := fun h0 => hi (hρ_inj (by
      have h1 := congrArg ρ h0
      rw [hρ_sub, show ρ ops.zero = 0 from map_zero e] at h1
      exact (sub_eq_zero.1 h1).symm))
    have hc_val : ρ (ops.div (ops.sub (w i) (u i)) (ops.sub (v i) (u i))) =
        (ρ (w i) - ρ (u i)) / (ρ (v i) - ρ (u i)) := by
      rw [hρ_div _ _ hsub_ne, hρ_sub, hρ_sub]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    constructor
    · intro hall
      refine ⟨(ρ (w i) - ρ (u i)) / (ρ (v i) - ρ (u i)), funext fun j => ?_⟩
      have h := congrArg ρ (hall j)
      rw [hρ_add, hρ_mul, hc_val, hρ_sub] at h
      simpa using h
    · rintro ⟨t, ht⟩ j
      have hti : ρ (w i) = ρ (u i) + t * (ρ (v i) - ρ (u i)) := by simpa using congrFun ht i
      have hvune : ρ (v i) - ρ (u i) ≠ 0 := sub_ne_zero.2 fun h => hi (hρ_inj h.symm)
      have ht_eq : t = (ρ (w i) - ρ (u i)) / (ρ (v i) - ρ (u i)) :=
        eq_div_of_mul_eq hvune (by linear_combination -hti)
      apply hρ_inj
      rw [hρ_add, hρ_mul, hc_val, ← ht_eq, hρ_sub]
      simpa using congrFun ht j

/-! ### 2. `extractAffGeom3?` Soundness and Completeness (`q ≥ 3`) -/

private theorem cstar_map_iff {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    {G : Subgroup (Perm Ω)} {g : Perm Ω} (hg : g ∈ G) (s : Finset Ω) :
    s ∈ Geometry.Cstar G ↔ s.map g.toEmbedding ∈ Geometry.Cstar G := by
  have hdir : ∀ {h : Perm Ω}, h ∈ G → ∀ t : Finset Ω,
      t ∈ Geometry.Cstar G → t.map h.toEmbedding ∈ Geometry.Cstar G := by
    intro h hh t ⟨ht3, x, hx, y, hy, hxy, hnum⟩
    refine ⟨by rw [Finset.card_map]; exact ht3, h x, Finset.mem_map_of_mem _ hx,
      h y, Finset.mem_map_of_mem _ hy, h.injective.ne hxy, ?_⟩
    have hEq : Geometry.sNum G (t.map h.toEmbedding) (h x) (h y) = Geometry.sNum G t x y := by
      unfold Geometry.sNum
      refine (Nat.card_congr (Equiv.subtypeEquiv h fun z => ?_)).symm
      constructor
      · rintro ⟨hzx, hzy, hz⟩
        refine ⟨h.injective.ne hzx, h.injective.ne hzy, ?_⟩
        obtain ⟨k, hk, hkt⟩ := hz
        refine ⟨h * k * h⁻¹, G.mul_mem (G.mul_mem hh hk) (G.inv_mem hh), ?_⟩
        have hmap : (t.map h.toEmbedding).map (h * k * h⁻¹).toEmbedding =
            (t.map k.toEmbedding).map h.toEmbedding := by
          rw [Finset.map_map, Finset.map_map]; congr 1; ext a; simp
        rw [hmap, hkt, Geometry.map_triple]
      · rintro ⟨hzx, hzy, hz⟩
        refine ⟨fun h0 => hzx (by rw [h0]), fun h0 => hzy (by rw [h0]), ?_⟩
        obtain ⟨k, hk, hkt⟩ := hz
        refine ⟨h⁻¹ * k * h, G.mul_mem (G.mul_mem (G.inv_mem hh) hk) hh, ?_⟩
        have hmap : t.map (h⁻¹ * k * h).toEmbedding =
            ((t.map h.toEmbedding).map k.toEmbedding).map h⁻¹.toEmbedding := by
          rw [Finset.map_map, Finset.map_map]; congr 1
        rw [hmap, hkt, Geometry.map_triple]
        simp
    rw [hEq]; exact hnum
  refine ⟨hdir hg s, fun h => ?_⟩
  have h1 := hdir (G.inv_mem hg) (s.map g.toEmbedding) h
  rwa [Finset.map_map, show g.toEmbedding.trans g⁻¹.toEmbedding = Function.Embedding.refl _ from
    Function.Embedding.ext fun x => by simp, Finset.map_refl] at h1

theorem cstar_tr_iff {Ω₁ Ω₂ : Type*} [Fintype Ω₁] [DecidableEq Ω₁]
    [Fintype Ω₂] [DecidableEq Ω₂] (ι : Ω₁ ≃ Ω₂) (G : Subgroup (Perm Ω₁)) (s : Finset Ω₂) :
    s ∈ Geometry.Cstar (Geometry.tr ι G) ↔ s.map ι.symm.toEmbedding ∈ Geometry.Cstar G := by
  have hcard : Fintype.card Ω₂ = Fintype.card Ω₁ := Fintype.card_congr ι.symm
  have hsNum : ∀ (t : Finset Ω₂) (x y : Ω₂),
      Geometry.sNum (Geometry.tr ι G) t x y =
        Geometry.sNum G (t.map ι.symm.toEmbedding) (ι.symm x) (ι.symm y) := fun t x y => by
    unfold Geometry.sNum
    refine Nat.card_congr (Equiv.subtypeEquiv ι.symm fun z => ?_)
    constructor
    · rintro ⟨hzx, hzy, ⟨g', hg', hgt⟩⟩
      obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'
      refine ⟨ι.symm.injective.ne hzx, ι.symm.injective.ne hzy, ⟨g, hg, ?_⟩⟩
      have hmap : (t.map ι.symm.toEmbedding).map g.toEmbedding =
          (t.map g'.toEmbedding).map ι.symm.toEmbedding := by
        rw [Finset.map_map, Finset.map_map]; congr 1; ext a
        simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
        apply ι.injective; rw [Equiv.apply_symm_apply, ← hgg']; simp
      rw [hmap, hgt]
      simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    · rintro ⟨hzx, hzy, ⟨g, hg, hgt⟩⟩
      refine ⟨fun h => hzx (by rw [h]), fun h => hzy (by rw [h]),
        ⟨ι.permCongr g, Geometry.permCongr_mem_tr hg, ?_⟩⟩
      have hmap : t.map (ι.permCongr g).toEmbedding =
          ((t.map ι.symm.toEmbedding).map g.toEmbedding).map ι.toEmbedding := by
        rw [Finset.map_map, Finset.map_map]; congr 1
      rw [hmap, hgt]
      simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding, Equiv.apply_symm_apply]
  unfold Geometry.Cstar
  simp only [Set.mem_ofPred_eq, Finset.card_map, hcard]
  constructor
  · rintro ⟨h3, x, hx, y, hy, hxy, hnum⟩
    exact ⟨h3, ι.symm x, Finset.mem_map_of_mem _ hx, ι.symm y, Finset.mem_map_of_mem _ hy,
      ι.symm.injective.ne hxy, by rwa [← hsNum]⟩
  · rintro ⟨h3, x, hx, y, hy, hxy, hnum⟩
    obtain ⟨x', hx', rfl⟩ := Finset.mem_map.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_map.1 hy
    exact ⟨h3, x', hx', y', hy', fun h => hxy (by rw [h]), by rwa [hsNum]⟩

private theorem match_some2_eq_some {α β : Type} {o0 o1 : Option α}
    {f : α → α → Option β} {y : β}
    (h : (match o0, o1 with | some a, some b => f a b | _, _ => none) = some y) :
    ∃ a b, f a b = some y := by
  cases o0 <;> cases o1 <;> simp at h; exact ⟨_, _, h⟩

private theorem ite_none_eq_some {β : Type} {b : Bool} {x : Option β} {y : β}
    (h : (if b = true then none else x) = some y) : b = false ∧ x = some y := by
  cases b <;> simp at h; exact ⟨rfl, h⟩

private theorem match_opt_eq_some {α β : Type} {o : Option α} {f : α → Option β} {y : β}
    (h : (match o with | none => none | some a => f a) = some y) :
    ∃ a, o = some a ∧ f a = some y := by
  cases o <;> simp at h; exact ⟨_, rfl, h⟩

private theorem match_some2_eval {α β : Type} {o0 o1 : Option α} {a b : α}
    {f : α → α → Option β} (h0 : o0 = some a) (h1 : o1 = some b) :
    (match o0, o1 with | some x, some y => f x y | _, _ => none) = f a b := by
  rcases h0 with rfl; rcases h1 with rfl; rfl

private theorem ite_none_eval {β : Type} {b : Bool} {x : Option β} (hb : b = false) :
    (if b = true then none else x) = x := by
  rw [hb]; rfl

private theorem match_opt_eval {α β : Type} {o : Option α} {a : α} {f : α → Option β}
    (ho : o = some a) : (match o with | none => none | some x => f x) = f a := by
  rcases ho with rfl; rfl

theorem extractAffGeom3?_sound (hLit : Literature) {n q p fDeg a0 : ℕ}
    [Fact p.Prime] [Fintype (GaloisField p fDeg)]
    (hn : 0 < n) (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg) (hnq : n = q ^ a0)
    {G : Subgroup (Perm (Fin n))} {out3 : List (List (Finset (Fin n)))}
    (hout : Geometry.OrbitOK G out3) {ac : AffCoords n q a0}
    (hExt : extractAffGeom3? hn q a0 out3 = some ac) :
    3 ≤ q ∧ 3 ≤ a0 ∧ checkFieldOps q ac.ops = true ∧
    ∃ (hOps : checkFieldOps q ac.ops = true)
      (e : let _ : Field (FFCarrier q ac.ops) := ac.ops.toField hOps;
        FFCarrier q ac.ops ≃+* GaloisField p fDeg)
      (ι : Fin n ≃ (Fin a0 → GaloisField p fDeg)),
      (∀ x j, ι x j = e ⟨ac.coord x j⟩) ∧
      (∀ v, ac.uncoord v = ι.symm (fun j => e ⟨v j⟩)) ∧
      ac.coord ac.origin = (fun _ => ac.ops.zero) ∧
      Geometry.tr ι G ≤ AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) ∧
      (∀ x y z : Fin a0 → GaloisField p fDeg, x ≠ y → x ≠ z → y ≠ z →
        ({x, y, z} : Finset (Fin a0 → GaloisField p fDeg)) ∈ Geometry.Cstar (Geometry.tr ι G) →
        AffOnLine (K := GaloisField p fDeg) x y z) ∧
      (∀ x y z : Fin n,
        Geometry.lineRel G x y z ↔ AffOnLine (K := GaloisField p fDeg) (ι x) (ι y) (ι z)) := by
  unfold extractAffGeom3? at hExt
  by_cases hq3 : q < 3
  · rw [dite_eq_left hq3] at hExt; cases hExt
  rw [dite_eq_right hq3] at hExt
  by_cases ha3 : a0 < 3
  · rw [dite_eq_left ha3] at hExt; cases hExt
  rw [dite_eq_right ha3] at hExt
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let Lb := Geometry.lineB out3
  let k := a0 - 2
  let bs := Geometry.gseq Lb
  let o := Geometry.affO bs
  let LbHat := Geometry.LHatB Lb o
  let F := Geometry.affFrame Lb bs k
  let bList := Geometry.baseList LbHat F
  by_cases hlen : bList.length ≠ q
  · rw [dite_eq_left hlen] at hExt; cases hExt
  rw [dite_eq_right hlen] at hExt
  let idxOf : Fin (Geometry.hatN Lb o) → Option (Fin q) := fun z =>
    let idx := bList.findIdx (· == z)
    if h : idx < q then some ⟨idx, h⟩ else none
  let getB : Fin q → Fin (Geometry.hatN Lb o) := fun i => bList[i.1]'(by omega)
  let body1 : Fin q → Fin q → Option (AffCoords n q a0) := fun z0 z1 =>
    let closedAdd := (List.finRange q).all fun i => (List.finRange q).all fun j =>
      (idxOf (Geometry.addP LbHat F (getB i) (getB j))).isSome
    let closedMul := (List.finRange q).all fun i => (List.finRange q).all fun j =>
      (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).isSome
    if !(closedAdd && closedMul) then none
    else
      let addFn : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.addP LbHat F (getB i) (getB j))).getD z0
      let mulFn : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).getD z0
      let negFn : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => addFn i j == z0).getD z0
      let invFn : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => mulFn i j == z1).getD z0
      let ops : FFOps q := ⟨z0, z1, addFn, negFn, mulFn, invFn⟩
      if !checkFieldOps q ops then none
      else
        let allInB := (List.finRange n).all fun x => (List.finRange a0).all fun j =>
          (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).isSome
        if !allInB then none
        else
          let coord : Fin n → Fin a0 → Fin q := fun x j =>
            (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).getD z0
          if !(List.finRange a0).all (fun j => coord o j == ops.zero) then none
          else
            match buildUncoord? n hn q a0 coord with
            | none => none
            | some uncoord =>
              let lineMatch := (List.finRange n).all fun x => (List.finRange n).all fun y =>
                (List.finRange n).all fun z =>
                  Lb x y z == affOnLineB q a0 ops (coord x) (coord y) (coord z)
              if !lineMatch then none
              else some ⟨ops, o, coord, uncoord⟩
  have hExt0 : (match idxOf (Geometry.zeroP F), idxOf (Geometry.oneP F) with
      | some z0, some z1 => body1 z0 z1 | _, _ => none) = some ac := hExt
  have hExt1_ex : ∃ z0 z1, body1 z0 z1 = some ac := by
    cases h0 : idxOf (Geometry.zeroP F) with
    | none => rw [h0] at hExt0; cases hExt0
    | some z0 =>
      cases h1 : idxOf (Geometry.oneP F) with
      | none => rw [h0, h1] at hExt0; cases hExt0
      | some z1 => rw [h0, h1] at hExt0; exact ⟨z0, z1, hExt0⟩
  obtain ⟨z0, z1, hExt1⟩ := hExt1_ex
  dsimp only [body1] at hExt1
  let addFn : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.addP LbHat F (getB i) (getB j))).getD z0
  let mulFn : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).getD z0
  let negFn : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => addFn i j == z0).getD z0
  let invFn : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => mulFn i j == z1).getD z0
  let ops : FFOps q := ⟨z0, z1, addFn, negFn, mulFn, invFn⟩
  let coord : Fin n → Fin a0 → Fin q := fun x j =>
    (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).getD z0
  obtain ⟨_, hExt2⟩ := ite_none_eq_some hExt1
  have hExt2' : (if !checkFieldOps q ops = true then none else
      if !((List.finRange n).all fun x => (List.finRange a0).all fun j =>
          (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).isSome) = true then none
      else if !(List.finRange a0).all (fun j => coord o j == ops.zero) = true then none
      else match buildUncoord? n hn q a0 coord with
        | none => none
        | some uncoord =>
          if !((List.finRange n).all fun x => (List.finRange n).all fun y =>
            (List.finRange n).all fun z =>
              Lb x y z == affOnLineB q a0 ops (coord x) (coord y) (coord z)) = true then none
          else some ⟨ops, o, coord, uncoord⟩) = some ac := hExt2
  obtain ⟨hOps, hExt3⟩ := ite_none_eq_some hExt2'
  obtain ⟨_, hExt4⟩ := ite_none_eq_some hExt3
  obtain ⟨hOrig, hExt5⟩ := ite_none_eq_some hExt4
  have hExt6_ex : ∃ uncoord, buildUncoord? n hn q a0 coord = some uncoord ∧
      (if !((List.finRange n).all fun x => (List.finRange n).all fun y =>
          (List.finRange n).all fun z =>
            Lb x y z == affOnLineB q a0 ops (coord x) (coord y) (coord z)) = true then none
        else some (AffCoords.mk ops o coord uncoord)) = some ac := by
    cases hUnc : buildUncoord? n hn q a0 coord with
    | none => rw [hUnc] at hExt5; cases hExt5
    | some uncoord => rw [hUnc] at hExt5; exact ⟨uncoord, rfl, hExt5⟩
  obtain ⟨uncoord, hUnc, hExt6⟩ := hExt6_ex
  obtain ⟨hLine, hExt7⟩ := ite_none_eq_some hExt6
  obtain ⟨rfl⟩ := Option.some.inj hExt7
  have hOpsT : checkFieldOps q ops = true := by simpa using hOps
  have hOrigT : coord o = fun _ => ops.zero := funext fun j => by
    simp only [Bool.not_eq_false', decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at hOrig
    exact hOrig j
  have hLineT : ∀ x y z : Fin n,
      Geometry.lineB out3 x y z = affOnLineB q a0 ops (coord x) (coord y) (coord z) := by
    simp only [Bool.not_eq_false', decide_eq_true_eq, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at hLine
    exact hLine
  let _ : Field (FFCarrier q ops) := ops.toField hOpsT
  obtain ⟨e⟩ := exists_ringEquiv_galoisField (p := p) (fDeg := fDeg) hf hq ops hOpsT
  have hqpos : 0 < q := by omega
  obtain ⟨hL, hR⟩ := buildUncoord?_sound hn hqpos hnq coord uncoord hUnc
  let ρ : Fin q ≃ GaloisField p fDeg :=
    { toFun := fun x => e ⟨x⟩
      invFun := fun y => (e.symm y).val
      left_inv := fun x => congrArg FFCarrier.val (e.symm_apply_apply ⟨x⟩)
      right_inv := fun y => e.apply_symm_apply y }
  let ι : Fin n ≃ (Fin a0 → GaloisField p fDeg) :=
    { toFun := fun x j => ρ (coord x j)
      invFun := fun v => uncoord (fun j => ρ.symm (v j))
      left_inv := fun x => by
        change uncoord (fun j => ρ.symm (ρ (coord x j))) = x
        simp only [Equiv.symm_apply_apply]; exact hL x
      right_inv := fun v => funext fun j => by
        change ρ (coord (uncoord (fun k => ρ.symm (v k))) j) = v j
        rw [hR]; exact ρ.apply_symm_apply (v j) }
  have hRel : ∀ x y z : Fin n,
      Geometry.lineRel G x y z ↔ AffOnLine (K := GaloisField p fDeg) (ι x) (ι y) (ι z) := fun x y z => by
    rw [← Geometry.lineB_iff hout, hLineT x y z, affOnLineB_iff ops hOpsT e]
    exact Iff.rfl
  have hAGL : Geometry.tr ι G ≤ AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) := by
    let K := GaloisField p fDeg
    have hcardK : 3 ≤ Fintype.card K := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), ← hq]; omega
    intro π hπ
    obtain ⟨g, hg, hgg⟩ := Geometry.exists_of_mem_tr hπ
    refine hLit.ftpgAffine K a0 (by omega) hcardK π fun x y z _ => ?_
    have hgx : π x = ι (g (ι.symm x)) := by rw [← hgg]; simp
    have hgy : π y = ι (g (ι.symm y)) := by rw [← hgg]; simp
    have hgz : π z = ι (g (ι.symm z)) := by rw [← hgg]; simp
    have hLhs : AffOnLine (K := K) x y z ↔ Geometry.lineRel G (ι.symm x) (ι.symm y) (ι.symm z) := by
      simpa using (hRel (ι.symm x) (ι.symm y) (ι.symm z)).symm
    have hRhs : AffOnLine (K := K) (π x) (π y) (π z) ↔
        Geometry.lineRel G (g (ι.symm x)) (g (ι.symm y)) (g (ι.symm z)) := by
      rw [hgx, hgy, hgz]; exact (hRel _ _ _).symm
    rw [hLhs, hRhs]
    simp only [Geometry.lineRel]
    have h1 : ι.symm z = ι.symm x ↔ g (ι.symm z) = g (ι.symm x) := ⟨fun h => by rw [h], fun h => g.injective h⟩
    have h2 : ι.symm z = ι.symm y ↔ g (ι.symm z) = g (ι.symm y) := ⟨fun h => by rw [h], fun h => g.injective h⟩
    have h3 : ({ι.symm x, ι.symm y, ι.symm z} : Finset (Fin n)) ∈ Geometry.Cstar G ↔
        ({g (ι.symm x), g (ι.symm y), g (ι.symm z)} : Finset (Fin n)) ∈ Geometry.Cstar G := by
      rw [← Geometry.map_triple]; exact cstar_map_iff hg _
    rw [h1, h2, h3]
  refine ⟨by omega, by omega, hOpsT, hOpsT, e, ι, fun _ _ => rfl, fun v => ?_, hOrigT, hAGL, ?_, hRel⟩
  · change uncoord v = uncoord (fun j => ρ.symm (ρ (v j)))
    simp only [Equiv.symm_apply_apply]
  · intro x y z _ _ _ hcs
    have h1 := (cstar_tr_iff ι G {x, y, z}).1 hcs
    have h1' : ({ι.symm x, ι.symm y, ι.symm z} : Finset (Fin n)) ∈ Geometry.Cstar G := by
      simpa only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding] using h1
    have h2 := (hRel (ι.symm x) (ι.symm y) (ι.symm z)).1 (Or.inr (Or.inr h1'))
    simpa using h2

theorem extractAffGeom3?_complete {n q p fDeg a0 : ℕ} [Fact p.Prime]
    (hn : 0 < n) (hf : 1 ≤ fDeg) (hq : q = p ^ fDeg) (hq3 : 3 ≤ q) (ha3 : 3 ≤ a0) (hnq : n = q ^ a0)
    {G : Subgroup (Perm (Fin n))} {out3 : List (List (Finset (Fin n)))}
    (hout : Geometry.OrbitOK G out3)
    (ι : Fin n ≃ (Fin a0 → GaloisField p fDeg))
    (hcstar_iff : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      (({x, y, z} : Finset (Fin n)) ∈ Geometry.Cstar G ↔
        AffOnLine (K := GaloisField p fDeg) (ι x) (ι y) (ι z))) :
    ∃ ac, extractAffGeom3? hn q a0 out3 = some ac := by
  let K := GaloisField p fDeg
  let _ : Fintype K := Fintype.ofFinite K
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hcardK : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega), hq]
  have h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1 := by
    by_contra h; push Not at h
    have hle : Fintype.card K ≤ 2 := by
      have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun c _ => by
        by_cases hc : c = 0
        · simp [hc]
        · simp [h c hc]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  let Lb := Geometry.lineB out3
  let k := a0 - 2
  have hk2 : k + 2 = a0 := by omega
  let ιk : Fin n ≃ (Fin (k + 2) → K) := ι.trans (Equiv.piCongrLeft' (fun _ => K) (finCongr hk2.symm))
  have hι : Geometry.IsLineIso (Geometry.LR Lb) (AffOnLine (K := K)) ιk := fun x y z hxy => by
    change Geometry.lineB out3 x y z = true ↔ AffOnLine (K := K) (ιk x) (ιk y) (ιk z)
    rw [Geometry.lineB_iff hout]
    have haff : AffOnLine (K := K) (ιk x) (ιk y) (ιk z) ↔ AffOnLine (K := K) (ι x) (ι y) (ι z) := by
      constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, funext fun j => ?_⟩
      · have h1 := congrFun ht ((finCongr hk2.symm) j)
        simpa [ιk] using h1
      · have h1 := congrFun ht ((finCongr hk2) j)
        simpa [ιk] using h1
    rw [haff]
    unfold Geometry.lineRel
    by_cases hzx : z = x
    · subst hzx; exact ⟨fun _ => ⟨0, by simp⟩, fun _ => Or.inl rfl⟩
    by_cases hzy : z = y
    · subst hzy; exact ⟨fun _ => ⟨1, by simp⟩, fun _ => Or.inr (Or.inl rfl)⟩
    · simp only [hzx, hzy, false_or]
      exact hcstar_iff x y z hxy (Ne.symm hzx) (Ne.symm hzy)
  let bs := Geometry.gseq Lb
  let o := Geometry.affO bs
  let LbHat := Geometry.LHatB Lb o
  let F := Geometry.affFrame Lb bs k
  let bList := Geometry.baseList LbHat F
  have hw := Geometry.gseq_aff_indep Lb h3 hι (k + 2) le_rfl
  obtain ⟨σ, ιp, D, ρ_aut, α, hα, hacoord, hα0, _⟩ := Geometry.exists_adata Lb bs h3 hι hw
  have hbList_nd : bList.Nodup := (List.nodup_finRange _).filter _
  have hbList_mem : ∀ z, z ∈ bList ↔ Geometry.OnBase (Geometry.LR LbHat) F.e z := fun z =>
    Geometry.mem_baseList LbHat F
  have hbList_len : bList.length = q := by
    let eB : Fin bList.length ≃ K :=
      Equiv.ofBijective (fun i => σ (bList[i.1]))
        ⟨fun i j h => by
          have hi : Geometry.OnBase (Geometry.LR LbHat) F.e (bList[i.1]) := (hbList_mem _).1 (List.getElem_mem i.2)
          have hj : Geometry.OnBase (Geometry.LR LbHat) F.e (bList[j.1]) := (hbList_mem _).1 (List.getElem_mem j.2)
          have heq := D.inj _ _ hi hj h
          exact Fin.ext ((List.Nodup.getElem_inj_iff hbList_nd).1 heq),
         fun c => by
          obtain ⟨s, hsB, hsc⟩ := D.surj c
          obtain ⟨i, hi, his⟩ := List.getElem_of_mem ((hbList_mem s).2 hsB)
          exact ⟨⟨i, hi⟩, by dsimp only; rw [his]; exact hsc⟩⟩
    rw [← Fintype.card_fin bList.length, Fintype.card_congr eB, hcardK]
  let idxOf : Fin (Geometry.hatN Lb o) → Option (Fin q) := fun z =>
    let idx := bList.findIdx (· == z)
    if h : idx < q then some ⟨idx, h⟩ else none
  let getB : Fin q → Fin (Geometry.hatN Lb o) := fun i => bList[i.1]'(by omega)
  have hidx_getB : ∀ i : Fin q, idxOf (getB i) = some i := fun i => by
    dsimp only [idxOf, getB]
    have hfi := findIdx_eq_of_nodup (fun a b : Fin (Geometry.hatN Lb o) => a == b)
      (fun a b => beq_iff_eq) bList hbList_nd i.1 (by omega)
    have hfi' : bList.findIdx (· == bList[i.1]'(by omega)) = i.1 := hfi
    rw [hfi', dif_pos i.2]
  have hidx_of_base : ∀ z, Geometry.OnBase (Geometry.LR LbHat) F.e z →
      ∃ i : Fin q, idxOf z = some i ∧ getB i = z := fun z hz => by
    obtain ⟨j, hj, hjz⟩ := List.getElem_of_mem ((hbList_mem z).2 hz)
    refine ⟨⟨j, by omega⟩, ?_, hjz⟩
    rw [← hjz]; exact hidx_getB ⟨j, by omega⟩
  obtain ⟨z0, hz0, hget0⟩ := hidx_of_base (Geometry.zeroP F) D.zeroB
  obtain ⟨z1, hz1, hget1⟩ := hidx_of_base (Geometry.oneP F) D.oneB
  let eK : Fin q → K := fun i => σ (getB i)
  have heK_inj : Function.Injective eK := fun i j h => by
    have hi : Geometry.OnBase (Geometry.LR LbHat) F.e (getB i) := (hbList_mem _).1 (List.getElem_mem _)
    have hj : Geometry.OnBase (Geometry.LR LbHat) F.e (getB j) := (hbList_mem _).1 (List.getElem_mem _)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hbList_nd).1 (D.inj _ _ hi hj h))
  have heK_bij : Function.Bijective eK :=
    (Fintype.bijective_iff_injective_and_card eK).2 ⟨heK_inj, by rw [Fintype.card_fin, hcardK]⟩
  have hclosedAdd : ((List.finRange q).all fun i => (List.finRange q).all fun j =>
      (idxOf (Geometry.addP LbHat F (getB i) (getB j))).isSome) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro i j
    have hi := (hbList_mem (getB i)).1 (List.getElem_mem _)
    have hj := (hbList_mem (getB j)).1 (List.getElem_mem _)
    obtain ⟨r, hr, _⟩ := hidx_of_base _ (D.closed _ _ hi hj).1
    rw [hr]; rfl
  have hclosedMul : ((List.finRange q).all fun i => (List.finRange q).all fun j =>
      (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).isSome) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro i j
    have hi := (hbList_mem (getB i)).1 (List.getElem_mem _)
    have hj := (hbList_mem (getB j)).1 (List.getElem_mem _)
    obtain ⟨r, hr, _⟩ := hidx_of_base _ (D.closed _ _ hi hj).2
    rw [hr]; rfl
  let addFn : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.addP LbHat F (getB i) (getB j))).getD z0
  let mulFn : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).getD z0
  let negFn : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => addFn i j == z0).getD z0
  let invFn : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => mulFn i j == z1).getD z0
  let ops : FFOps q := ⟨z0, z1, addFn, negFn, mulFn, invFn⟩
  have heK0 : eK z0 = 0 := by dsimp only [eK]; rw [hget0]; exact D.zero
  have heK1 : eK z1 = 1 := by dsimp only [eK]; rw [hget1]; exact D.one
  have heK_add : ∀ i j, eK (addFn i j) = eK i + eK j := fun i j => by
    have hi := (hbList_mem (getB i)).1 (List.getElem_mem _)
    have hj := (hbList_mem (getB j)).1 (List.getElem_mem _)
    obtain ⟨r, hr, hgr⟩ := hidx_of_base _ (D.closed _ _ hi hj).1
    dsimp only [eK, addFn]; rw [hr, Option.getD_some, hgr]; exact D.add _ _ hi hj
  have heK_mul : ∀ i j, eK (mulFn i j) = eK i * eK j := fun i j => by
    have hi := (hbList_mem (getB i)).1 (List.getElem_mem _)
    have hj := (hbList_mem (getB j)).1 (List.getElem_mem _)
    obtain ⟨r, hr, hgr⟩ := hidx_of_base _ (D.closed _ _ hi hj).2
    dsimp only [eK, mulFn]; rw [hr, Option.getD_some, hgr]; exact D.mul _ _ hi hj
  have heK_neg : ∀ i, eK (negFn i) = -eK i := fun i => by
    obtain ⟨j₀, hj₀⟩ := heK_bij.2 (-eK i)
    have hj0_ok : (addFn i j₀ == z0) = true := by
      simp only [beq_iff_eq]; apply heK_inj; rw [heK_add, hj₀, add_neg_cancel, heK0]
    dsimp only [negFn]
    cases hf : (List.finRange q).find? (fun j => addFn i j == z0) with
    | none => exact absurd (List.find?_eq_none.1 hf j₀ (List.mem_finRange j₀)) (by simp [hj0_ok])
    | some j =>
      have hj := beq_iff_eq.1 (List.find?_some (p := fun j => addFn i j == z0) hf)
      have hsum := congrArg eK hj; rw [heK_add, heK0] at hsum
      exact eq_neg_of_add_eq_zero_right hsum
  have heK_inv : ∀ i, i ≠ z0 → eK (invFn i) = (eK i)⁻¹ := fun i hi => by
    have hne : eK i ≠ 0 := fun h => hi (heK_inj (h.trans heK0.symm))
    obtain ⟨j₀, hj₀⟩ := heK_bij.2 (eK i)⁻¹
    have hj0_ok : (mulFn i j₀ == z1) = true := by
      simp only [beq_iff_eq]; apply heK_inj; rw [heK_mul, hj₀, mul_inv_cancel₀ hne, heK1]
    dsimp only [invFn]
    cases hf : (List.finRange q).find? (fun j => mulFn i j == z1) with
    | none => exact absurd (List.find?_eq_none.1 hf j₀ (List.mem_finRange j₀)) (by simp [hj0_ok])
    | some j =>
      have hj := beq_iff_eq.1 (List.find?_some (p := fun j => mulFn i j == z1) hf)
      have hprod := congrArg eK hj; rw [heK_mul, heK1] at hprod
      exact eq_inv_of_mul_eq_one_right hprod
  have hOps : checkFieldOps q ops = true :=
    checkFieldOps_of_equiv ops eK heK_inj heK0 heK1 heK_add heK_neg heK_mul heK_inv
  have hallInB : ((List.finRange n).all fun x => (List.finRange a0).all fun j =>
      (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).isSome) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies]
    intro x j
    obtain ⟨r, hr, _⟩ := hidx_of_base _ (D.base (Geometry.ptN Lb bs x) (⟨j.1, by omega⟩ : Fin (k + 2)).succ)
    unfold Geometry.acoord; rw [hr]; rfl
  let coord : Fin n → Fin a0 → Fin q := fun x j =>
    (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).getD z0
  have hcoord_val : ∀ x (j : Fin a0), eK (coord x j) =
      ρ_aut ((α (ιk x)) ⟨j.1, by omega⟩) := fun x j => by
    obtain ⟨r, hr, hgr⟩ := hidx_of_base _ (D.base (Geometry.ptN Lb bs x) (⟨j.1, by omega⟩ : Fin (k + 2)).succ)
    have h1 : coord x j = r := by dsimp only [coord]; unfold Geometry.acoord; rw [hr]; rfl
    rw [h1]; dsimp only [eK]; rw [hgr]
    exact congrFun (hacoord x) ⟨j.1, by omega⟩
  have hOrig : ((List.finRange a0).all fun j => coord o j == ops.zero) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    intro j; apply heK_inj; rw [hcoord_val, hα0, Pi.zero_apply, map_zero, heK0]
  have hcoord_bij : Function.Bijective coord := by
    refine (Fintype.bijective_iff_injective_and_card coord).2 ⟨fun x y hxy => ?_, by simp [hnq]⟩
    apply ιk.injective; apply α.injective
    funext j
    have hj := congrArg eK (congrFun hxy ⟨j.1, by omega⟩)
    rw [hcoord_val, hcoord_val] at hj
    exact ρ_aut.injective hj
  obtain ⟨uncoord, hUnc⟩ := buildUncoord?_complete hn (by omega) hnq coord hcoord_bij
  let _ : Field (FFCarrier q ops) := ops.toField hOps
  let eRing : FFCarrier q ops ≃+* K :=
    { toEquiv := Equiv.ofBijective (fun c : FFCarrier q ops => eK c.val)
        ⟨fun a b h => by cases a; cases b; exact congrArg FFCarrier.mk (heK_inj h),
         fun y => by obtain ⟨i, rfl⟩ := heK_bij.2 y; exact ⟨⟨i⟩, rfl⟩⟩
      map_mul' := fun a b => heK_mul a.val b.val
      map_add' := fun a b => heK_add a.val b.val }
  have hLine : ((List.finRange n).all fun x => (List.finRange n).all fun y =>
      (List.finRange n).all fun z =>
        Lb x y z == affOnLineB q a0 ops (coord x) (coord y) (coord z)) = true := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
    intro x y z
    apply Bool.eq_iff_iff.2
    rw [affOnLineB_iff ops hOps eRing]
    have h1 : Lb x y z = true ↔ AffOnLine (K := K) (ιk x) (ιk y) (ιk z) := by
      by_cases hxy : x = y
      · subst hxy
        rw [Geometry.lineB_iff hout]
        constructor
        · rintro (rfl | rfl | hcs)
          · exact ⟨0, by simp⟩
          · exact ⟨0, by simp⟩
          · exfalso
            have h3 := hcs.1
            have hle : ({x, x, z} : Finset (Fin n)).card ≤ 2 := by
              rw [Finset.insert_idem]; exact Finset.card_le_two
            omega
        · rintro ⟨t, ht⟩
          have hzx : z = x := ιk.injective (by simpa using ht)
          exact Or.inl hzx
      · exact hι x y z hxy
    rw [h1]
    have hAGL_α : α ∈ AGammaL K (Fin (k + 2) → K) := by
      obtain ⟨L, hL, b, hb⟩ := hα; exact ⟨L, GLV_le_GammaL K _ hL, b, hb⟩
    have haff1 : AffOnLine (K := K) (ιk x) (ιk y) (ιk z) ↔
        AffOnLine (K := K) (α (ιk x)) (α (ιk y)) (α (ιk z)) :=
      ⟨Geometry.affOnLine_of_mem_AGammaL hAGL_α, fun h => by
        have := Geometry.affOnLine_of_mem_AGammaL ((AGammaL K _).inv_mem hAGL_α) h
        simpa using this⟩
    rw [haff1]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨ρ_aut t, funext fun j => ?_⟩
      change eK (coord z j) = eK (coord x j) + ρ_aut t * (eK (coord y j) - eK (coord x j))
      rw [hcoord_val, hcoord_val, hcoord_val, ← map_sub, ← map_mul, ← map_add]
      exact congrArg ρ_aut (by simpa using congrFun ht ⟨j.1, by omega⟩)
    · rintro ⟨t, ht⟩
      refine ⟨ρ_aut.symm t, funext fun j => ?_⟩
      apply ρ_aut.injective
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      rw [map_add, map_mul, map_sub, ρ_aut.apply_symm_apply]
      have h := congrFun ht ⟨j.1, by omega⟩
      change eK (coord z ⟨j.1, by omega⟩) = eK (coord x ⟨j.1, by omega⟩) +
        t * (eK (coord y ⟨j.1, by omega⟩) - eK (coord x ⟨j.1, by omega⟩)) at h
      simpa [hcoord_val] using h
  refine ⟨⟨ops, o, coord, uncoord⟩, ?_⟩
  unfold extractAffGeom3?
  rw [dite_eq_right (by omega : ¬ q < 3), dite_eq_right (by omega : ¬ a0 < 3),
    dite_eq_right (by omega : ¬ bList.length ≠ q)]
  let body1 : Fin q → Fin q → Option (AffCoords n q a0) := fun z0' z1' =>
    let closedAdd := (List.finRange q).all fun i => (List.finRange q).all fun j =>
      (idxOf (Geometry.addP LbHat F (getB i) (getB j))).isSome
    let closedMul := (List.finRange q).all fun i => (List.finRange q).all fun j =>
      (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).isSome
    if !(closedAdd && closedMul) then none
    else
      let addFn' : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.addP LbHat F (getB i) (getB j))).getD z0'
      let mulFn' : Fin q → Fin q → Fin q := fun i j => (idxOf (Geometry.mulP LbHat F (getB i) (getB j))).getD z0'
      let negFn' : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => addFn' i j == z0').getD z0'
      let invFn' : Fin q → Fin q := fun i => ((List.finRange q).find? fun j => mulFn' i j == z1').getD z0'
      let ops' : FFOps q := ⟨z0', z1', addFn', negFn', mulFn', invFn'⟩
      if !checkFieldOps q ops' then none
      else
        let allInB := (List.finRange n).all fun x => (List.finRange a0).all fun j =>
          (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).isSome
        if !allInB then none
        else
          let coord' : Fin n → Fin a0 → Fin q := fun x j =>
            (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).getD z0'
          if !(List.finRange a0).all (fun j => coord' o j == ops'.zero) then none
          else
            match buildUncoord? n hn q a0 coord' with
            | none => none
            | some uncoord' =>
              let lineMatch := (List.finRange n).all fun x => (List.finRange n).all fun y =>
                (List.finRange n).all fun z =>
                  Lb x y z == affOnLineB q a0 ops' (coord' x) (coord' y) (coord' z)
              if !lineMatch then none
              else some ⟨ops', o, coord', uncoord'⟩
  change (match idxOf (Geometry.zeroP F), idxOf (Geometry.oneP F) with
      | some z0', some z1' => body1 z0' z1' | _, _ => none) = some ⟨ops, o, coord, uncoord⟩
  rw [hz0, hz1]
  dsimp only [body1]
  refine (ite_none_eval (by rw [hclosedAdd, hclosedMul]; rfl)).trans ?_
  change (if !checkFieldOps q ops = true then none else
      if !((List.finRange n).all fun x => (List.finRange a0).all fun j =>
          (idxOf (Geometry.acoord Lb bs (k := k) x ⟨j.1, by omega⟩)).isSome) = true then none
      else if !(List.finRange a0).all (fun j => coord o j == ops.zero) = true then none
      else match buildUncoord? n hn q a0 coord with
        | none => none
        | some uncoord' =>
          if !((List.finRange n).all fun x => (List.finRange n).all fun y =>
            (List.finRange n).all fun z =>
              Lb x y z == affOnLineB q a0 ops (coord x) (coord y) (coord z)) = true then none
          else some (AffCoords.mk ops o coord uncoord')) = some (AffCoords.mk ops o coord uncoord)
  refine (ite_none_eval (by rw [hOps]; rfl)).trans ?_
  refine (ite_none_eval (by rw [hallInB]; rfl)).trans ?_
  refine (ite_none_eval (by rw [hOrig]; rfl)).trans ?_
  rw [hUnc]
  refine (ite_none_eval (by rw [hLine]; rfl)).trans rfl


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

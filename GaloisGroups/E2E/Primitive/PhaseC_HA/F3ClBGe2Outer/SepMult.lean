import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Outer.SepPairs

/-!
# `E_mult` Completeness, `S₀`-Invariance, and `E_spin` (`PhaseC_HA/F3ClBGe2Outer/SepMult.lean`)
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial hiding C
open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CyclotomicSLP
open GaloisGroups.E2E.Primitive.PhaseB_PA_Classical

noncomputable section
section SepMult

variable {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {M : F3ClBGe2Model f.natDegree}

/-! ### Section 4: `GalLab`-Stable Ghost Family and `E_mult` Completeness -/

def c2OuterFamAt0 [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (ζ : Fin (M.p ^ M.dQ)) :
    List (List (Fin 3 → Fin f.natDegree)) :=
  let Q := M.p ^ M.dQ; let eZ := zvecEquivFin M.p M.dQ M.hp
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  let normVecsB := allNormVecsListQ C.ops subElems M.b
  let nzA := (allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
    (List.finRange M.a₀).any fun i => u i != C.ops.zero
  let ofA (w : Fin M.b → Fin Q) (u : Fin M.a₀ → Fin Q) : Fin f.natDegree :=
    c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)
  let sliceFam := normVecsB.map fun w => nzA.map fun u => ![C.src0, ofA w u, ofA w u]
  let frobFam := normVecsB.flatMap fun w => (List.range M.dQ).map fun r =>
    nzA.map fun u => ![C.src0, ofA w u, ofA w (vScale C.ops (C.ops.pow ζ (M.p ^ r)) u)]
  let bucketsOf (sing : List (Fin M.a₀ → Fin Q))
      (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q) :
      List (List (Fin 3 → Fin f.natDegree)) :=
    if Q < 3 then [] else
      normVecsB.flatMap fun w =>
        let buckets := sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
          sing.foldl (fun arr2 v =>
            let val := bil u v
            if val == C.ops.zero then arr2
            else arr2.set! val.1 ((arr2.getD val.1 []) ++ [ ![C.src0, ofA w u, ofA w v] ])) arr)
          (Array.replicate Q [])
        ((List.finRange Q).filter fun c => c != C.ops.zero).map fun c => buckets.getD c.1 []
  let extraFam := match M.polar.xType with
    | .sl => []
    | .sp => match M.polar.spB with
      | none => []
      | some bMatRaw => bucketsOf nzA (ffMatBilin C.ops fun i j => eZ (bMatRaw i j))
    | .su => match M.polar.suH with
      | none => []
      | some hMatRaw =>
        let hMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (hMatRaw i j)
        let B := ffHermBilin C.ops (fun x => C.ops.pow x (M.p ^ (M.dQ / 2))) hMat
        bucketsOf (nzA.filter fun u => B u u == C.ops.zero) B
    | .orth => match M.polar.omegaQ with
      | none => []
      | some qMatRaw =>
        let qMat : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => eZ (qMatRaw i j)
        bucketsOf (nzA.filter fun u => evalQuadMat C.ops M.a₀ qMat u == C.ops.zero) (ffPolarBilin C.ops qMat)
  sliceFam ++ frobFam ++ extraFam

def c2OuterFam [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (ζ : Fin (M.p ^ M.dQ)) :
    List (List (Fin 3 → Fin f.natDegree)) :=
  (List.finRange f.natDegree).flatMap fun o =>
    (c2OuterFamAt0 C ζ).map fun S => S.map fun tup i => c2TrO C o (tup i)

private def c2Buckets [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (sing : List (Fin M.a₀ → Fin (M.p ^ M.dQ)))
    (bil : (Fin M.a₀ → Fin (M.p ^ M.dQ)) → (Fin M.a₀ → Fin (M.p ^ M.dQ)) → Fin (M.p ^ M.dQ))
    (w : Fin M.b → Fin (M.p ^ M.dQ)) : Array (List (Fin 3 → Fin f.natDegree)) :=
  sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
    sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
      arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] ])) arr) (Array.replicate (M.p ^ M.dQ) [])

lemma c2OuterFam_bounds [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {ζ : Fin (M.p ^ M.dQ)} :
    let fam := c2OuterFam C ζ
    let pairs := c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ
    fam.length ≤ f.natDegree ^ 3 + f.natDegree ^ 2 ∧
    (∀ S ∈ fam, S.Nodup) ∧
    (∀ S ∈ fam, S.length ≤ maxPairLen pairs) ∧
    (∀ p ∈ pairs, p.1 ∈ fam ∧ p.2 ∈ fam) := by
  intro fam pairs
  let Q := M.p ^ M.dQ; let q := M.p ^ M.f₀
  have hp2 : 2 ≤ M.p := Fact.out (p := M.p.Prime) |>.two_le
  have hQ2 : 2 ≤ Q := le_trans hp2 (Nat.le_self_pow (by have := C.hdQ1; omega) M.p)
  have h6b : 6 * M.b ≤ M.a₀ := C.hV.2.2.2.1
  have hk1 : 1 ≤ M.k := C.hV.2.1
  have hb2 : 2 ≤ M.b := M.hb
  have hq_le_Q : q ≤ Q := by
    dsimp only [q, Q]; rw [M.hdQ]; exact Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left M.f₀ hk1)
  have hn_eq : f.natDegree = Q ^ (M.a₀ * M.b) := by
    calc f.natDegree = M.p ^ M.e := M.hn
      _ = M.p ^ (M.dQ * (M.a₀ * M.b)) := by rw [M.he, mul_assoc]
      _ = Q ^ (M.a₀ * M.b) := by dsimp only [Q]; rw [pow_mul]
  have hQa_le_n : Q ^ M.a₀ ≤ f.natDegree := by
    calc Q ^ M.a₀ ≤ Q ^ (M.a₀ * M.b) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right M.a₀ (by omega))
      _ = f.natDegree := hn_eq.symm
  have hnorm_len := c2_normVecsB_len_le C
  have hdQ_lt_Q : M.dQ < Q := Nat.lt_pow_self (by omega : 1 < M.p)
  have hat0_len : (c2OuterFamAt0 C ζ).length ≤ f.natDegree := by
    dsimp only [c2OuterFamAt0]
    set normVecsB := allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b
    simp only [List.length_append, List.length_map]
    have h2 : ∀ {α : Type} (F : (Fin M.b → Fin Q) → ℕ → α),
        (normVecsB.flatMap fun w => (List.range M.dQ).map (F w)).length = normVecsB.length * M.dQ := fun F => by
      rw [List.length_flatMap]; simp [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [h2]
    have hbuck_len : ∀ {α : Type} (F : (Fin M.b → Fin Q) → Fin Q → α),
        (if Q < 3 then ([] : List α) else normVecsB.flatMap fun w =>
          ((List.finRange Q).filter fun c => c != C.ops.zero).map (F w)).length ≤ normVecsB.length * Q := by
      intro α F; split_ifs
      · simp
      · refine list_flatMap_length_le _ _ _ fun _ _ => ?_
        rw [List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
    have hsum_bd : normVecsB.length + normVecsB.length * M.dQ + normVecsB.length * Q ≤ f.natDegree := by
      have h1dQ : 1 + M.dQ ≤ Q := by omega
      calc normVecsB.length + normVecsB.length * M.dQ + normVecsB.length * Q
          = normVecsB.length * (1 + M.dQ + Q) := by ring
        _ ≤ q ^ M.b * (2 * Q) := Nat.mul_le_mul hnorm_len (by omega)
        _ ≤ Q ^ M.b * (Q * Q) := Nat.mul_le_mul (Nat.pow_le_pow_left hq_le_Q _) (by nlinarith)
        _ = Q ^ (M.b + 2) := by rw [← sq, ← pow_add]
        _ ≤ Q ^ M.a₀ := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ f.natDegree := hQa_le_n
    refine Nat.le_trans (Nat.add_le_add_left ?_ _) hsum_bd
    cases M.polar.xType <;> dsimp only
    · simp
    · cases M.polar.spB <;> [simp; exact hbuck_len _]
    · cases M.polar.suH <;> [simp; exact hbuck_len _]
    · cases M.polar.omegaQ <;> [simp; exact hbuck_len _]
  have hfam_len : fam.length ≤ f.natDegree ^ 3 + f.natDegree ^ 2 := by
    have h1 : fam.length = f.natDegree * (c2OuterFamAt0 C ζ).length := by
      dsimp only [fam, c2OuterFam]
      rw [List.length_flatMap]
      simp [List.map_const', List.sum_replicate, smul_eq_mul]
    rw [h1]
    have h2 : f.natDegree * (c2OuterFamAt0 C ζ).length ≤ f.natDegree ^ 2 := by
      rw [sq]; exact Nat.mul_le_mul_left _ hat0_len
    omega
  have hat0_nd : ∀ S ∈ c2OuterFamAt0 C ζ, S.Nodup := by
    intro S hS
    letI := C.alg
    have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
    have h1_sub : C.ops.one ∈ c2SubElemsQ M.p M.dQ M.f₀ C.ops := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
    have h0_sub : C.ops.zero ∈ c2SubElemsQ M.p M.dQ M.f₀ C.ops := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
    have hofA_inj : ∀ w ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b,
        Function.Injective fun u : Fin M.a₀ → Fin Q =>
          c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i) := fun w hw => by
      obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
      exact c2_ofA_inj C ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩
    have hnd_nzA : ((allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
        (List.finRange M.a₀).any fun i => u i != C.ops.zero).Nodup :=
      (allVecsListQ_nodup (List.nodup_finRange Q) M.a₀).filter _
    dsimp only [c2OuterFamAt0] at hS
    simp only [List.mem_append] at hS
    rcases hS with (hS | hS) | hS
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hS
      exact hnd_nzA.map fun u₁ u₂ heq => hofA_inj w hw (congrFun heq 1)
    · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hS
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hw'
      exact hnd_nzA.map fun u₁ u₂ heq => hofA_inj w hw (congrFun heq 1)
    · have hbuck_nd : ∀ (sing : List (Fin M.a₀ → Fin Q)), sing.Nodup →
          ∀ (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q) (S : List (Fin 3 → Fin f.natDegree)),
          S ∈ (if Q < 3 then [] else (allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).flatMap fun w =>
            ((List.finRange Q).filter fun c => c != C.ops.zero).map fun c =>
              (sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
                sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
                  arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
                    c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] ])) arr) (Array.replicate Q [])).getD c.1 []) → S.Nodup := by
        intro sing hsnd bil S hS'
        split_ifs at hS'; · simp at hS'
        obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hS'
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hw'
        exact (c2_formBucketPairs_inv C.ops C.src0 _ (hofA_inj w hw) sing hsnd bil (by omega)).2.1 c
      cases hxt : M.polar.xType <;> rw [hxt] at hS <;> dsimp only at hS
      · simp at hS
      · cases hsp : M.polar.spB <;> rw [hsp] at hS <;> dsimp only at hS
        · simp at hS
        · exact hbuck_nd _ hnd_nzA _ S hS
      · cases hsu : M.polar.suH <;> rw [hsu] at hS <;> dsimp only at hS
        · simp at hS
        · exact hbuck_nd _ (hnd_nzA.filter _) _ S hS
      · cases hor : M.polar.omegaQ <;> rw [hor] at hS <;> dsimp only at hS
        · simp at hS
        · exact hbuck_nd _ (hnd_nzA.filter _) _ S hS
  have hpairs_at0 : ∀ p ∈ pairs, p.1 ∈ c2OuterFamAt0 C ζ ∧ p.2 ∈ c2OuterFamAt0 C ζ := by
    intro p hp
    dsimp only [pairs, c2OuterSepPairs] at hp
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨w₁, hw1, hw1'⟩ := List.mem_flatMap.1 hp
      obtain ⟨w₂, hw2, hif⟩ := List.mem_filterMap.1 hw1'
      split_ifs at hif; cases hif
      refine ⟨List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨w₁, hw1, rfl⟩)),
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨w₂, hw2, rfl⟩))⟩
    · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hp
      obtain ⟨r₁, hr1, hr1'⟩ := List.mem_flatMap.1 hw'
      obtain ⟨r₂, hr2, hif⟩ := List.mem_filterMap.1 hr1'
      split_ifs at hif; cases hif
      refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨r₁, hr1, rfl⟩⟩)),
        List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨r₂, hr2, rfl⟩⟩))⟩
    · have hmem_b : ∀ (sing : List (Fin M.a₀ → Fin Q)) (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q)
          (w : Fin M.b → Fin Q) (hw : w ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b)
          (c : Fin Q) (hc : c ∈ (List.finRange Q).filter (· != C.ops.zero)) (hQ3' : ¬ Q < 3),
          (c2Buckets C sing bil w).getD c.1 [] ∈
            (if Q < 3 then [] else (allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).flatMap fun w' =>
              ((List.finRange Q).filter fun c' => c' != C.ops.zero).map fun c' =>
                (c2Buckets C sing bil w').getD c'.1 []) := by
        intro sing bil w hw c hc hQ3'
        rw [if_neg hQ3']
        exact List.mem_flatMap.2 ⟨w, hw, List.mem_map.2 ⟨c, hc, rfl⟩⟩
      have hbuck_mem : ∀ (sing : List (Fin M.a₀ → Fin Q)) (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q) q,
          q ∈ (allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).flatMap (fun w =>
            c2FormBucketPairs C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) sing bil) →
          ¬ Q < 3 ∧ ∃ w ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b,
            ∃ c₁ ∈ (List.finRange Q).filter (· != C.ops.zero), ∃ c₂ ∈ (List.finRange Q).filter (· != C.ops.zero),
              q = ((c2Buckets C sing bil w).getD c₁.1 [], (c2Buckets C sing bil w).getD c₂.1 []) := by
        intro sing bil q hq
        obtain ⟨w, hw, hq'⟩ := List.mem_flatMap.1 hq
        unfold c2FormBucketPairs at hq'
        obtain ⟨c₁, hc1, hc2⟩ := List.mem_flatMap.1 hq'
        obtain ⟨c₂, hc2', rfl⟩ := List.mem_map.1 hc2
        have h1' : c₁ ≠ C.ops.zero := bne_iff_ne.1 (List.mem_filter.1 hc1).2
        have h2' : c₂ ≠ C.ops.zero := bne_iff_ne.1 ((List.mem_filter.1 (List.mem_filter.1 hc2').1).2)
        have hc2_flt : c₂ ∈ (List.finRange Q).filter (· != C.ops.zero) := (List.mem_filter.1 hc2').1
        have hne12 : c₂ ≠ c₁ := bne_iff_ne.1 (List.mem_filter.1 hc2').2
        have hcard3 : 3 ≤ Q := by
          have hfin : ({C.ops.zero, c₁, c₂} : Finset (Fin Q)).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simpa using hne12.symm
            · simp [h1'.symm, h2'.symm]
          have hle := hfin ▸ Finset.card_le_univ ({C.ops.zero, c₁, c₂} : Finset (Fin Q))
          simpa using hle
        exact ⟨by omega, w, hw, c₁, hc1, c₂, hc2_flt, rfl⟩
      cases hxt : M.polar.xType <;> rw [hxt] at hp <;> dsimp only at hp
      · simp at hp
      · cases hsp : M.polar.spB <;> rw [hsp] at hp <;> dsimp only at hp
        · simp at hp
        · obtain ⟨hQ3', w, hw, c₁, hc1, c₂, hc2, rfl⟩ := hbuck_mem _ _ p hp
          refine ⟨List.mem_append_right _ ?_, List.mem_append_right _ ?_⟩ <;>
            · dsimp only [c2OuterFamAt0]; rw [hxt, hsp]; exact hmem_b _ _ w hw _ (by assumption) hQ3'
      · cases hsu : M.polar.suH <;> rw [hsu] at hp <;> dsimp only at hp
        · simp at hp
        · obtain ⟨hQ3', w, hw, c₁, hc1, c₂, hc2, rfl⟩ := hbuck_mem _ _ p hp
          refine ⟨List.mem_append_right _ ?_, List.mem_append_right _ ?_⟩ <;>
            · dsimp only [c2OuterFamAt0]; rw [hxt, hsu]; exact hmem_b _ _ w hw _ (by assumption) hQ3'
      · cases hor : M.polar.omegaQ <;> rw [hor] at hp <;> dsimp only at hp
        · simp at hp
        · obtain ⟨hQ3', w, hw, c₁, hc1, c₂, hc2, rfl⟩ := hbuck_mem _ _ p hp
          refine ⟨List.mem_append_right _ ?_, List.mem_append_right _ ?_⟩ <;>
            · dsimp only [c2OuterFamAt0]; rw [hxt, hor]; exact hmem_b _ _ w hw _ (by assumption) hQ3'
  have hpairs_mem : ∀ p ∈ pairs, p.1 ∈ fam ∧ p.2 ∈ fam := fun p hp => by
    obtain ⟨h1, h2⟩ := hpairs_at0 p hp
    have hmap_id : ∀ S : List (Fin 3 → Fin f.natDegree),
        (S.map fun tup i => c2TrO C C.src0 (tup i)) = S := fun S => by
      induction S with | nil => rfl | cons t T ih => simp [c2TrO_src0, ih]
    refine ⟨List.mem_flatMap.2 ⟨C.src0, List.mem_finRange _, List.mem_map.2 ⟨p.1, h1, hmap_id p.1⟩⟩,
      List.mem_flatMap.2 ⟨C.src0, List.mem_finRange _, List.mem_map.2 ⟨p.2, h2, hmap_id p.2⟩⟩⟩
  have hfam_nd : ∀ S ∈ fam, S.Nodup := fun S hS => by
    obtain ⟨o, _, hS0⟩ := List.mem_flatMap.1 hS
    obtain ⟨S0', hS0', rfl⟩ := List.mem_map.1 hS0
    exact (hat0_nd S0' hS0').map fun t₁ t₂ h => funext fun i => c2TrO_inj C o (congrFun h i)
  have hfam_le : ∀ S ∈ fam, S.length ≤ maxPairLen pairs := by
    intro S hS
    obtain ⟨o, _, hS0⟩ := List.mem_flatMap.1 hS
    obtain ⟨S0', hS0', rfl⟩ := List.mem_map.1 hS0
    rw [List.length_map]
    -- Every `S0' ∈ c2OuterFamAt0 C ζ` has length ≤ some `p.1.length` in `pairs`:
    dsimp only [c2OuterFamAt0] at hS0'
    simp only [List.mem_append] at hS0'
    have hnorm_ge2 : ∃ w' ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b,
        ∃ w'' ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b, w' ≠ w'' := by
      letI := C.alg
      have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
      have h1_sub : C.ops.one ∈ c2SubElemsQ M.p M.dQ M.f₀ C.ops := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
      have h0_sub : C.ops.zero ∈ c2SubElemsQ M.p M.dQ M.f₀ C.ops := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
      let w0 := stdBasisVecQ C.ops M.b ⟨0, by omega⟩
      let w1 := stdBasisVecQ C.ops M.b ⟨1, by omega⟩
      have hw0 : w0 ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b :=
        (c2_normVecs_mem_iff C h1_sub h0_sub w0).2 ⟨⟨0, by omega⟩, fun j hj => absurd (Fin.lt_def.1 hj) (Nat.not_lt_zero j.1),
          by simp [w0, stdBasisVecQ], fun j => by dsimp only [w0, stdBasisVecQ]; split_ifs <;> assumption⟩
      have hw1 : w1 ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b :=
        (c2_normVecs_mem_iff C h1_sub h0_sub w1).2 ⟨⟨1, by omega⟩, fun j hj => by
          dsimp only [w1, stdBasisVecQ]; rw [if_neg (by simp [Fin.ne_of_lt hj])],
          by simp [w1, stdBasisVecQ], fun j => by dsimp only [w1, stdBasisVecQ]; split_ifs <;> assumption⟩
      refine ⟨w0, hw0, w1, hw1, fun h => C.h01.symm ?_⟩
      have h0 := congrFun h ⟨0, by omega⟩
      simp only [w0, w1, stdBasisVecQ, beq_self_eq_true, ↓reduceIte, beq_iff_eq, Fin.ext_iff] at h0
      rw [if_neg (by decide)] at h0
      exact Fin.ext h0
    rcases hS0' with (hS0' | hS0') | hS0'
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hS0'
      obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := hnorm_ge2
      let w_other := if w == w₁ then w₂ else w₁
      have hw_other : w_other ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b := by
        dsimp only [w_other]; split_ifs <;> assumption
      have hne_w : (w == w_other) = false := beq_false_of_ne fun h => by
        dsimp only [w_other] at h; split_ifs at h with h1
        · exact hw12 ((beq_iff_eq.1 h1).symm.trans h)
        · exact h1 (beq_iff_eq.2 h)
      refine (maxPairLen_spec pairs _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨w, hw, List.mem_filterMap.2 ⟨w_other, hw_other, by dsimp only; rw [hne_w]; rfl⟩⟩)))).1
    · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hS0'
      obtain ⟨r, _, rfl⟩ := List.mem_map.1 hw'
      obtain ⟨w₁, hw1, w₂, hw2, hw12⟩ := hnorm_ge2
      let w_other := if w == w₁ then w₂ else w₁
      have hw_other : w_other ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b := by
        dsimp only [w_other]; split_ifs <;> assumption
      have hne_w : (w == w_other) = false := beq_false_of_ne fun h => by
        dsimp only [w_other] at h; split_ifs at h with h1
        · exact hw12 ((beq_iff_eq.1 h1).symm.trans h)
        · exact h1 (beq_iff_eq.2 h)
      have hle := (maxPairLen_spec pairs _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.2 ⟨w, hw, List.mem_filterMap.2 ⟨w_other, hw_other, by dsimp only; rw [hne_w]; rfl⟩⟩)))).1
      dsimp only at hle; rw [List.length_map] at hle ⊢; exact hle
    · have hbuck_max : ∀ sing bil S0',
          S0' ∈ (if Q < 3 then ([] : List (List (Fin 3 → Fin f.natDegree))) else
            (allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b).flatMap fun w =>
              ((List.finRange Q).filter fun c => c != C.ops.zero).map fun c =>
                (sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
                  sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
                    arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
                      c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] ])) arr) (Array.replicate Q [])).getD c.1 []) →
          (∀ w ∈ allNormVecsListQ C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) M.b,
            ∀ q ∈ c2FormBucketPairs C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) sing bil,
            q ∈ pairs) →
          S0'.length ≤ maxPairLen pairs := by
        intro sing bil S0' hS0'' hsub_p
        split_ifs at hS0'' with hlt; · simp at hS0''
        obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hS0''
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw'
        have hc_nz : c ≠ C.ops.zero := bne_iff_ne.1 (List.mem_filter.1 hc).2
        have hc2_ex : ∃ c₂ : Fin Q, c₂ ≠ C.ops.zero ∧ c₂ ≠ c := by
          by_contra hall; push Not at hall
          have hsub_fin : (Finset.univ : Finset (Fin Q)) ⊆ {C.ops.zero, c} := fun x _ => by
            by_cases hx : x = C.ops.zero <;> [simp [hx]; simp [hall x hx]]
          have hc_le := (Finset.card_le_card hsub_fin).trans (Finset.card_le_two)
          simp at hc_le; omega
        obtain ⟨c₂, hc2_nz, hc2_ne⟩ := hc2_ex
        let arr := sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
          sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
            arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
              c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] ])) arr) (Array.replicate Q [])
        have hmem_b : (arr.getD c.1 [], arr.getD c₂.1 []) ∈ c2FormBucketPairs C.ops C.src0
            (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) sing bil := by
          unfold c2FormBucketPairs
          exact List.mem_flatMap.2 ⟨c, hc, List.mem_map.2 ⟨c₂,
            List.mem_filter.2 ⟨List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 hc2_nz⟩,
              bne_iff_ne.2 hc2_ne⟩, rfl⟩⟩
        exact (maxPairLen_spec pairs _ (hsub_p w hw _ hmem_b)).1
      cases hxt : M.polar.xType <;> rw [hxt] at hS0' <;> dsimp only at hS0'
      · simp at hS0'
      · cases hsp : M.polar.spB <;> rw [hsp] at hS0' <;> dsimp only at hS0'
        · simp at hS0'
        · exact hbuck_max _ _ S0' hS0' fun w hw q hq => List.mem_append_right _ (by
            dsimp only [pairs, c2OuterSepPairs]; rw [hxt, hsp]; exact List.mem_flatMap.2 ⟨w, hw, hq⟩)
      · cases hsu : M.polar.suH <;> rw [hsu] at hS0' <;> dsimp only at hS0'
        · simp at hS0'
        · exact hbuck_max _ _ S0' hS0' fun w hw q hq => List.mem_append_right _ (by
            dsimp only [pairs, c2OuterSepPairs]; rw [hxt, hsu]; exact List.mem_flatMap.2 ⟨w, hw, hq⟩)
      · cases hor : M.polar.omegaQ <;> rw [hor] at hS0' <;> dsimp only at hS0'
        · simp at hS0'
        · exact hbuck_max _ _ S0' hS0' fun w hw q hq => List.mem_append_right _ (by
            dsimp only [pairs, c2OuterSepPairs]; rw [hxt, hor]; exact List.mem_flatMap.2 ⟨w, hw, hq⟩)
  exact ⟨hfam_len, hfam_nd, hfam_le, hpairs_mem⟩

private lemma c2_orth_eval_and_polar [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M)
    (Qmat : Fin M.a₀ → Fin M.a₀ → Fin M.dQ → ZMod M.p)
    (Qform : QuadraticForm (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ))
    (hQeq : ∀ u, Qform u = ∑ i, ∑ j, if i.1 ≤ j.1 then C.eF (Qmat i j) * u i * u j else 0) :
    let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin (M.p ^ M.dQ) := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
    (∀ u, Qform (vecOf C.ρ u) = C.ρ (evalQuadMat C.ops M.a₀ qMatQ u)) ∧
    (∀ a b, QuadraticMap.polarBilin Qform (vecOf C.ρ a) (vecOf C.ρ b) =
      C.ρ (ffPolarBilin C.ops qMatQ a b)) := by
  intro qMatQ
  have hq_mat : ∀ i j, C.ρ (qMatQ i j) = C.eF (Qmat i j) := fun i j => by simp [qMatQ, C2Ctx.ρ]
  have hqm : quadFormOfMat C.ρ qMatQ = Qform := QuadraticMap.ext fun u => by
    change (∑ i : Fin M.a₀, ∑ j : Fin M.a₀, if i.1 ≤ j.1 then C.ρ (qMatQ i j) * (u i * u j) else 0) = _
    rw [hQeq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [hq_mat, mul_assoc]
  refine ⟨fun u => by rw [evalQuadMat_eq_Q C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, hqm]; rfl,
    fun a b => by rw [ffPolarBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, hqm]; rfl⟩

lemma c2_A0_famAt0_bij [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {ζ : Fin (M.p ^ M.dQ)}
    {g : Perm (Fin f.natDegree)} (hg : g ∈ C.A₀) :
    ∀ S ∈ c2OuterFamAt0 C ζ, ∃ S' ∈ c2OuterFamAt0 C ζ,
      ∀ t : Fin 3 → Fin f.natDegree, t ∈ S ↔ (fun j => g (t j)) ∈ S' := by
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  let Q := M.p ^ M.dQ; let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  let normVecsB := allNormVecsListQ C.ops subElems M.b
  let nzA := (allVecsListQ (List.finRange Q) M.a₀).filter fun u =>
    (List.finRange M.a₀).any fun i => u i != C.ops.zero
  letI := C.alg
  have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
  have hw_repr : ∀ w ∈ normVecsB, ∃ wB : Fin M.b → GaloisField M.p M.f₀,
      wB ≠ 0 ∧ ∀ m, C.ρ (w m) = @algebraMap _ _ _ _ C.alg (wB m) := fun w hw => by
    obtain ⟨j₀, _, hj₀, hmem⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
    let wB : Fin M.b → GaloisField M.p M.f₀ := fun m => Classical.choose ((hsub _).1 (hmem m))
    refine ⟨wB, fun h => one_ne_zero (α := GaloisField M.p M.dQ) ?_,
      fun m => (Classical.choose_spec ((hsub _).1 (hmem m))).symm⟩
    have h1 : C.ρ (w j₀) = @algebraMap _ _ _ _ C.alg (wB j₀) :=
      (Classical.choose_spec ((hsub _).1 (hmem j₀))).symm
    have hj0_z : wB j₀ = 0 := congrFun h j₀
    rw [hj0_z, map_zero] at h1
    rw [← C.hT.2.1, ← hj₀]
    exact h1
  have hg_src : g C.src0 = C.src0 := hg.1
  have hmap_nzA : ∀ (k : (GaloisField M.p M.f₀)ˣ) (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ)),
      (∀ u₁ u₂, fA (u₁ + u₂) = fA u₁ + fA u₂) →
      ∀ u : Fin M.a₀ → Fin Q, u ∈ nzA ↔
        (fun i => C.ρ.symm ((@algebraMap _ _ _ _ C.alg k⁻¹ * fA (vecOf C.ρ u) i))) ∈ nzA := by
    intro k fA hfA_add u
    have hfA0 : fA 0 = 0 := c2_map_zero_of_add hfA_add
    have hkQ : @algebraMap _ (GaloisField M.p M.dQ) _ _ C.alg (k⁻¹ : (GaloisField M.p M.f₀)ˣ) ≠ 0 :=
      (_root_.map_ne_zero _).2 k⁻¹.ne_zero
    simp only [nzA, List.mem_filter, mem_allVecsListQ, List.mem_finRange, implies_true, true_and,
      List.any_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨i, hi⟩
      have hu_ne : vecOf C.ρ u ≠ 0 := fun h => hi (C.ρ.injective (by
        have := congrFun h i; simpa [vecOf, C.hT.1] using this))
      have hfu_ne : fA (vecOf C.ρ u) ≠ 0 := fun h => hu_ne (fA.injective (h.trans hfA0.symm))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hfu_ne
      exact ⟨j, fun h => mul_ne_zero hkQ hj (by
        have h' := congrArg C.ρ h; simpa [C.hT.1] using h')⟩
    · rintro ⟨j, hj⟩
      have hfu_ne : fA (vecOf C.ρ u) ≠ 0 := fun h => hj (C.ρ.injective (by
        have hj0 : fA (vecOf C.ρ u) j = 0 := congrFun h j
        rw [Equiv.apply_symm_apply, C.hT.1, hj0, mul_zero]))
      have hu_ne : vecOf C.ρ u ≠ 0 := fun h => hfu_ne (by rw [h, hfA0])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu_ne
      exact ⟨i, fun h => hi (by simpa [vecOf, C.hT.1] using congrArg C.ρ h)⟩
  have hfA_bij_nzA : ∀ (k : (GaloisField M.p M.f₀)ˣ) (fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ)),
      (∀ u₁ u₂, fA (u₁ + u₂) = fA u₁ + fA u₂) →
      ∃ (actA : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q)),
        (∀ u, actA u = fun i => C.ρ.symm (@algebraMap _ _ _ _ C.alg k⁻¹ * fA (vecOf C.ρ u) i)) ∧
        ∀ u, u ∈ nzA ↔ actA u ∈ nzA := fun k fA hfA_add => by
    let hkQ : (GaloisField M.p M.dQ)ˣ := Units.mk0 (@algebraMap _ _ _ _ C.alg k⁻¹)
      ((_root_.map_ne_zero (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ))).2 (inv_ne_zero k.ne_zero))
    let actV : (Fin M.a₀ → GaloisField M.p M.dQ) ≃ (Fin M.a₀ → GaloisField M.p M.dQ) :=
      ⟨fun v => (hkQ : GaloisField M.p M.dQ) • fA v,
       fun v => fA.symm (((hkQ⁻¹ : (GaloisField M.p M.dQ)ˣ) : GaloisField M.p M.dQ) • v),
       fun v => by
         dsimp only
         rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul, fA.symm_apply_apply],
       fun v => by
         dsimp only
         rw [fA.apply_symm_apply, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]⟩
    let actA : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q) :=
      (Equiv.piCongrRight fun _ => C.ρ).trans (actV.trans (Equiv.piCongrRight fun _ => C.ρ.symm))
    exact ⟨actA, fun u => rfl, hmap_nzA k fA hfA_add⟩
  intro S hS
  dsimp only [c2OuterFamAt0] at hS
  simp only [List.mem_append] at hS
  rcases hS with (hS | hS) | hS
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hS
    obtain ⟨wB, hwB, hw_eq⟩ := hw_repr w hw
    obtain ⟨w', _, k, σ, fA, hw'_mem, _, hfA_add, _, _, hg_ofA⟩ := c2_A0_apply_ofA C hg wB hw_eq hwB
    obtain ⟨actA, hactA_eq, hactA_nz⟩ := hfA_bij_nzA k fA hfA_add
    have hg_act : ∀ u, g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (actA u i) := fun u => by
      simpa [hactA_eq, smul_eq_mul] using hg_ofA u
    refine ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨w', hw'_mem, rfl⟩)), fun t => ?_⟩
    constructor
    · rintro ht
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact List.mem_map.2 ⟨actA u, (hactA_nz u).1 hu, by ext i; fin_cases i <;> simp [hg_src, hg_act]⟩
    · rintro ht
      obtain ⟨u', hu', hu'_eq⟩ := List.mem_map.1 ht
      have h1 := congrFun hu'_eq 1; dsimp only at h1
      have hw'_inj : Function.Injective (fun v : Fin M.a₀ → Fin Q => c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (v i)) := by
        obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w').1 hw'_mem
        exact c2_ofA_inj C ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩
      obtain ⟨u, rfl⟩ := actA.surjective u'
      have hu : u ∈ nzA := (hactA_nz u).2 hu'
      have h0 := congrFun hu'_eq 0; have h1 := congrFun hu'_eq 1; have h2 := congrFun hu'_eq 2
      dsimp only at h0 h1 h2
      refine List.mem_map.2 ⟨u, hu, funext fun i => ?_⟩
      apply g.injective
      fin_cases i
      · change g C.src0 = g (t 0); rw [hg_src]; exact h0
      · change g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) = g (t 1); rw [hg_act]; exact h1
      · change g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) = g (t 2); rw [hg_act]; exact h2
  · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hS
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw'
    obtain ⟨wB, hwB, hw_eq⟩ := hw_repr w hw
    obtain ⟨w', _, k, σ, fA, hw'_mem, _, hfA_add, hfA_smul, _, hg_ofA⟩ := c2_A0_apply_ofA C hg wB hw_eq hwB
    obtain ⟨actA, hactA_eq, hactA_nz⟩ := hfA_bij_nzA k fA hfA_add
    have hg_act : ∀ u, g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (actA u i) := fun u => by
      simpa [hactA_eq, smul_eq_mul] using hg_ofA u
    obtain ⟨s, hs_lt, hs_eq⟩ := ringAut_eq_sigmaP_pow C.hdQ1 σ
    let r' := (r + s) % M.dQ
    have hr'_lt : r' < M.dQ := Nat.mod_lt _ C.hdQ1
    have hpow_σ : C.ρ (C.ops.pow ζ (M.p ^ r')) = σ (C.ρ (C.ops.pow ζ (M.p ^ r))) := by
      rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1,
        hs_eq, sigmaP_pow_apply, ← pow_mul, ← pow_add]
      have hmod : (C.ρ ζ) ^ (M.p ^ (r + s)) = (C.ρ ζ) ^ (M.p ^ ((r + s) % M.dQ)) := by
        have hq_div := Nat.div_add_mod (r + s) M.dQ
        have hfix : ∀ (t : ℕ) (y : GaloisField M.p M.dQ),
            y ^ (M.p ^ (M.dQ * t + (r + s) % M.dQ)) = y ^ (M.p ^ ((r + s) % M.dQ)) := fun t => by
          induction t with
          | zero => intro y; simp
          | succ t iht => intro y; rw [Nat.mul_succ, add_right_comm, pow_add, pow_mul, sigmaP_pow_fDeg C.hdQ1, iht]
        conv_lhs => rw [← hq_div]
        exact hfix ((r + s) / M.dQ) (C.ρ ζ)
      exact hmod.symm
    have hact_scale : ∀ u, actA (vScale C.ops (C.ops.pow ζ (M.p ^ r)) u) =
        vScale C.ops (C.ops.pow ζ (M.p ^ r')) (actA u) := fun u => by
      funext i; apply C.ρ.injective
      have hvec : vecOf C.ρ (vScale C.ops (C.ops.pow ζ (M.p ^ r)) u) =
          C.ρ (C.ops.pow ζ (M.p ^ r)) • vecOf C.ρ u := funext fun j => by
        simp [vScale, C.hT.2.2.2.2.1, vecOf]
      simp only [hactA_eq, Equiv.apply_symm_apply, hvec, hfA_smul, Pi.smul_apply, smul_eq_mul,
        vScale, C.hT.2.2.2.2.1, hpow_σ]
      ring
    refine ⟨_, List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
      ⟨w', hw'_mem, List.mem_map.2 ⟨r', List.mem_range.2 hr'_lt, rfl⟩⟩)), fun t => ?_⟩
    constructor
    · rintro ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      exact List.mem_map.2 ⟨actA u, (hactA_nz u).1 hu, by ext i; fin_cases i <;> simp [hg_src, hg_act, hact_scale]⟩
    · rintro ht; obtain ⟨u', hu', hu'_eq⟩ := List.mem_map.1 ht
      obtain ⟨u, rfl⟩ := actA.surjective u'
      have hu : u ∈ nzA := (hactA_nz u).2 hu'
      have h1 := congrFun hu'_eq 1; have h2 := congrFun hu'_eq 2; have h0 := congrFun hu'_eq 0
      dsimp only at h0 h1 h2
      refine List.mem_map.2 ⟨u, hu, funext fun i => ?_⟩
      apply g.injective
      fin_cases i
      · change g C.src0 = g (t 0); rw [hg_src]; exact h0
      · change g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) = g (t 1); rw [hg_act]; exact h1
      · change g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (vScale C.ops (C.ops.pow ζ (M.p ^ r)) u i)) = g (t 2)
        rw [hg_act, hact_scale]; exact h2
  · have hbuck_bij : ∀ (sing : List (Fin M.a₀ → Fin Q)) (hs_nd : sing.Nodup)
        (bil : (Fin M.a₀ → Fin Q) → (Fin M.a₀ → Fin Q) → Fin Q)
        (hstep : ∀ (w : Fin M.b → Fin Q), w ∈ normVecsB → ∀ c : Fin Q, c ≠ C.ops.zero →
          ∃ w' ∈ normVecsB, ∃ c' : Fin Q, c' ≠ C.ops.zero ∧
            ∃ (actA : (Fin M.a₀ → Fin Q) ≃ (Fin M.a₀ → Fin Q)),
              (∀ u, u ∈ sing ↔ actA u ∈ sing) ∧
              (∀ u v, bil (actA u) (actA v) = c' ↔ bil u v = c) ∧
              (∀ u, g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
                c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (actA u i))),
        ∀ S0, S0 ∈ (if Q < 3 then [] else normVecsB.flatMap fun w =>
          ((List.finRange Q).filter fun c => c != C.ops.zero).map fun c =>
            (sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
              sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
                arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
                  c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] ])) arr) (Array.replicate Q [])).getD c.1 []) →
        ∃ S0' ∈ (if Q < 3 then [] else normVecsB.flatMap fun w =>
          ((List.finRange Q).filter fun c => c != C.ops.zero).map fun c =>
            (sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
              sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
                arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
                  c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] ])) arr) (Array.replicate Q [])).getD c.1 []),
          ∀ t, t ∈ S0 ↔ (fun j => g (t j)) ∈ S0' := by
      intro sing hs_nd bil hstep S0 hS0
      split_ifs at hS0 with hlt; · simp at hS0
      obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hS0
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hw'
      have hc_nz : c ≠ C.ops.zero := bne_iff_ne.1 (List.mem_filter.1 hc).2
      obtain ⟨w', hw', c', hc'_nz, actA, hsing_iff, hbil_iff, hg_act⟩ := hstep w hw c hc_nz
      have hinv_w : ∀ c₀ t, t ∈ (sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
            sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
              arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
                c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] ])) arr) (Array.replicate Q [])).getD c₀.1 [] ↔
          c₀ ≠ C.ops.zero ∧ ∃ u ∈ sing, ∃ v ∈ sing, bil u v = c₀ ∧
            t = ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i),
              c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)] := by
        obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
        exact (c2_formBucketPairs_inv C.ops C.src0 _ (c2_ofA_inj C (w := w) ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩)
          sing hs_nd bil (Nat.pow_pos (Fact.out : M.p.Prime).pos)).2.2.2
      have hinv_w' : ∀ c₀ t, t ∈ (sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
            sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
              arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (u i),
                c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (v i)] ])) arr) (Array.replicate Q [])).getD c₀.1 [] ↔
          c₀ ≠ C.ops.zero ∧ ∃ u ∈ sing, ∃ v ∈ sing, bil u v = c₀ ∧
            t = ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (u i),
              c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (v i)] := by
        obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w').1 hw'
        exact (c2_formBucketPairs_inv C.ops C.src0 _ (c2_ofA_inj C (w := w') ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩)
          sing hs_nd bil (Nat.pow_pos (Fact.out : M.p.Prime).pos)).2.2.2
      refine ⟨(sing.foldl (fun (arr : Array (List (Fin 3 → Fin f.natDegree))) u =>
            sing.foldl (fun arr2 v => if bil u v == C.ops.zero then arr2 else
              arr2.set! (bil u v).1 ((arr2.getD (bil u v).1 []) ++ [ ![C.src0, c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (u i),
                c2FromTensorQ M C.eT fun i m => C.ops.mul (w' m) (v i)] ])) arr) (Array.replicate Q [])).getD c'.1 [],
          ?_, fun t => ?_⟩
      · rw [if_neg hlt]
        exact List.mem_flatMap.2 ⟨w', hw', List.mem_map.2 ⟨c',
          List.mem_filter.2 ⟨List.mem_finRange _, bne_iff_ne.2 hc'_nz⟩, rfl⟩⟩
      · rw [hinv_w, hinv_w']
        constructor
        · rintro ⟨_, u, hu, v, hv, huv, rfl⟩
          refine ⟨hc'_nz, actA u, (hsing_iff u).1 hu, actA v, (hsing_iff v).1 hv,
            (hbil_iff u v).2 huv, funext fun j => ?_⟩
          fin_cases j <;> simp [hg_src, hg_act]
        · rintro ⟨_, u', hu', v', hv', huv', heq⟩
          obtain ⟨u, rfl⟩ := actA.surjective u'
          obtain ⟨v, rfl⟩ := actA.surjective v'
          refine ⟨hc_nz, u, (hsing_iff u).2 hu', v, (hsing_iff v).2 hv', (hbil_iff u v).1 huv', funext fun j => ?_⟩
          apply g.injective
          fin_cases j
          · have hj := congrFun heq 0
            change g (t 0) = g C.src0; rw [hg_src]; exact hj
          · have hj := congrFun heq 1
            change g (t 1) = g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)); rw [hg_act]; exact hj
          · have hj := congrFun heq 2
            change g (t 2) = g (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (v i)); rw [hg_act]; exact hj
    have hnd_nzA : nzA.Nodup := (allVecsListQ_nodup (List.nodup_finRange Q) M.a₀).filter _
    have hpol := C.hXpol
    cases hxt : M.polar.xType <;> rw [hxt] at hS hpol <;> dsimp only at hS hpol
    · simp at hS
    · obtain ⟨Bmat, hB_some, Bform, _, _, hBeq, _⟩ := hpol
      rw [hB_some] at hS; dsimp only at hS
      obtain ⟨S', hS', hbij⟩ := hbuck_bij nzA hnd_nzA _ (fun w hw c hc0 => by
        obtain ⟨wB, hwB, hw_eq⟩ := hw_repr w hw
        obtain ⟨w', _, k, σ, fA, hw'_mem, _, hfA_add, hfA_smul, hxG, hg_ofA⟩ := c2_A0_apply_ofA C hg wB hw_eq hwB
        simp only [C2Ctx.inGammaX, hxt] at hxG
        obtain ⟨Bm', hB', Bf', _, _, hBeq', σ', d', hd0', _, hsm', hBf'⟩ := hxG
        have hBmat_eq : Bm' = Bmat := Option.some.inj (hB'.symm.trans hB_some)
        rw [hBmat_eq] at hBeq'
        have hBf_eq : Bf' = Bform := LinearMap.BilinForm.ext fun u v => (hBeq' u v).trans (hBeq u v).symm
        rw [hBf_eq] at hBf'
        have hσ_eq : σ' = σ := by
          have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
          let e₀ : Fin M.a₀ → GaloisField M.p M.dQ := Pi.single ⟨0, ha0⟩ 1
          have hfe : fA e₀ ≠ 0 := fun h => (one_ne_zero : (1 : GaloisField M.p M.dQ) ≠ 0) (by
            have := congrFun (fA.injective (h.trans (c2_map_zero_of_add hfA_add).symm)) ⟨0, ha0⟩
            simp [e₀] at this)
          refine RingEquiv.ext fun x => sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right hfe)
          rw [sub_smul, sub_eq_zero, ← hfA_smul, hsm']
        rw [hσ_eq] at hBf'
        obtain ⟨actA, hactA_eq, hactA_nz⟩ := hfA_bij_nzA k fA hfA_add
        let kQ := @algebraMap _ (GaloisField M.p M.dQ) _ _ C.alg k⁻¹
        have hkQ0 : kQ ≠ 0 :=
          (_root_.map_ne_zero (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ))).2 (inv_ne_zero k.ne_zero)
        let c' := C.ρ.symm (kQ * kQ * d' * σ (C.ρ c))
        have hc'0 : c' ≠ C.ops.zero := fun h => by
          have h1 := congrArg C.ρ h; rw [Equiv.apply_symm_apply, C.hT.1] at h1
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hkQ0 hkQ0) hd0')
            ((_root_.map_ne_zero σ).2 fun h2 => hc0 (C.ρ.injective (h2.trans C.hT.1.symm))) h1
        refine ⟨w', hw'_mem, c', hc'0, actA, hactA_nz, fun u v => ?_, fun u => by
          simpa [hactA_eq, smul_eq_mul] using hg_ofA u⟩
        have hB_bil : ∀ a b, C.ρ (ffMatBilin C.ops (fun i j => zvecEquivFin M.p M.dQ M.hp (Bmat i j)) a b) =
            Bform (vecOf C.ρ a) (vecOf C.ρ b) := fun a b => by
          rw [ffMatBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, hBeq]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          simp [C2Ctx.ρ, vecOf]
        have hactV : ∀ a, vecOf C.ρ (actA a) = kQ • fA (vecOf C.ρ a) := fun a =>
          funext fun i => by simp [vecOf, hactA_eq, kQ]
        constructor
        · intro h; apply C.ρ.injective; apply σ.injective
          have h1 := congrArg C.ρ h
          dsimp only [c'] at h1
          rw [hB_bil, hactV, hactV, Bform.map_smul, LinearMap.smul_apply, LinearMap.map_smul,
            smul_eq_mul, smul_eq_mul, hBf', Equiv.apply_symm_apply] at h1
          have h2 : kQ * kQ * d' * σ (Bform (vecOf C.ρ u) (vecOf C.ρ v)) =
              kQ * kQ * d' * σ (C.ρ c) := by linear_combination h1
          have h3 := mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hkQ0 hkQ0) hd0') h2
          rw [← hB_bil u v] at h3; exact h3
        · intro h; apply C.ρ.injective; dsimp only [c']
          rw [hB_bil, hactV, hactV, Bform.map_smul, LinearMap.smul_apply, LinearMap.map_smul,
            smul_eq_mul, smul_eq_mul, hBf', ← hB_bil u v, h, Equiv.apply_symm_apply]; ring) _ hS
      exact ⟨S', List.mem_append_right _ (by dsimp only [c2OuterFamAt0]; rw [hxt, hB_some]; exact hS'), hbij⟩
    · obtain ⟨Hmat, hH_some, fu, σu, hdu, _, _, hpow, hHm, _⟩ := hpol
      rw [hH_some] at hS; dsimp only at hS
      let frobSU : Fin Q → Fin Q := fun x => C.ops.pow x (M.p ^ (M.dQ / 2))
      have hfrob_su : ∀ x, C.ρ (frobSU x) = σu (C.ρ x) := fun x => by
        dsimp only [frobSU]; rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hpow, show M.dQ / 2 = fu by omega]
      let H := fun u v : Fin M.a₀ → GaloisField M.p M.dQ => ∑ i, ∑ j, σu (u i) * C.eF (Hmat i j) * v j
      have hB_bil : ∀ a b, C.ρ (ffHermBilin C.ops frobSU (fun i j => zvecEquivFin M.p M.dQ M.hp (Hmat i j)) a b) =
          H (vecOf C.ρ a) (vecOf C.ρ b) := fun a b => by
        rw [ffHermBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (fun x => (hfrob_su x).symm)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp [C2Ctx.ρ, vecOf]
      obtain ⟨S', hS', hbij⟩ := hbuck_bij _ (hnd_nzA.filter _) _ (fun w hw c hc0 => by
        obtain ⟨wB, hwB, hw_eq⟩ := hw_repr w hw
        obtain ⟨w', _, k, σ, fA, hw'_mem, _, hfA_add, hfA_smul, hxG, hg_ofA⟩ := c2_A0_apply_ofA C hg wB hw_eq hwB
        simp only [C2Ctx.inGammaX, hxt] at hxG
        obtain ⟨Hm', hH', fu', σu', _, _, _, hpow', _, _, σ', d', hd0', hsm', hHf'⟩ := hxG
        have hHmat_eq : Hm' = Hmat := Option.some.inj (hH'.symm.trans hH_some)
        rw [hHmat_eq] at hHf'
        obtain rfl : fu' = fu := by omega
        have hσu' : σu' = σu := RingEquiv.ext fun x => (hpow' x).trans (hpow x).symm
        rw [hσu'] at hHf'
        have hσ_eq : σ' = σ := by
          have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
          let e₀ : Fin M.a₀ → GaloisField M.p M.dQ := Pi.single ⟨0, ha0⟩ 1
          have hfe : fA e₀ ≠ 0 := fun h => (one_ne_zero : (1 : GaloisField M.p M.dQ) ≠ 0) (by
            have := congrFun (fA.injective (h.trans (c2_map_zero_of_add hfA_add).symm)) ⟨0, ha0⟩
            simp [e₀] at this)
          refine RingEquiv.ext fun x => sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right hfe)
          rw [sub_smul, sub_eq_zero, ← hfA_smul, hsm']
        rw [hσ_eq] at hHf'
        obtain ⟨actA, hactA_eq, hactA_nz⟩ := hfA_bij_nzA k fA hfA_add
        let kQ := @algebraMap _ (GaloisField M.p M.dQ) _ _ C.alg k⁻¹
        have hkQ0 : kQ ≠ 0 :=
          (_root_.map_ne_zero (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ))).2 (inv_ne_zero k.ne_zero)
        let fac := σu kQ * kQ * d'
        have hfac0 : fac ≠ 0 := mul_ne_zero (mul_ne_zero ((_root_.map_ne_zero σu).2 hkQ0) hkQ0) hd0'
        have hact_H : ∀ u v, H (vecOf C.ρ (actA u)) (vecOf C.ρ (actA v)) =
            fac * σ (H (vecOf C.ρ u) (vecOf C.ρ v)) := fun u v => by
          have hactV : ∀ a, vecOf C.ρ (actA a) = kQ • fA (vecOf C.ρ a) := fun a =>
            funext fun i => by simp [vecOf, hactA_eq, kQ]
          have hH_smul_l : ∀ c x y, H (c • x) y = σu c * H x y := herm_smul_left hHm
          have hH_smul_r : ∀ c x y, H x (c • y) = c * H x y := hHm.2.1
          rw [hactV, hactV, hH_smul_l, hH_smul_r]
          dsimp only [H]; dsimp only at hHf'; rw [hHf']
          dsimp only [fac]; ring
        have hsing_iff : ∀ u, u ∈ nzA.filter (fun u => ffHermBilin C.ops frobSU (fun i j => zvecEquivFin M.p M.dQ M.hp (Hmat i j)) u u == C.ops.zero) ↔
            actA u ∈ nzA.filter (fun u => ffHermBilin C.ops frobSU (fun i j => zvecEquivFin M.p M.dQ M.hp (Hmat i j)) u u == C.ops.zero) := fun u => by
          simp only [List.mem_filter, beq_iff_eq, hactA_nz u, and_congr_right_iff]
          intro _; constructor
          · intro h; apply C.ρ.injective; rw [hB_bil, hact_H, ← hB_bil, h, C.hT.1, map_zero, mul_zero]
          · intro h; apply C.ρ.injective
            have h1 := congrArg C.ρ h; rw [hB_bil, hact_H, C.hT.1] at h1
            have h2 := σ.injective (((mul_eq_zero.1 h1).resolve_left hfac0).trans (map_zero σ).symm)
            rw [hB_bil, h2, C.hT.1]
        let c' := C.ρ.symm (fac * σ (C.ρ c))
        have hc'0 : c' ≠ C.ops.zero := fun h => by
          have h1 := congrArg C.ρ h; rw [Equiv.apply_symm_apply, C.hT.1] at h1
          exact mul_ne_zero hfac0 ((_root_.map_ne_zero σ).2 fun h2 => hc0 (C.ρ.injective (h2.trans C.hT.1.symm))) h1
        refine ⟨w', hw'_mem, c', hc'0, actA, hsing_iff, fun u v => ?_, fun u => by
          simpa [hactA_eq, smul_eq_mul] using hg_ofA u⟩
        constructor
        · intro h; apply C.ρ.injective; have h1 := congrArg C.ρ h
          rw [hB_bil, hact_H, ← hB_bil, Equiv.apply_symm_apply] at h1
          exact σ.injective (mul_left_cancel₀ hfac0 h1)
        · intro h; apply C.ρ.injective
          rw [hB_bil, hact_H, ← hB_bil, h, Equiv.apply_symm_apply]) _ hS
      exact ⟨S', List.mem_append_right _ (by dsimp only [c2OuterFamAt0]; rw [hxt, hH_some]; exact hS'), hbij⟩
    · obtain ⟨Qmat, hQ_some, Qform, _, hQeq, _⟩ := hpol
      rw [hQ_some] at hS; dsimp only at hS
      let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
      obtain ⟨hQ_eval, hB_bil⟩ := c2_orth_eval_and_polar C Qmat Qform hQeq
      obtain ⟨S', hS', hbij⟩ := hbuck_bij _ (hnd_nzA.filter _) _ (fun w hw c hc0 => by
        obtain ⟨wB, hwB, hw_eq⟩ := hw_repr w hw
        obtain ⟨w', _, k, σ, fA, hw'_mem, _, hfA_add, hfA_smul, hxG, hg_ofA⟩ := c2_A0_apply_ofA C hg wB hw_eq hwB
        simp only [C2Ctx.inGammaX, hxt] at hxG
        obtain ⟨Qm', hQ', Qf', _, hQe', _, σ', d', hd0', hsm', hQf'⟩ := hxG
        have hQmat_eq : Qm' = Qmat := Option.some.inj (hQ'.symm.trans hQ_some)
        rw [hQmat_eq] at hQe'
        have hQf_eq : Qf' = Qform := QuadraticMap.ext fun u => (hQe' u).trans (hQeq u).symm
        rw [hQf_eq] at hQf'
        have hσ_eq : σ' = σ := by
          have ha0 : 0 < M.a₀ := by have := C.hV.2.2.2.2.1; omega
          let e₀ : Fin M.a₀ → GaloisField M.p M.dQ := Pi.single ⟨0, ha0⟩ 1
          have hfe : fA e₀ ≠ 0 := fun h => (one_ne_zero : (1 : GaloisField M.p M.dQ) ≠ 0) (by
            have := congrFun (fA.injective (h.trans (c2_map_zero_of_add hfA_add).symm)) ⟨0, ha0⟩
            simp [e₀] at this)
          refine RingEquiv.ext fun x => sub_eq_zero.1 ((smul_eq_zero.1 ?_).resolve_right hfe)
          rw [sub_smul, sub_eq_zero, ← hfA_smul, hsm']
        rw [hσ_eq] at hQf'
        obtain ⟨actA, hactA_eq, hactA_nz⟩ := hfA_bij_nzA k fA hfA_add
        let kQ := @algebraMap _ (GaloisField M.p M.dQ) _ _ C.alg k⁻¹
        have hkQ0 : kQ ≠ 0 :=
          (_root_.map_ne_zero (algebraMap (GaloisField M.p M.f₀) (GaloisField M.p M.dQ))).2 (inv_ne_zero k.ne_zero)
        let fac := kQ * kQ * d'
        have hfac0 : fac ≠ 0 := mul_ne_zero (mul_ne_zero hkQ0 hkQ0) hd0'
        have hactV : ∀ a, vecOf C.ρ (actA a) = kQ • fA (vecOf C.ρ a) := fun a =>
          funext fun i => by simp [vecOf, hactA_eq, kQ]
        have hact_Q : ∀ u, Qform (vecOf C.ρ (actA u)) = fac * σ (Qform (vecOf C.ρ u)) := fun u => by
          rw [hactV, Qform.map_smul, smul_eq_mul, hQf']; dsimp only [fac]; ring
        have hact_B : ∀ u v, QuadraticMap.polarBilin Qform (vecOf C.ρ (actA u)) (vecOf C.ρ (actA v)) =
            fac * σ (QuadraticMap.polarBilin Qform (vecOf C.ρ u) (vecOf C.ρ v)) := fun u v => by
          have hsub : ∀ x y : Fin M.a₀ → GaloisField M.p M.dQ,
              QuadraticMap.polarBilin Qform x y = Qform (x + y) - Qform x - Qform y := fun x y => by
            rw [QuadraticMap.polarBilin_apply_apply]; rfl
          rw [hactV, hactV, hsub (kQ • _), hsub (vecOf C.ρ u), ← smul_add, ← hfA_add,
            Qform.map_smul, smul_eq_mul, Qform.map_smul, smul_eq_mul,
            Qform.map_smul, smul_eq_mul, hQf', hQf', hQf']
          simp only [map_sub]
          dsimp only [fac]; ring
        have hsing_iff : ∀ u, u ∈ nzA.filter (fun u => evalQuadMat C.ops M.a₀ qMatQ u == C.ops.zero) ↔
            actA u ∈ nzA.filter (fun u => evalQuadMat C.ops M.a₀ qMatQ u == C.ops.zero) := fun u => by
          simp only [List.mem_filter, beq_iff_eq, hactA_nz u, and_congr_right_iff]
          intro _; constructor
          · intro h; apply C.ρ.injective; rw [← hQ_eval, hact_Q, hQ_eval, h, C.hT.1, map_zero, mul_zero]
          · intro h; apply C.ρ.injective
            have h1 := congrArg C.ρ h; rw [← hQ_eval, hact_Q, C.hT.1] at h1
            have h2 := σ.injective (((mul_eq_zero.1 h1).resolve_left hfac0).trans (map_zero σ).symm)
            rw [← hQ_eval, h2, C.hT.1]
        let c' := C.ρ.symm (fac * σ (C.ρ c))
        have hc'0 : c' ≠ C.ops.zero := fun h => by
          have h1 := congrArg C.ρ h; rw [Equiv.apply_symm_apply, C.hT.1] at h1
          exact mul_ne_zero hfac0 ((_root_.map_ne_zero σ).2 fun h2 => hc0 (C.ρ.injective (h2.trans C.hT.1.symm))) h1
        refine ⟨w', hw'_mem, c', hc'0, actA, hsing_iff, fun u v => ?_, fun u => by
          simpa [hactA_eq, smul_eq_mul] using hg_ofA u⟩
        constructor
        · intro h; apply C.ρ.injective; have h1 := congrArg C.ρ h
          rw [← hB_bil, hact_B, hB_bil, Equiv.apply_symm_apply] at h1
          exact σ.injective (mul_left_cancel₀ hfac0 h1)
        · intro h; apply C.ρ.injective
          rw [← hB_bil, hact_B, hB_bil, h, Equiv.apply_symm_apply]) _ hS
      exact ⟨S', List.mem_append_right _ (by dsimp only [c2OuterFamAt0]; rw [hxt, hQ_some]; exact hS'), hbij⟩

lemma c2OuterFam_stable [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {ζ : Fin (M.p ^ M.dQ)} :
    ∀ π ∈ GalLab f ℓ, TupleFamilyStable (c2OuterFam C ζ) π := by
  intro π hπ S hS
  obtain ⟨g, hgA0, htr⟩ := c2_gal_trO_eq C hπ
  obtain ⟨o, _, hS0⟩ := List.mem_flatMap.1 hS
  obtain ⟨S0', hS0', rfl⟩ := List.mem_map.1 hS0
  obtain ⟨S1', hS1', hbij⟩ := c2_A0_famAt0_bij C hgA0 S0' hS0'
  refine ⟨_, List.mem_flatMap.2 ⟨π o, List.mem_finRange _, List.mem_map.2 ⟨S1', hS1', rfl⟩⟩, fun u => ?_⟩
  constructor
  · rintro hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    obtain ⟨t', ht', ht'eq⟩ : ∃ t' ∈ S1', (fun j => g (t j)) = t' := ⟨_, (hbij t).1 ht, rfl⟩
    refine List.mem_map.2 ⟨t', ht', funext fun j => ?_⟩
    rw [← ht'eq, htr o (t j)]
  · rintro hu
    obtain ⟨t', ht', ht'eq⟩ := List.mem_map.1 hu
    have htr' : ∀ j, c2TrO C (π o) (t' j) = π (c2TrO C o (g⁻¹ (t' j))) := fun j => by
      have h := htr o (g⁻¹ (t' j))
      rw [show g (g⁻¹ (t' j)) = t' j from by change (g * g⁻¹) (t' j) = t' j; rw [mul_inv_cancel, Perm.one_apply]] at h
      exact h.symm
    have ht'' : (fun j => g⁻¹ (t' j)) ∈ S0' := (hbij _).2 (by simpa using ht')
    have hmem : (fun j => c2TrO C o (g⁻¹ (t' j))) ∈ S0'.map fun tup i => c2TrO C o (tup i) :=
      List.mem_map.2 ⟨fun j => g⁻¹ (t' j), ht'', rfl⟩
    have hu_eq : u = fun j => c2TrO C o (g⁻¹ (t' j)) := funext fun j => π.injective (by
      have h1 := congrFun ht'eq j
      rw [← h1, htr'])
    rw [hu_eq]; exact hmem

lemma c2_multilinearSep_complete {O : GOracle} (hO : Level0Spec O)
    [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) (hg : GoodInput f a ℓ)
    (hp2 : M.polar.xType = .orth → M.p ≠ 2)
    {ζ : Fin (M.p ^ M.dQ)} (hζ0 : C.ρ ζ ≠ 0)
    (hζ : ∀ x : GaloisField M.p M.dQ, x ≠ 0 → ∃ k < M.p ^ M.dQ - 1, (C.ρ ζ) ^ k = x) :
    let n := f.natDegree
    let pairs := c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ
    ∃ ws : List (ℤ × (Fin 3 → Fin n)),
      (multilinearSepFamilyP f a 3 (n ^ 3 + n ^ 2) pairs).run O = some ws ∧
      ws.length = pairs.length ∧
      (∀ q ∈ ws, q.1.natAbs ≤ pairs.length) ∧
      ∀ p ∈ pairs,
        slpVal ℓ (comboMultilinearSLP n 3 ws p.1) ≠
          slpVal ℓ (comboMultilinearSLP n 3 ws p.2) := by
  intro n pairs
  obtain ⟨hlen, hnd, hle, hmem⟩ := c2OuterFam_bounds C (ζ := ζ)
  have hne := c2_outerPairs_hne C hp2 hζ0 hζ
  have hgal := c2OuterFam_stable C (ζ := ζ)
  exact multilinearSepFamilyP_complete hO hg 3 (n ^ 3 + n ^ 2)
    (c2OuterFam C ζ) pairs hlen hnd hle hmem hne hgal

lemma c2_S0_apply_ofA [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {s : Perm (Fin f.natDegree)}
    (hs : s ∈ C.S₀) :
    letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
    letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
    ∃ fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ),
      fA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom ∧
      (∀ u₁ u₂, fA (u₁ + u₂) = fA u₁ + fA u₂) ∧
      (∀ (c : GaloisField M.p M.dQ) (u : Fin M.a₀ → GaloisField M.p M.dQ), fA (c • u) = c • fA u) ∧
      (∀ (w : Fin M.b → Fin (M.p ^ M.dQ)) (wB : Fin M.b → GaloisField M.p M.f₀),
        (∀ m, C.ρ (w m) = @algebraMap _ _ _ _ C.alg (wB m)) →
        ∀ u : Fin M.a₀ → Fin (M.p ^ M.dQ),
          s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
            c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (C.ρ.symm (fA (vecOf C.ρ u) i))) := by
  letI := C.alg; letI := C.instAG_A; letI := C.instMod_qA; letI := C.instMod_QA
  letI := C.instTower; letI := C.instAG_B; letI := C.instMod_qB
  rcases hs with ⟨Ls, hLs, rfl⟩
  obtain ⟨⟨xs, hxs⟩, hLs_eq⟩ := C.hψ_bij.2 ⟨Ls, hLs⟩
  have hLs_val : Ls = (C.ψ ⟨xs, hxs⟩ : Perm _) := (Subtype.ext_iff.1 hLs_eq).symm
  let fA : Perm (Fin M.a₀ → GaloisField M.p M.dQ) := C.eA.toEquiv.permCongr xs
  have hfA_mem : fA ∈ C.X.map (permCongrHom C.eA.toEquiv).toMonoidHom := ⟨xs, hxs, rfl⟩
  have hL_lin : ∃ L : (Fin M.a₀ → GaloisField M.p M.dQ) ≃ₗ[GaloisField M.p M.dQ] (Fin M.a₀ → GaloisField M.p M.dQ),
      L.toEquiv = fA := by
    have hpol := C.hXpol
    cases hx : M.polar.xType <;> rw [hx] at hpol <;> dsimp only at hpol
    · rw [hpol] at hfA_mem; obtain ⟨L, _, hL⟩ := hfA_mem; exact ⟨L, hL⟩
    · obtain ⟨_, _, Bf, _, _, _, hsp, _⟩ := hpol; rw [hsp] at hfA_mem; obtain ⟨L, _, hL⟩ := hfA_mem; exact ⟨L, hL⟩
    · obtain ⟨_, _, _, _, _, _, _, _, _, hsu, _⟩ := hpol; rw [hsu] at hfA_mem; obtain ⟨L, hL, _⟩ := hfA_mem.1; exact ⟨L, hL.symm⟩
    · obtain ⟨_, _, Q, _, _, hom, _⟩ := hpol; rw [hom] at hfA_mem
      have hOm_le_SO : OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q ≤
          SOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Q := by
        change Subgroup.closure _ ≤ _; rw [Subgroup.closure_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)
      obtain ⟨L, hL, _⟩ := (hOm_le_SO hfA_mem).1; exact ⟨L, hL.symm⟩
  obtain ⟨L, hL⟩ := hL_lin
  refine ⟨fA, hfA_mem, fun u₁ u₂ => by rw [← hL]; exact L.map_add u₁ u₂,
    fun c u => by rw [← hL]; exact L.map_smul c u, fun w wB hw u => ?_⟩
  apply C.φ.injective; apply C.ι.injective
  rw [C.hφ, C.hφ]
  change C.ι (M.vecIdx (((C.φ.trans C.ι.toEquiv).symm.permCongr Ls)
      (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) = _
  simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.trans_apply, Equiv.symm_trans_apply,
    C.hφs, C.hV.2.2.2.2.2.2.2.1, C.hφ]
  erw [C.ι.apply_symm_apply]
  change Ls (C.ι (M.vecIdx (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)))) = _
  rw [c2_ofA_tmul C wB hw u, hLs_val, C.hψ_tmul]
  have hxs_eq : (xs : Perm C.A) (C.eA.symm (vecOf C.ρ u)) = C.eA.symm (fA (vecOf C.ρ u)) := by
    simp [fA, Equiv.permCongr_apply]
  rw [hxs_eq, c2_ofA_tmul C wB hw]
  congr 2; funext i; simp [vecOf]

lemma c2_Emult_S0_inv [Fact (Nat.Prime M.p)] (C : C2Ctx f a ℓ M) {ζ : Fin (M.p ^ M.dQ)}
    (ws : List (ℤ × (Fin 3 → Fin f.natDegree))) :
    let pairs := c2OuterSepPairs C.eT M C.ops (c2SubElemsQ M.p M.dQ M.f₀ C.ops) ζ
    ∀ Q ∈ pairs.map (fun p => comboMultilinearSLP f.natDegree 3 ws p.1),
      ∀ s ∈ C.S₀, ∀ x : Fin f.natDegree → ℂ, Q.eval (x ∘ ⇑s) = Q.eval x := by
  intro pairs Q hQ s hs x
  obtain ⟨Q_p, hp, rfl⟩ := List.mem_map.1 hQ
  obtain ⟨_, hnd, _, hmem⟩ := c2OuterFam_bounds C (ζ := ζ)
  have hQ_nd : Q_p.1.Nodup := hnd Q_p.1 (hmem Q_p hp).1
  have hs0 : s C.src0 = C.src0 := (C.s0_le_a0 hs).1
  obtain ⟨fA, hfA_X, hfA_add, hfA_smul, hs_ofA⟩ := c2_S0_apply_ofA C hs
  let Q_q := M.p ^ M.dQ
  let subElems := c2SubElemsQ M.p M.dQ M.f₀ C.ops
  let normVecsB := allNormVecsListQ C.ops subElems M.b
  let nzA := (allVecsListQ (List.finRange Q_q) M.a₀).filter fun u =>
    (List.finRange M.a₀).any fun i => u i != C.ops.zero
  letI := C.alg
  have hsub := c2SubElemsQ_spec M.hp C.he1 C.heMul C.halg
  have h1_sub : C.ops.one ∈ subElems := (hsub _).2 ⟨1, (map_one _).trans C.hT.2.1.symm⟩
  have h0_sub : C.ops.zero ∈ subElems := (hsub _).2 ⟨0, (map_zero _).trans C.hT.1.symm⟩
  have hw_repr : ∀ w ∈ normVecsB, ∃ wB : Fin M.b → GaloisField M.p M.f₀,
      ∀ m, C.ρ (w m) = @algebraMap _ _ _ _ C.alg (wB m) := fun w hw => by
    obtain ⟨_, _, _, hm⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
    exact ⟨fun m => Classical.choose ((hsub _).1 (hm m)),
      fun m => (Classical.choose_spec ((hsub _).1 (hm m))).symm⟩
  let actV : (Fin M.a₀ → GaloisField M.p M.dQ) ≃ (Fin M.a₀ → GaloisField M.p M.dQ) := fA
  let actA : (Fin M.a₀ → Fin Q_q) ≃ (Fin M.a₀ → Fin Q_q) :=
    (Equiv.piCongrRight fun _ => C.ρ).trans (actV.trans (Equiv.piCongrRight fun _ => C.ρ.symm))
  have hactA_eq : ∀ u, actA u = fun i => C.ρ.symm (fA (vecOf C.ρ u) i) := fun _ => rfl
  have hactA_nz : ∀ u, u ∈ nzA ↔ actA u ∈ nzA := fun u => by
    have hfA0 : fA 0 = 0 := c2_map_zero_of_add hfA_add
    simp only [nzA, List.mem_filter, mem_allVecsListQ, List.mem_finRange, implies_true, true_and,
      List.any_eq_true, bne_iff_ne]
    constructor
    · rintro ⟨i, hi⟩
      have hu_ne : vecOf C.ρ u ≠ 0 := fun h => hi (C.ρ.injective (by simpa [vecOf, C.hT.1] using congrFun h i))
      have hfu_ne : fA (vecOf C.ρ u) ≠ 0 := fun h => hu_ne (fA.injective (h.trans hfA0.symm))
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hfu_ne
      exact ⟨j, fun h => hj (by simpa [C.hT.1, hactA_eq] using congrArg C.ρ h)⟩
    · rintro ⟨j, hj⟩
      have hfu_ne : fA (vecOf C.ρ u) ≠ 0 := fun h => hj (C.ρ.injective (by
        have hj0 : fA (vecOf C.ρ u) j = 0 := congrFun h j
        simp [hactA_eq, C.hT.1, hj0]))
      have hu_ne : vecOf C.ρ u ≠ 0 := fun h => hfu_ne (by rw [h, hfA0])
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hu_ne
      exact ⟨i, fun h => hi (by simpa [vecOf, C.hT.1] using congrArg C.ρ h)⟩
  have hs_act_w : ∀ w ∈ normVecsB, ∀ u,
      s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) =
        c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (actA u i) := fun w hw u => by
    obtain ⟨wB, hwB⟩ := hw_repr w hw
    simpa [hactA_eq] using hs_ofA w wB hwB u
  have h_bij : ∀ t : Fin 3 → Fin f.natDegree, t ∈ Q_p.1 ↔ (fun j => s (t j)) ∈ Q_p.1 := by
    dsimp only [pairs, c2OuterSepPairs] at hp
    simp only [List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hp
      obtain ⟨w₂, _, hif⟩ := List.mem_filterMap.1 hw'
      split_ifs at hif; cases hif
      intro t; constructor
      · rintro ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        refine List.mem_map.2 ⟨actA u, (hactA_nz u).1 hu, funext fun j => ?_⟩
        fin_cases j
        · change C.src0 = s C.src0; exact hs0.symm
        · change (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (actA u i)) =
            s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i))
          exact (hs_act_w w hw u).symm
        · change (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (actA u i)) =
            s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i))
          exact (hs_act_w w hw u).symm
      · rintro ht; obtain ⟨u', hu', hu'eq⟩ := List.mem_map.1 ht
        obtain ⟨u, rfl⟩ := actA.surjective u'
        refine List.mem_map.2 ⟨u, (hactA_nz u).2 hu', funext fun j => ?_⟩
        apply s.injective; have hj := congrFun hu'eq j
        fin_cases j
        · change s C.src0 = s (t 0); rw [hs0]; exact hj
        · change s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) = s (t 1)
          rw [hs_act_w w hw u]; exact hj
        · change s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) = s (t 2)
          rw [hs_act_w w hw u]; exact hj
    · obtain ⟨w, hw, hw'⟩ := List.mem_flatMap.1 hp
      obtain ⟨r₁, _, hr1'⟩ := List.mem_flatMap.1 hw'
      obtain ⟨r₂, _, hif⟩ := List.mem_filterMap.1 hr1'
      split_ifs at hif; cases hif
      have hact_sc : ∀ c u, actA (vScale C.ops c u) = vScale C.ops c (actA u) := fun c u => by
        funext i; apply C.ρ.injective
        have h1 : vecOf C.ρ (vScale C.ops c u) = C.ρ c • vecOf C.ρ u := funext fun j => by
          simp [vScale, C.hT.2.2.2.2.1, vecOf]
        simp [hactA_eq, h1, hfA_smul, vScale, C.hT.2.2.2.2.1]
      intro t; constructor
      · rintro ht; obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        refine List.mem_map.2 ⟨actA u, (hactA_nz u).1 hu, funext fun j => ?_⟩
        fin_cases j
        · change C.src0 = s C.src0; exact hs0.symm
        · change (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (actA u i)) =
            s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i))
          exact (hs_act_w w hw u).symm
        · change (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₁)) (actA u) i)) =
            s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₁)) u i))
          rw [hs_act_w w hw, hact_sc]
      · rintro ht; obtain ⟨u', hu', hu'eq⟩ := List.mem_map.1 ht
        obtain ⟨u, rfl⟩ := actA.surjective u'
        refine List.mem_map.2 ⟨u, (hactA_nz u).2 hu', funext fun j => ?_⟩
        apply s.injective; have hj := congrFun hu'eq j
        fin_cases j
        · change s C.src0 = s (t 0); rw [hs0]; exact hj
        · change s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) = s (t 1)
          rw [hs_act_w w hw u]; exact hj
        · change s (c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (vScale C.ops (C.ops.pow ζ (M.p ^ r₁)) u i)) = s (t 2)
          rw [hs_act_w w hw, hact_sc]; exact hj
    · have hnd_nzA : nzA.Nodup := (allVecsListQ_nodup (List.nodup_finRange Q_q) M.a₀).filter _
      have hbuck_bij : ∀ (w : Fin M.b → Fin Q_q) (hw : w ∈ normVecsB)
          (sing : List (Fin M.a₀ → Fin Q_q)) (hs_nd : sing.Nodup)
          (bil : (Fin M.a₀ → Fin Q_q) → (Fin M.a₀ → Fin Q_q) → Fin Q_q)
          (hsing_iff : ∀ u, u ∈ sing ↔ actA u ∈ sing)
          (hbil_eq : ∀ u v, bil (actA u) (actA v) = bil u v)
          {q : List (Fin 3 → Fin f.natDegree) × List (Fin 3 → Fin f.natDegree)},
          q ∈ c2FormBucketPairs C.ops C.src0 (fun u => c2FromTensorQ M C.eT fun i m => C.ops.mul (w m) (u i)) sing bil →
          ∀ t, t ∈ q.1 ↔ (fun j => s (t j)) ∈ q.1 := by
        intro w hw sing hs_nd bil hsing_iff hbil_eq q hq
        unfold c2FormBucketPairs at hq
        obtain ⟨c₁, _, hc2⟩ := List.mem_flatMap.1 hq
        obtain ⟨_, _, rfl⟩ := List.mem_map.1 hc2
        obtain ⟨j₀, _, hj₀, _⟩ := (c2_normVecs_mem_iff C h1_sub h0_sub w).1 hw
        have hinv := (c2_formBucketPairs_inv C.ops C.src0 _ (c2_ofA_inj C (w := w) ⟨j₀, by rw [hj₀, C.hT.2.1]; exact one_ne_zero⟩)
          sing hs_nd bil (Nat.pow_pos (Fact.out : M.p.Prime).pos)).2.2.2 c₁
        intro t; rw [hinv, hinv]; constructor
        · rintro ⟨hc10, u, hu, v, hv, huv, rfl⟩
          refine ⟨hc10, actA u, (hsing_iff u).1 hu, actA v, (hsing_iff v).1 hv,
            (hbil_eq u v).trans huv, funext fun j => ?_⟩
          fin_cases j <;> dsimp only
          · exact hs0
          · exact hs_act_w w hw u
          · exact hs_act_w w hw v
        · rintro ⟨hc10, u', hu', v', hv', huv', heq⟩
          obtain ⟨u, rfl⟩ := actA.surjective u'; obtain ⟨v, rfl⟩ := actA.surjective v'
          refine ⟨hc10, u, (hsing_iff u).2 hu', v, (hsing_iff v).2 hv',
            (hbil_eq u v).symm.trans huv', funext fun j => ?_⟩
          apply s.injective; have hj := congrFun heq j
          fin_cases j <;> dsimp only at hj ⊢
          · exact hj.trans hs0.symm
          · exact hj.trans (hs_act_w w hw u).symm
          · exact hj.trans (hs_act_w w hw v).symm
      have hpol := C.hXpol
      cases hxt : M.polar.xType <;> rw [hxt] at hp hpol <;> dsimp only at hp hpol
      · simp at hp
      · obtain ⟨Bmat, hB_some, Bf, _, _, hBeq, hsp, _⟩ := hpol
        rw [hB_some] at hp; dsimp only at hp; rw [hsp] at hfA_X
        obtain ⟨L, hLB, hL⟩ := hfA_X
        obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
        exact hbuck_bij w hw nzA hnd_nzA _ hactA_nz (fun u v => by
          apply C.ρ.injective
          rw [ffMatBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1, ffMatBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1]
          have h1 : (fun i => C.ρ (actA u i)) = L (vecOf C.ρ u) := by
            funext i; simp only [hactA_eq, Equiv.apply_symm_apply]; rw [← hL]; rfl
          have h2 : (fun i => C.ρ (actA v i)) = L (vecOf C.ρ v) := by
            funext i; simp only [hactA_eq, Equiv.apply_symm_apply]; rw [← hL]; rfl
          have hmat : ∀ i j, C.ρ (zvecEquivFin M.p M.dQ M.hp (Bmat i j)) = C.eF (Bmat i j) := fun i j => by
            simp [C2Ctx.ρ]
          simp_rw [hmat]
          have hsum1 : (∑ i : Fin M.a₀, ∑ j : Fin M.a₀, C.ρ (actA u i) * C.eF (Bmat i j) * C.ρ (actA v j)) =
              Bf (L (vecOf C.ρ u)) (L (vecOf C.ρ v)) := by
            rw [hBeq]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [congrFun h1 i, congrFun h2 j]
          have hsum2 : (∑ i : Fin M.a₀, ∑ j : Fin M.a₀, C.ρ (u i) * C.eF (Bmat i j) * C.ρ (v j)) =
              Bf (vecOf C.ρ u) (vecOf C.ρ v) := by rw [hBeq]; rfl
          rw [hsum1, hsum2]; exact hLB _ _) hp'
      · obtain ⟨Hmat, hH_some, fu, σu, hdu, _, _, hpow, _, hsu, _⟩ := hpol
        rw [hH_some] at hp; dsimp only at hp; rw [hsu] at hfA_X
        obtain ⟨⟨L, hL, hHL⟩, _⟩ := hfA_X
        let frobSU : Fin Q_q → Fin Q_q := fun x => C.ops.pow x (M.p ^ (M.dQ / 2))
        have hfrob_su : ∀ x, C.ρ (frobSU x) = σu (C.ρ x) := fun x => by
          dsimp only [frobSU]; rw [ffPow_eq C.ρ C.hT.2.1 C.hT.2.2.2.2.1, hpow, show M.dQ / 2 = fu by omega]
        let H := fun u v : Fin M.a₀ → GaloisField M.p M.dQ => ∑ i, ∑ j, σu (u i) * C.eF (Hmat i j) * v j
        have hB_bil : ∀ a b, C.ρ (ffHermBilin C.ops frobSU (fun i j => zvecEquivFin M.p M.dQ M.hp (Hmat i j)) a b) =
            H (vecOf C.ρ a) (vecOf C.ρ b) := fun a b => by
          rw [ffHermBilin_eq C.hT.1 C.hT.2.2.1 C.hT.2.2.2.2.1 (fun x => (hfrob_su x).symm)]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; simp [C2Ctx.ρ, vecOf]
        have hbil_eq : ∀ u v, ffHermBilin C.ops frobSU (fun i j => zvecEquivFin M.p M.dQ M.hp (Hmat i j)) (actA u) (actA v) =
            ffHermBilin C.ops frobSU (fun i j => zvecEquivFin M.p M.dQ M.hp (Hmat i j)) u v := fun u v => by
          apply C.ρ.injective; rw [hB_bil, hB_bil]
          have h1 : vecOf C.ρ (actA u) = L (vecOf C.ρ u) := by
            funext i; simp only [vecOf, hactA_eq, Equiv.apply_symm_apply]; rw [hL]; rfl
          have h2 : vecOf C.ρ (actA v) = L (vecOf C.ρ v) := by
            funext i; simp only [vecOf, hactA_eq, Equiv.apply_symm_apply]; rw [hL]; rfl
          rw [h1, h2]; exact hHL _ _
        obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
        exact hbuck_bij w hw _ (hnd_nzA.filter _) _ (fun u => by
          simp only [List.mem_filter, beq_iff_eq, hactA_nz u]
          change actA u ∈ nzA ∧ ffHermBilin C.ops frobSU _ u u = C.ops.zero ↔
            actA u ∈ nzA ∧ ffHermBilin C.ops frobSU _ (actA u) (actA u) = C.ops.zero
          rw [hbil_eq u u]) hbil_eq hp'
      · obtain ⟨Qmat, hQ_some, Qf, _, hQeq, hom, _⟩ := hpol
        rw [hQ_some] at hp; dsimp only at hp; rw [hom] at hfA_X
        have hOm_le_SO : OmegaV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Qf ≤
            SOV (GaloisField M.p M.dQ) (Fin M.a₀ → GaloisField M.p M.dQ) Qf := by
          change Subgroup.closure _ ≤ _; rw [Subgroup.closure_le]
          rintro _ ⟨a, ha, b, hb, rfl⟩
          exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ ha hb) (Subgroup.inv_mem _ ha)) (Subgroup.inv_mem _ hb)
        obtain ⟨L, hL, hQL⟩ := (hOm_le_SO hfA_X).1
        let qMatQ : Fin M.a₀ → Fin M.a₀ → Fin Q_q := fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)
        obtain ⟨hQ_eval, hB_bil⟩ := c2_orth_eval_and_polar C Qmat Qf hQeq
        have hQ_act : ∀ u, evalQuadMat C.ops M.a₀ qMatQ (actA u) = evalQuadMat C.ops M.a₀ qMatQ u := fun u => by
          apply C.ρ.injective; rw [← hQ_eval, ← hQ_eval]
          have h1 : vecOf C.ρ (actA u) = L (vecOf C.ρ u) := by
            funext i; simp only [vecOf, hactA_eq, Equiv.apply_symm_apply]; rw [hL]; rfl
          rw [h1]; exact hQL _
        have hbil_eq : ∀ u v, ffPolarBilin C.ops qMatQ (actA u) (actA v) = ffPolarBilin C.ops qMatQ u v := fun u v => by
          apply C.ρ.injective; rw [← hB_bil, ← hB_bil]
          have h1 : vecOf C.ρ (actA u) = L (vecOf C.ρ u) := by
            funext i; simp only [vecOf, hactA_eq, Equiv.apply_symm_apply]; rw [hL]; rfl
          have h2 : vecOf C.ρ (actA v) = L (vecOf C.ρ v) := by
            funext i; simp only [vecOf, hactA_eq, Equiv.apply_symm_apply]; rw [hL]; rfl
          have hsub : ∀ x y : Fin M.a₀ → GaloisField M.p M.dQ,
              QuadraticMap.polarBilin Qf x y = Qf (x + y) - Qf x - Qf y := fun x y => by
            rw [QuadraticMap.polarBilin_apply_apply]; rfl
          rw [h1, h2, hsub (L _), hsub (vecOf C.ρ u), ← map_add L, hQL, hQL, hQL]
        obtain ⟨w, hw, hp'⟩ := List.mem_flatMap.1 hp
        exact hbuck_bij w hw _ (hnd_nzA.filter _) _ (fun u => by
          simp only [List.mem_filter, beq_iff_eq, hactA_nz u,
            show ∀ v, evalQuadMat C.ops M.a₀ (fun i j => zvecEquivFin M.p M.dQ M.hp (Qmat i j)) v =
              evalQuadMat C.ops M.a₀ qMatQ v from fun _ => rfl, hQ_act]) hbil_eq hp'
  exact eval_relabel_combo_of_bij ws hQ_nd hQ_nd s h_bij x


end SepMult
end
end GaloisGroups.E2E.Primitive.PhaseC_HA

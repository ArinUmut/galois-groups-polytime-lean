import GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD.ProductAlgebraBase
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1Algebra
import GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1.F1CompRecogA

set_option autoImplicit false

/-!
# Slice Equivariance for paF1CompRecogP (PhaseB_PA_Cameron_F1/F1SliceEquivar.lean)
-/

namespace GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive
open GaloisGroups.E2E.Primitive.CartProdCore GaloisGroups.E2E.Primitive.PhaseA_TW_HC_CD
open scoped Polynomial

section SliceEquivar

noncomputable def f1RelToEquiv {m a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hcard : (a * b).factorial = m * (a.factorial ^ b * b.factorial))
    (rel : Fin m → Fin (a * b) → Fin (a * b) → Bool)
    (heq : ∀ x, isEquivPartitionAB (rel x) a b = true)
    (hnd : ((List.finRange m).map fun x => canonClasses (rel x)).Nodup) :
    Fin m ≃ Equipartition a b (a * b) := by
  classical
  let d := a * b
  have hP : ∀ x : Fin m, (∀ B ∈ ((canonClasses (rel x)).map List.toFinset).toFinset,
      Finset.card B = a) ∧
      ((canonClasses (rel x)).map List.toFinset).toFinset.card = b ∧
      (∀ B₁ ∈ ((canonClasses (rel x)).map List.toFinset).toFinset,
       ∀ B₂ ∈ ((canonClasses (rel x)).map List.toFinset).toFinset,
         B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      ((canonClasses (rel x)).map List.toFinset).toFinset.sup id = Finset.univ := by
    intro x
    have hv := heq x
    simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hv
    have hrefl : ∀ u, rel x u u = true := fun u => hv.1.1.1.1 u
    have hsymm : ∀ u v, rel x u v = true → rel x v u = true := fun u v h => by
      have := hv.1.1.1.2 u v; simp_all
    have htrans : ∀ u v w, rel x u v = true → rel x v w = true → rel x u w = true := fun u v w h1 h2 => by
      have := hv.1.1.2 u v w; simp_all
    have hinj_set : ∀ B₁ ∈ canonClasses (rel x), ∀ B₂ ∈ canonClasses (rel x),
        B₁.toFinset = B₂.toFinset → B₁ = B₂ := fun B₁ hB1 B₂ hB2 he => by
      rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hB1 hB2
      obtain ⟨u₁, -, rfl⟩ := hB1
      obtain ⟨u₂, -, rfl⟩ := hB2
      have heq_f : (fun v => rel x u₁ v) = (fun v => rel x u₂ v) := funext fun z => by
        have hm1 : z ∈ ((List.finRange d).filter fun v => rel x u₁ v).toFinset ↔
            z ∈ ((List.finRange d).filter fun v => rel x u₂ v).toFinset := by rw [he]
        simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and] at hm1
        exact Bool.eq_iff_iff.2 hm1
      rw [heq_f]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨B, hB, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS)
      rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hB
      obtain ⟨u, -, rfl⟩ := hB
      rw [List.toFinset_card_of_nodup ((List.nodup_finRange d).filter _)]
      exact beq_iff_eq.1 (hv.2 _ (by rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map]; exact ⟨u, List.mem_finRange u, rfl⟩))
    · rw [List.toFinset_card_of_nodup, List.length_map, beq_iff_eq.1 hv.1.2]
      exact ((by rw [canonClasses, List.nodup_mergeSort]; exact f1_nodup_eraseDups _ _ le_rfl :
        (canonClasses (rel x)).Nodup).map_on hinj_set)
    · intro S₁ hS1 S₂ hS2 hne
      refine Finset.disjoint_left.2 fun z hz1 hz2 => hne ?_
      obtain ⟨B₁, hB1, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS1)
      obtain ⟨B₂, hB2, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hS2)
      ext w
      simp only [List.mem_toFinset] at hz1 hz2 ⊢
      rw [canonClasses, List.mem_mergeSort, List.mem_eraseDups, List.mem_map] at hB1 hB2
      obtain ⟨u₁, -, rfl⟩ := hB1
      obtain ⟨u₂, -, rfl⟩ := hB2
      simp only [List.mem_filter, List.mem_finRange, true_and] at hz1 hz2 ⊢
      exact ⟨fun hw => htrans u₂ z w hz2 (htrans z u₁ w (hsymm _ _ hz1) hw),
        fun hw => htrans u₁ z w hz1 (htrans z u₂ w (hsymm _ _ hz2) hw)⟩
    · ext j; simp only [Finset.mem_sup, id_eq, Finset.mem_univ, iff_true, List.mem_toFinset, List.mem_map]
      obtain ⟨B, hB, hj, -⟩ := (mem_canonClasses_iff (rel x) hrefl hsymm htrans j j).2 (hrefl j)
      exact ⟨B.toFinset, ⟨B, hB, rfl⟩, List.mem_toFinset.2 hj⟩
  let f : Fin m → Equipartition a b d := fun x =>
    ⟨((canonClasses (rel x)).map List.toFinset).toFinset, ⟨(hP x).2.1, (hP x).1, (hP x).2.2.1, (hP x).2.2.2⟩⟩
  have hrel_iff : ∀ x j₁ j₂, (∃ S ∈ (f x).1, j₁ ∈ S ∧ j₂ ∈ S) ↔ rel x j₁ j₂ = true := fun x j₁ j₂ => by
    have hv := heq x
    simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hv
    simpa [f, List.mem_toFinset, List.mem_map] using
      mem_canonClasses_iff (rel x) hv.1.1.1.1 (fun u v h => by have := hv.1.1.1.2 u v; simp_all)
        (fun u v w h1 h2 => by have := hv.1.1.2 u v w; simp_all) j₁ j₂
  have hinj : Function.Injective f := fun x₁ x₂ hfx =>
    injective_of_nodup_map_finRange _ hnd <| canonClasses_eq_of_rel_eq fun j₁ j₂ =>
      Bool.eq_iff_iff.2 (by rw [← hrel_iff x₁ j₁ j₂, ← hrel_iff x₂ j₁ j₂, hfx])
  have hcardE : Fintype.card (Equipartition a b d) = m := by
    have hm_mul := card_equipartition_mul (by omega : 1 ≤ a) (by omega : 1 ≤ b)
    rw [Nat.card_eq_fintype_card] at hm_mul
    have hpos : 0 < Nat.factorial a ^ b * Nat.factorial b :=
      Nat.mul_pos (pow_pos (Nat.factorial_pos a) b) (Nat.factorial_pos b)
    exact Nat.mul_right_cancel hpos (hm_mul.trans hcard)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, by simp [hcardE]⟩)

theorem f1RelToEquiv_rel_iff {m a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (hcard : (a * b).factorial = m * (a.factorial ^ b * b.factorial))
    (rel : Fin m → Fin (a * b) → Fin (a * b) → Bool)
    (heq : ∀ x, isEquivPartitionAB (rel x) a b = true)
    (hnd : ((List.finRange m).map fun x => canonClasses (rel x)).Nodup)
    (x : Fin m) (j₁ j₂ : Fin (a * b)) :
    (∃ S ∈ (f1RelToEquiv ha hb hcard rel heq hnd x).1, j₁ ∈ S ∧ j₂ ∈ S) ↔ rel x j₁ j₂ = true := by
  have hv := heq x
  simp only [isEquivPartitionAB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hv
  simpa [f1RelToEquiv, Equiv.ofBijective, List.mem_toFinset, List.mem_map] using
    mem_canonClasses_iff (rel x) hv.1.1.1.1 (fun u v h => by have := hv.1.1.1.2 u v; simp_all)
      (fun u v w h1 h2 => by have := hv.1.1.2 u v w; simp_all) j₁ j₂

private lemma paF1_unpack_O_glob {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {c₀ : ℤ} {lam₀ : ℕ} {R₃ : ℤ[X]} {b₃ : List (ℚ × ℚ)}
    (hres3 : (firstSomeLabResP f a (coordTupleEnum cand.l cand.m 3).length
      ((coordTupleEnum cand.l cand.m 3).length * 4 * (f.natDegree + 1) + 1)
      ((List.range ((coordTupleEnum cand.l cand.m 3).length ^ 2 * 3 + 1)).map (· + 1))
      (fun lam idx => coordTupleSLP cand c₀ 3 lam ((coordTupleEnum cand.l cand.m 3).get idx))).run O =
        some (lam₀, R₃, b₃))
    {O_glob : List (Fin cand.l × (Fin 3 ↪ Fin cand.m))}
    (hO_cand : O_glob ∈ (filterFinOrbs (coordTupleEnum cand.l cand.m 3).get (fun _ => true) id
      ((resFactorOrbitsP R₃ b₃ (coordTupleEnum cand.l cand.m 3).length).run O)).filter fun O_glob =>
        let d0 := (f1SliceFilter (cand := cand) O_glob ⟨0, by have := cand.hl; omega⟩).length
        8 ≤ d0 && (List.finRange cand.l).all fun c =>
          (f1SliceFilter (cand := cand) O_glob c).length == d0) :
    O_glob.Nodup ∧
    (∀ p ∈ O_glob, ∀ q, q ∈ O_glob ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      (w.right p.1, p.2.trans (w.left (w.right p.1)).toEmbedding) = q) ∧
    (∀ p ∈ f1SliceFilter (cand := cand) O_glob ⟨0, by have := cand.hl; omega⟩,
     ∀ q ∈ f1SliceFilter (cand := cand) O_glob ⟨0, by have := cand.hl; omega⟩,
       ∃ σ ∈ CartProdCore.coordCompGroup cand (GalLab f ℓ) ⟨0, by have := cand.hl; omega⟩,
         p.trans σ.toEmbedding = q) := by
  classical
  let Ω₃ := coordTupleEnum cand.l cand.m 3
  have hwr3 : ∀ lam, ∃ act : Perm (Fin f.natDegree) → Fin Ω₃.length → Fin Ω₃.length,
      (∀ π ∈ GalLab f ℓ, (Finset.univ.val.map fun j =>
        slpVal ℓ ((coordTupleSLP cand c₀ 3 lam (Ω₃.get j)).relabel π)) =
        Finset.univ.val.map fun j => slpVal ℓ (coordTupleSLP cand c₀ 3 lam (Ω₃.get j))) ∧
      Core.Equivariant ℓ act (fun j => (coordTupleSLP cand c₀ 3 lam (Ω₃.get j)).toMvPolynomial) ∧
      (∀ i j : Fin Ω₃.length, (∃ π ∈ GalLab f ℓ, act π i = j) ↔
        ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
          (w.right (Ω₃.get i).1, (Ω₃.get i).2.trans (w.left (w.right (Ω₃.get i).1)).toEmbedding) = Ω₃.get j) :=
    fun lam => by
      refine f1_wr_equivar_stable hle Ω₃ (nodup_coordTupleEnum cand.l cand.m 3)
        (fun w cp => (w.right cp.1, cp.2.trans (w.left (w.right cp.1)).toEmbedding))
        (fun _ _ => Prod.ext rfl (by ext; rfl))
        (fun _ _ _ _ _ _ => Prod.ext rfl (by ext; simp [Wr.mul_left_apply]))
        (fun _ _ _ _ => mem_coordTupleEnum _)
        (fun idx => coordTupleSLP cand c₀ 3 lam (Ω₃.get idx))
        (fun w _ i => by simp [slpVal_relabel_coordTupleSLP, List.get_eq_getElem, List.getElem_idxOf])
  have hglob3 := firstSomeLabResP_sound hO hg (fun lam _ => (hwr3 lam).choose_spec.1) hres3
  obtain ⟨act3, -, heq3, hact3_iff⟩ := hwr3 lam₀
  have hspec3 := resFactorOrbitsP_spec hO (fun idx => coordTupleSLP cand c₀ 3 lam₀ (Ω₃.get idx))
    act3 heq3 hglob3.2.1 hglob3.2.2.1 hglob3.2.2.2
  have hO_filt := (List.mem_filter.1 hO_cand).1
  obtain ⟨B₃, hB3, hO_map⟩ := mem_filterFinOrbs_all hO_filt
  have hO_nd : O_glob.Nodup :=
    hO_map ▸ (hspec3.1 B₃ hB3).map (List.nodup_iff_injective_get.mp (nodup_coordTupleEnum cand.l cand.m 3))
  have hO_iff : ∀ p ∈ O_glob, ∀ q, q ∈ O_glob ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      (w.right p.1, p.2.trans (w.left (w.right p.1)).toEmbedding) = q := by
    intro p hp q
    rw [hO_map, List.mem_map] at hp ⊢
    obtain ⟨i, hi, rfl⟩ := hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (mem_coordTupleEnum q)
    exact ⟨fun ⟨j', hj', he⟩ => (hact3_iff i ⟨j, hj⟩).1 ((hspec3.2.2 B₃ hB3 i hi ⟨j, hj⟩).1
      (((List.nodup_iff_injective_get.mp (nodup_coordTupleEnum _ _ _)).eq_iff.1 he) ▸ hj')),
      fun hw => ⟨⟨j, hj⟩, (hspec3.2.2 B₃ hB3 i hi ⟨j, hj⟩).2 ((hact3_iff i ⟨j, hj⟩).2 hw), rfl⟩⟩
  let c₀' : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  have hO_trans : ∀ p ∈ f1SliceFilter (cand := cand) O_glob c₀',
      ∀ q ∈ f1SliceFilter (cand := cand) O_glob c₀',
      ∃ σ ∈ CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀', p.trans σ.toEmbedding = q := by
    intro p hp q hq
    simp only [f1SliceFilter, List.mem_filterMap] at hp hq
    obtain ⟨cp, hcpO, hcp⟩ := hp
    obtain ⟨cq, hcqO, hcq⟩ := hq
    by_cases hc1 : cp.1 = c₀'
    · rw [ite_eq_left (beq_iff_eq.2 hc1)] at hcp
      by_cases hc2 : cq.1 = c₀'
      · rw [ite_eq_left (beq_iff_eq.2 hc2)] at hcq
        have hpe : cp.2 = p := Option.some.inj hcp
        have hqe : cq.2 = q := Option.some.inj hcq
        obtain ⟨w, hw, hwq⟩ := (hO_iff cp hcpO cq).1 hcqO
        refine ⟨w.left c₀', CartProdCore.mem_coordCompGroup cand (GalLab f ℓ) c₀' _ |>.2 ⟨w, hw, ?_, rfl⟩, ?_⟩
        · have := Prod.ext_iff.1 hwq; rw [hc1, hc2] at this; exact this.1
        · have hwr : w.right c₀' = c₀' := by
            have := (Prod.ext_iff.1 hwq).1
            rwa [hc1, hc2] at this
          have := (Prod.ext_iff.1 hwq).2
          rw [hc1, hwr, hpe, hqe] at this
          exact this
      · rw [ite_eq_right (fun h => hc2 (beq_iff_eq.1 h))] at hcq; cases hcq
    · rw [ite_eq_right (fun h => hc1 (beq_iff_eq.1 h))] at hcp; cases hcp
  exact ⟨hO_nd, hO_iff, hO_trans⟩

def F1RelSound (f : ℤ[X]) (ℓ : Labelling f) (cand : CartProdCand f.natDegree)
    (fc : F1CompData f.natDegree cand) : Prop :=
  ∃ (hcard : (fc.a_p * fc.b_p).factorial = cand.m * (fc.a_p.factorial ^ fc.b_p * fc.b_p.factorial))
    (heq : ∀ c x, isEquivPartitionAB (fc.rel c x) fc.a_p fc.b_p = true)
    (hnd : ∀ c, ((List.finRange cand.m).map fun x => canonClasses (fc.rel c x)).Nodup),
    (∀ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ → ∀ c : Fin cand.l,
      ∃ σ : Perm (Fin (fc.a_p * fc.b_p)), ∀ x u v,
        fc.rel (w.right c) (w.left (w.right c) x) (σ u) (σ v) = fc.rel c x u v) ∧
    (let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
     let e₀ := f1RelToEquiv fc.ha fc.hb hcard (fc.rel c₀) (heq c₀) (hnd c₀)
     (CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀).map (permCongrHom e₀).toMonoidHom ≤
       (partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p)).range ∧
     IsPretransitive
       (((CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀).map (permCongrHom e₀).toMonoidHom).comap
         (partActHom fc.a_p fc.b_p (fc.a_p * fc.b_p)))
       (Fin (fc.a_p * fc.b_p)))

theorem paF1_rel_equivar_of_run {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {cand : CartProdCand f.natDegree} (hle : GalLab f ℓ ≤ cand.wrToPerm.range)
    {fc : F1CompData f.natDegree cand} (hrun : (paF1CompRecogP f a cand).run O = some fc) :
    F1RelSound f ℓ cand fc := by
  classical
  have hdeg : 0 < f.natDegree := by
    have := (irreducible_map_rat hg.1.isPrimitive hg.2.1).natDegree_pos
    rwa [hg.1.natDegree_map (Int.castRingHom ℚ)] at this
  unfold paF1CompRecogP at hrun
  rw [ite_eq_right (by simp [hdeg]), Prog.run_bind] at hrun
  cases hst_r : (buildSliceTowerP f a cand).run O with
  | none => rw [hst_r] at hrun; cases hrun
  | some st =>
  rw [hst_r] at hrun; simp only [Prog.run_bind] at hrun
  let c₀ : Fin cand.l := ⟨0, by have := cand.hl; omega⟩
  cases hcut : (sliceLandauCompP f a cand st c₀ (cand.m ^ 8)).run O with
  | some _ => rw [hcut] at hrun; cases hrun
  | none =>
  rw [hcut] at hrun; simp only [Prog.run_bind] at hrun
  set Ω₃ := coordTupleEnum cand.l cand.m 3; set N₃ := Ω₃.length
  cases hres3 : (firstSomeLabResP f a N₃ (N₃ * 4 * (f.natDegree + 1) + 1)
      ((List.range (N₃ ^ 2 * 3 + 1)).map (· + 1))
      (fun lam idx => coordTupleSLP cand st.tower.c₀ 3 lam (Ω₃.get idx))).run O with
  | none => rw [hres3] at hrun; cases hrun
  | some triple3 =>
  rcases triple3 with ⟨lam₀, R₃, b₃⟩
  rw [hres3] at hrun; simp only [Prog.run_bind] at hrun
  obtain ⟨O_glob, hO_cand, hO_run⟩ := firstSomeM_eq_some hrun
  obtain ⟨hO_nd, hO_iff, hO_trans⟩ := paF1_unpack_O_glob hO hg hle hres3 hO_cand
  set O_at := f1SliceFilter (cand := cand) O_glob
  set P_glob := f1PairEnum cand O_glob; set N₂ := P_glob.length
  by_cases hN2 : (N₂ == 0) = true
  · rw [ite_eq_left hN2] at hO_run; cases hO_run
  rw [ite_eq_right hN2, Prog.run_bind] at hO_run
  cases hpair : (firstSomeOrbitsFilterP f a N₂ (N₂ * 7 * (f.natDegree + 1) + 1)
      ((List.range (N₂ ^ 2 * 6 + 1)).map (· + 1))
      (fun lam idx => f1PairSLP cand st.tower.c₀ lam (P_glob.get idx)) P_glob.get
      (fun _ => true) id).run O with
  | none => rw [hpair] at hO_run; cases hO_run
  | some pairOrbs =>
  rw [hpair] at hO_run; dsimp only at hO_run
  obtain ⟨blk, hblk_mem, hblk_run⟩ := firstSomeM_eq_some hO_run
  erw [Prog.run_bind, run_graphComponentsP] at hblk_run
  set comps := graphComponents (f1GraphOfPairOrb cand O_glob blk)
  set parts_at := f1PartsAt O_glob comps
  set d := (parts_at c₀).length
  split_ifs at hblk_run with hd
  · cases hblk_run
  have hd' : 8 ≤ d ∧ d ≤ Nat.sqrt (2 * cand.m) ∧
      (List.finRange cand.l).all (fun c => decide ((parts_at c).length = d) &&
        validBlockPartsB (O_at c) (parts_at c)) = true := by
    simpa using hd
  obtain ⟨hd8, hd_sq, hd_all⟩ := hd'
  have hd_eq : ∀ c, (parts_at c).length = d := fun c => by
    have h := List.all_eq_true.1 hd_all c (List.mem_finRange c)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  rw [Prog.run_bind] at hblk_run
  cases hres_c1 : (firstSomeLabResP f a ((List.finRange cand.l).flatMap fun c =>
      (List.finRange d).map fun j => (c, j)).length _ _ _).run O with
  | none => rw [hres_c1] at hblk_run; cases hblk_run
  | some tripC1 =>
  rcases tripC1 with ⟨c₁, R_p, b_p⟩
  rw [hres_c1] at hblk_run; dsimp only at hblk_run
  rw [Prog.run_bind] at hblk_run
  cases htrip : (firstSomeOrbitsFilterP f a _ _ _ _ _ (fun _ => true) id).run O with
  | none => rw [htrip] at hblk_run; cases hblk_run
  | some tripOrbs =>
  rw [htrip] at hblk_run; dsimp only at hblk_run
  rw [Prog.run_bind, Prog.run_pure'] at hblk_run
  obtain ⟨_, O₁, _, hO1_split, hchk_run, -⟩ := List.findSome?_eq_some_iff.1 hblk_run
  have hO1_mem : O₁ ∈ tripOrbs := by simp [hO1_split]
  unfold f1CheckParams at hchk_run
  obtain ⟨_, p, _, _, hp_if, -⟩ := List.findSome?_eq_some_iff.1 hchk_run
  dsimp only at hp_if
  split_ifs at hp_if with hpar hchk
  all_goals try exact False.elim (Option.noConfusion hp_if)
  have hfc_eq := Option.some.inj hp_if; subst hfc_eq
  obtain ⟨hP_nd, hP_mem, hwr2⟩ := f1_pair_setup hle O_glob hO_nd
    (fun w hw cp hcp => (hO_iff cp hcp _).2 ⟨w, hw, rfl⟩) st.tower.c₀
  unfold firstSomeOrbitsFilterP at hpair; rw [Prog.run_bind] at hpair
  cases hres2 : (firstSomeLabResP f a N₂ _ _ _).run O with
  | none => rw [hres2] at hpair; cases hpair
  | some t2 =>
  rcases t2 with ⟨lam2, R2, b2⟩
  rw [hres2] at hpair
  simp only [Prog.run_bind, run_stepsLinP, Prog.run_pure', Option.some.injEq] at hpair
  subst hpair
  have hglob2 := firstSomeLabResP_sound hO hg (fun lam _ => (hwr2 lam).choose_spec.1) hres2
  obtain ⟨act2, -, heq2, hact2_iff⟩ := hwr2 lam2
  have hspec2 := resFactorOrbitsP_spec hO (fun idx => f1PairSLP cand st.tower.c₀ lam2 (P_glob.get idx))
    act2 heq2 hglob2.2.1 hglob2.2.2.1 hglob2.2.2.2
  obtain ⟨B₂, hB2, hblk_map⟩ := mem_filterFinOrbs_all hblk_mem
  have hcomp_inv : ∀ (w : Wr cand.m cand.l), cand.wrToPerm w ∈ GalLab f ℓ → ∀ c B, B ∈ parts_at c →
      ∃ B' ∈ parts_at (w.right c), B'.Nodup ∧ B.Nodup ∧
        ∀ ω', ω' ∈ B' ↔ ∃ ω₀ ∈ B, ω' = ω₀.trans (w.left (w.right c)).toEmbedding := fun w hw c B hB => by
    have hblk_w : ∀ p ∈ f1PairEnum cand O_glob, (p ∈ blk ↔
        (w.right p.1, p.2.1.trans (w.left (w.right p.1)).toEmbedding,
          p.2.2.trans (w.left (w.right p.1)).toEmbedding) ∈ blk) := by
      intro p hp
      rw [hblk_map, List.mem_map, List.mem_map]
      constructor
      · rintro ⟨i0, hi0, he0⟩
        have hp' : P_glob.get i0 ∈ f1PairEnum cand O_glob := he0.symm ▸ hp
        obtain ⟨j0, hj0, heq0⟩ := List.mem_iff_getElem.1 (hP_mem w (P_glob.get i0) hw hp')
        refine ⟨⟨j0, hj0⟩, (hspec2.2.2 B₂ hB2 i0 hi0 ⟨j0, hj0⟩).2
          ((hact2_iff i0 ⟨j0, hj0⟩).2 ⟨w, hw, by simpa only [List.get_eq_getElem] using heq0.symm⟩),
          by rw [← he0]; simpa only [P_glob, List.get_eq_getElem] using heq0⟩
      · rintro ⟨i0, hi0, he0⟩
        obtain ⟨j0, hj0, heq0⟩ := List.mem_iff_getElem.1 hp
        have hw' : cand.wrToPerm w⁻¹ ∈ GalLab f ℓ := by rw [map_inv]; exact (GalLab f ℓ).inv_mem hw
        refine ⟨⟨j0, hj0⟩, (hspec2.2.2 B₂ hB2 i0 hi0 ⟨j0, hj0⟩).2 ((hact2_iff i0 ⟨j0, hj0⟩).2 ⟨w⁻¹, hw', ?_⟩),
          by simpa only [P_glob, List.get_eq_getElem] using heq0⟩
        rw [show P_glob.get ⟨j0, hj0⟩ = p from by simpa only [P_glob, List.get_eq_getElem] using heq0, he0]
        exact Prod.ext (by simp [Wr.inv_right']) (Prod.ext (by ext k; simp [Wr.inv_left_apply, Wr.inv_right'])
          (by ext k; simp [Wr.inv_left_apply, Wr.inv_right']))
    obtain ⟨g_V, hgV_get, hgV_adj⟩ := f1_graph_aut_of_wr cand O_glob hO_nd blk w
      (fun cp hcp => (hO_iff cp hcp _).2 ⟨w, hw, rfl⟩) hblk_w
    obtain ⟨C, hC, hC_eq⟩ := List.mem_filterMap.1 hB
    cases hhd : C.head? with
    | none => rw [hhd] at hC_eq; cases hC_eq
    | some idx =>
    rw [hhd] at hC_eq; dsimp only at hC_eq
    split_ifs at hC_eq with hidx
    have hBeq := (Option.some.inj hC_eq).symm
    have hcidx : (O_glob.get idx).1 = c := beq_iff_eq.1 hidx
    have hidx_mem : idx ∈ C := List.mem_of_head? hhd
    have hCsame : ∀ u ∈ C, (O_glob.get u).1 = c := fun u hu => by
      have hreach := (graphComponents_same_iff (f1GraphOfPairOrb cand O_glob blk) idx u).1 ⟨C, hC, hidx_mem, hu⟩
      have hwalk : ∀ {v₁ v₂ : Fin O_glob.length},
          (f1GraphOfPairOrb cand O_glob blk).toGraph.Walk v₁ v₂ →
            (O_glob.get v₁).1 = c → (O_glob.get v₂).1 = c := by
        intro v₁ v₂ wk
        induction wk with
        | nil => exact id
        | @cons v₁ v₂ v₃ hadj _ ih =>
          intro hv1
          have hv12 : (O_glob.get v₁).1 = (O_glob.get v₂).1 := by
            simp only [f1GraphOfPairOrb, GraphData.toGraph, decide_eq_true_eq] at hadj
            rcases hadj with ⟨_, ⟨h1, -⟩ | ⟨h1, -⟩⟩ <;> [exact h1; exact h1.symm]
          exact ih (hv12.symm.trans hv1)
      obtain ⟨wk⟩ := hreach
      exact hwalk wk hcidx
    have hgraph_inv : ∀ g ∈ Subgroup.closure ({g_V} : Set (Perm (Fin O_glob.length))),
        ∀ u v, (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj (g u) (g v) ↔
          (f1GraphOfPairOrb cand O_glob blk).toGraph.Adj u v := fun g hg => by
      induction hg using Subgroup.closure_induction with
      | mem x hx => subst hx; exact fun u v => hgV_adj u v
      | one => intro u v; simp
      | mul x y _ _ ihx ihy => intro u v; rw [Perm.mul_apply, Perm.mul_apply, ihx, ihy]
      | inv x _ ihx => intro u v; have h := (ihx (x⁻¹ u) (x⁻¹ v)).symm; simpa using h
    obtain ⟨C', hC', hC'_inv⟩ := graphComponents_invariant (Γ := f1GraphOfPairOrb cand O_glob blk)
      (G := Subgroup.closure ({g_V} : Set (Perm (Fin O_glob.length)))) hgraph_inv g_V
      (Subgroup.subset_closure rfl) C hC
    let C'' : List (Fin O_glob.length) := C'
    have hC'' : C'' ∈ comps := hC'
    have hC''_inv : ∀ v : Fin O_glob.length, v ∈ C'' ↔ g_V⁻¹ v ∈ C := hC'_inv
    obtain ⟨idx', l', hC'cons⟩ := List.ne_nil_iff_exists_cons.1
      (graphComponents_nonempty (f1GraphOfPairOrb cand O_glob blk) C'' hC'')
    have hidx'_mem : idx' ∈ C'' := hC'cons ▸ List.mem_cons_self
    have hC'_same : ∀ u' ∈ C'', (O_glob.get u').1 = w.right c := fun u' hu' => by
      have hu := (hC''_inv u').1 hu'
      have hget := hgV_get (g_V⁻¹ u')
      rw [show g_V (g_V⁻¹ u') = u' from Equiv.apply_symm_apply g_V u'] at hget
      rw [hget, hCsame _ hu]
    let B' := C''.map fun u' => (O_glob.get u').2
    have hB'_mem : B' ∈ parts_at (w.right c) := by
      dsimp only [parts_at, f1PartsAt, B']
      refine List.mem_filterMap.2 ⟨C'', hC'', ?_⟩
      rw [hC'cons]
      dsimp only [List.head?]
      rw [ite_eq_left (beq_iff_eq.2 (hC'_same idx' hidx'_mem))]
    refine ⟨B', hB'_mem,
      (graphComponents_nodup (f1GraphOfPairOrb cand O_glob blk) C'' hC'').map_on (fun u₁ hu₁ u₂ hu₂ he =>
        hO_nd.get_inj_iff.1 (Prod.ext ((hC'_same u₁ hu₁).trans (hC'_same u₂ hu₂).symm) he)),
      hBeq ▸ (graphComponents_nodup (f1GraphOfPairOrb cand O_glob blk) C hC).map_on (fun u₁ hu₁ u₂ hu₂ he =>
        hO_nd.get_inj_iff.1 (Prod.ext ((hCsame u₁ hu₁).trans (hCsame u₂ hu₂).symm) he)),
      fun ω' => ?_⟩
    constructor
    · intro hω'
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hω'
      have hu := (hC''_inv u').1 hu'
      refine ⟨(O_glob.get (g_V⁻¹ u')).2, hBeq ▸ List.mem_map.2 ⟨g_V⁻¹ u', hu, rfl⟩, ?_⟩
      have hget := hgV_get (g_V⁻¹ u')
      rw [show g_V (g_V⁻¹ u') = u' from Equiv.apply_symm_apply g_V u'] at hget
      rw [hCsame _ hu] at hget
      exact congrArg Prod.snd hget
    · rintro ⟨ω₀, hω₀, rfl⟩
      rw [hBeq] at hω₀
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hω₀
      refine List.mem_map.2 ⟨g_V u, (hC''_inv (g_V u)).2
        (by rw [show g_V⁻¹ (g_V u) = u from Equiv.symm_apply_apply g_V u]; exact hu), ?_⟩
      have hget := hgV_get u; rw [hCsame u hu] at hget
      exact congrArg Prod.snd hget
  have hsys : ∀ c : Fin cand.l,
      IsTupleBlockSystem (O_at c) (parts_at c) (CartProdCore.coordCompGroup cand (GalLab f ℓ) c) := fun c =>
    (validBlockPartsB_spec (by
      have h := List.all_eq_true.1 hd_all c (List.mem_finRange c)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2) fun σ hσ B hB => by
      obtain ⟨w, hw, hwc, rfl⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c σ).1 hσ
      obtain ⟨B', hB', -, -, hbij⟩ := hcomp_inv w hw c B hB
      exact ⟨B', hwc ▸ hB', fun ω => by simpa [hwc] using hbij ω⟩).1
  let actB : Wr cand.m cand.l → Fin cand.l × Fin d → Fin cand.l × Fin d := fun w cj =>
    (w.right cj.1, if hw : cand.wrToPerm w ∈ GalLab f ℓ then
      Fin.cast (hd_eq (w.right cj.1)) (List.get_of_mem (hcomp_inv w hw cj.1
        ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2)) (List.get_mem _ _)).choose_spec.1).choose
      else cj.2)
  have hactB_spec : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) cj, (actB w cj).1 = w.right cj.1 ∧
      ∀ ω', ω' ∈ (parts_at (actB w cj).1).get (Fin.cast (hd_eq _).symm (actB w cj).2) ↔
        ∃ ω₀ ∈ (parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2),
          ω' = ω₀.trans (w.left (w.right cj.1)).toEmbedding := fun w hw cj => by
    dsimp only [actB]; refine ⟨rfl, fun ω' => ?_⟩; rw [dite_eq_left hw]
    have hsp := (hcomp_inv w hw cj.1 ((parts_at cj.1).get (Fin.cast (hd_eq cj.1).symm cj.2)) (List.get_mem _ _)).choose_spec
    have hidx : Fin.cast (hd_eq (w.right cj.1)).symm
        (Fin.cast (hd_eq (w.right cj.1)) (List.get_of_mem hsp.1).choose) = (List.get_of_mem hsp.1).choose := Fin.ext rfl
    rw [hidx, show (parts_at (w.right cj.1)).get (List.get_of_mem hsp.1).choose = _ from (List.get_of_mem hsp.1).choose_spec]
    exact hsp.2.2.2 ω'
  have hactB_uniq : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) c j j',
      (∀ ω', ω' ∈ (parts_at (w.right c)).get (Fin.cast (hd_eq (w.right c)).symm j') ↔
        ∃ ω₀ ∈ (parts_at c).get (Fin.cast (hd_eq c).symm j),
          ω' = ω₀.trans (w.left (w.right c)).toEmbedding) → (actB w (c, j)).2 = j' := fun w hw c j j' h => by
    by_contra hne
    have hsp := hactB_spec w hw (c, j)
    obtain ⟨ω₀, hω₀⟩ := List.exists_mem_of_ne_nil _ ((hsys c).1 _ (List.get_mem _ _))
    exact (hsys (w.right c)).2.2.2.1 _ _ (Fin.cast_injective _ |>.ne hne) _
      (by simpa [hsp.1] using (hsp.2 _).2 ⟨ω₀, hω₀, rfl⟩) ((h _).2 ⟨ω₀, hω₀, rfl⟩)
  let T_all := (List.finRange cand.l).flatMap fun c =>
    (List.finRange cand.m).flatMap fun x =>
      (List.finRange d).flatMap fun j₁ => (List.finRange d).map fun j₂ => (c, x, j₁, j₂)
  have hT_nd : T_all.Nodup :=
    (f1_trip_wr_stable hle O_glob hO_nd blk parts_at rfl hd_eq hsys actB hactB_spec hactB_uniq st.tower.c₀ lam₀ c₁ 0).1
  unfold firstSomeOrbitsFilterP at htrip; rw [Prog.run_bind] at htrip
  cases hresT : (firstSomeLabResP f a T_all.length _ _ _).run O with
  | none => rw [hresT] at htrip; cases htrip
  | some tT =>
  rcases tT with ⟨lamT, RT, bT⟩
  rw [hresT] at htrip; simp only [Prog.run_bind, run_stepsLinP, Prog.run_pure', Option.some.injEq] at htrip
  subst htrip
  have hglobT := firstSomeLabResP_sound hO hg (fun lam _ =>
    ((f1_trip_wr_stable hle O_glob hO_nd blk parts_at rfl hd_eq hsys actB hactB_spec hactB_uniq st.tower.c₀ lam₀ c₁ lam).2).choose_spec.1) hresT
  obtain ⟨actT, -, heqT, hactT_iff⟩ :=
    (f1_trip_wr_stable hle O_glob hO_nd blk parts_at rfl hd_eq hsys actB hactB_spec hactB_uniq st.tower.c₀ lam₀ c₁ lamT).2
  have hspecT := resFactorOrbitsP_spec hO (fun idx => f1TripSLP cand st.tower.c₀ lam₀ c₁ parts_at d lamT hd_eq (T_all.get idx))
    actT heqT hglobT.2.1 hglobT.2.2.1 hglobT.2.2.2
  obtain ⟨BT, hBT, hO1_map⟩ := mem_filterFinOrbs_all hO1_mem
  have hO1_iff : ∀ q₁ ∈ O₁, ∀ q₂, q₂ ∈ O₁ ↔ ∃ w : Wr cand.m cand.l, cand.wrToPerm w ∈ GalLab f ℓ ∧
      (w.right q₁.1, w.left (w.right q₁.1) q₁.2.1, (actB w (q₁.1, q₁.2.2.1)).2, (actB w (q₁.1, q₁.2.2.2)).2) = q₂ := by
    intro q₁ hq1 q₂
    rw [hO1_map, List.mem_map] at hq1 ⊢
    obtain ⟨i, hi, rfl⟩ := hq1
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (show q₂ ∈ T_all from
      List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_flatMap.2 ⟨_, List.mem_finRange _,
        List.mem_flatMap.2 ⟨_, List.mem_finRange _, List.mem_map.2 ⟨_, List.mem_finRange _, rfl⟩⟩⟩⟩)
    exact ⟨fun ⟨j', hj', he⟩ => (hactT_iff i ⟨j, hj⟩).1 ((hspecT.2.2 BT hBT i hi ⟨j, hj⟩).1
      ((hT_nd.get_inj_iff.1 he) ▸ hj')),
      fun hw => ⟨⟨j, hj⟩, (hspecT.2.2 BT hBT i hi ⟨j, hj⟩).2 ((hactT_iff i ⟨j, hj⟩).2 hw), rfl⟩⟩
  have hcard_p : (p.1 * p.2).factorial = cand.m * (p.1.factorial ^ p.2 * p.2.factorial) := by
    have := hpar.2.2.2; rw [hpar.2.2.1]; exact this
  have hchk_all : (∀ c x, isEquivPartitionAB (fun j₁ j₂ : Fin (p.1 * p.2) =>
      (j₁ == j₂) || decide ((c, x, Fin.cast hpar.2.2.1 j₁, Fin.cast hpar.2.2.1 j₂) ∈ O₁)) p.1 p.2 = true) ∧
      (∀ c, ((List.finRange cand.m).map fun x => canonClasses (fun j₁ j₂ : Fin (p.1 * p.2) =>
      (j₁ == j₂) || decide ((c, x, Fin.cast hpar.2.2.1 j₁, Fin.cast hpar.2.2.1 j₂) ∈ O₁))).Nodup) := by
    have hc := List.all_eq_true.1 hchk
    exact ⟨fun c x => by
      have h := hc c (List.mem_finRange c)
      rw [Bool.and_eq_true, List.all_eq_true] at h
      exact h.1 x (List.mem_finRange x),
      fun c => by
      have h := hc c (List.mem_finRange c)
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      exact h.2⟩
  let rel : Fin cand.l → Fin cand.m → Fin (p.1 * p.2) → Fin (p.1 * p.2) → Bool := fun c x j₁ j₂ =>
    (j₁ == j₂) || decide ((c, x, Fin.cast hpar.2.2.1 j₁, Fin.cast hpar.2.2.1 j₂) ∈ O₁)
  let permOfWrSlice : ∀ (w : Wr cand.m cand.l), cand.wrToPerm w ∈ GalLab f ℓ → Fin cand.l → Perm (Fin (p.1 * p.2)) :=
    fun w hw c =>
      let fD : Fin d → Fin d := fun j => (actB w (c, j)).2
      have hinjD : Function.Injective fD := fun j₁ j₂ heq => by
        by_contra hne
        have h1 := hactB_spec w hw (c, j₁)
        have h2 := hactB_spec w hw (c, j₂)
        obtain ⟨ω₁, hω1⟩ := List.exists_mem_of_ne_nil _ ((hsys c).1 _ (List.get_mem _ _))
        have h1' := (h1.2 (ω₁.trans (w.left (w.right c)).toEmbedding)).2 ⟨ω₁, hω1, rfl⟩
        have h2' : ω₁.trans (w.left (w.right c)).toEmbedding ∈
            (parts_at (w.right c)).get (Fin.cast (hd_eq _).symm (actB w (c, j₂)).2) := by
          rw [← h1.1, show (actB w (c, j₂)).2 = (actB w (c, j₁)).2 from heq.symm]
          exact h1'
        obtain ⟨ω₂, hω2, hωeq⟩ := (h2.2 _).1 (by simpa [h2.1] using h2')
        have heq_ω : ω₁ = ω₂ := DFunLike.ext _ _ fun t => (w.left (w.right c)).injective
          (congrFun (congrArg DFunLike.coe hωeq) t)
        subst heq_ω
        exact (hsys c).2.2.2.1 _ _ (Fin.cast_injective _ |>.ne hne) ω₁ hω1 hω2
      let σd : Perm (Fin d) := Equiv.ofBijective fD ((Fintype.bijective_iff_injective_and_card fD).2 ⟨hinjD, rfl⟩)
      (finCongr hpar.2.2.1).trans (σd.trans (finCongr hpar.2.2.1).symm)
  have hperm_eval : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) c u,
      Fin.cast hpar.2.2.1 (permOfWrSlice w hw c u) = (actB w (c, Fin.cast hpar.2.2.1 u)).2 := fun _ _ _ _ => rfl
  have hequiv_eval : ∀ w (hw : cand.wrToPerm w ∈ GalLab f ℓ) c x u v,
      rel (w.right c) (w.left (w.right c) x) (permOfWrSlice w hw c u) (permOfWrSlice w hw c v) = rel c x u v := by
    intro w hw c x u v
    refine Bool.eq_iff_iff.2 ?_
    by_cases huv : u = v
    · subst huv; simp [rel]
    · have hσuv : permOfWrSlice w hw c u ≠ permOfWrSlice w hw c v :=
        fun h => huv ((permOfWrSlice w hw c).injective h)
      simp only [rel, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, huv, hσuv, false_or]
      constructor
      · intro hmem
        have hw' : cand.wrToPerm w⁻¹ ∈ GalLab f ℓ := by rw [map_inv]; exact (GalLab f ℓ).inv_mem hw
        have hback_idx : ∀ z : Fin (p.1 * p.2),
            (actB w⁻¹ (w.right c, Fin.cast hpar.2.2.1 (permOfWrSlice w hw c z))).2 =
              Fin.cast hpar.2.2.1 z := fun z => by
          refine hactB_uniq w⁻¹ hw' (w.right c) (Fin.cast hpar.2.2.1 (permOfWrSlice w hw c z))
            (Fin.cast hpar.2.2.1 z) fun ω' => ?_
          rw [hperm_eval w hw c z]
          have hsp := hactB_spec w hw (c, Fin.cast hpar.2.2.1 z)
          have h_inv_c : w.right⁻¹ (w.right c) = c := Equiv.symm_apply_apply w.right c
          have hcast_part : ∀ {c₁ c₂ : Fin cand.l} (hc : c₁ = c₂) (ω : Fin 3 ↪ Fin cand.m)
              (j : Fin d), ω ∈ (parts_at c₁).get (Fin.cast (hd_eq c₁).symm j) →
              ω ∈ (parts_at c₂).get (Fin.cast (hd_eq c₂).symm j) := by
            rintro c₁ _ rfl ω j h; exact h
          simp only [Wr.inv_right', Wr.inv_left_apply]
          constructor
          · intro hω'
            have hω'' := hcast_part h_inv_c ω' (Fin.cast hpar.2.2.1 z) hω'
            have hω0 := (hsp.2 (ω'.trans (w.left (w.right c)).toEmbedding)).2 ⟨ω', hω'', rfl⟩
            exact ⟨_, hsp.1 ▸ hω0, by ext k; simp⟩
          · rintro ⟨ω₀, hω0, rfl⟩
            obtain ⟨ω₁, hω1, hωeq⟩ := (hsp.2 ω₀).1 (by simpa [hsp.1] using hω0)
            have heq : ω₀.trans (w.left (w.right c))⁻¹.toEmbedding = ω₁ := by
              rw [hωeq]; ext k; simp
            rw [show w.right (w.right⁻¹ (w.right c)) = w.right c from congrArg w.right h_inv_c, heq]
            exact hcast_part h_inv_c.symm ω₁ (Fin.cast hpar.2.2.1 z) hω1
        refine (hO1_iff _ hmem (c, x, Fin.cast hpar.2.2.1 u, Fin.cast hpar.2.2.1 v)).2 ⟨w⁻¹, hw', ?_⟩
        refine Prod.ext (by simp [Wr.inv_right']) (Prod.ext (by simp [Wr.inv_left_apply])
          (Prod.ext (hback_idx u) (hback_idx v)))
      · intro hmem
        exact (hO1_iff _ hmem _).2 ⟨w, hw, Prod.ext rfl (Prod.ext rfl
          (Prod.ext (hperm_eval w hw c u).symm (hperm_eval w hw c v).symm))⟩
  let e₀ := f1RelToEquiv hpar.1 hpar.2.1 hcard_p (rel c₀) (hchk_all.1 c₀) (hchk_all.2 c₀)
  have he₀_hom : ∀ (w : Wr cand.m cand.l) (hw : cand.wrToPerm w ∈ GalLab f ℓ) (hwc : w.right c₀ = c₀),
      permCongrHom e₀ (w.left c₀) = partActHom p.1 p.2 (p.1 * p.2) (permOfWrSlice w hw c₀) := by
    intro w hw hwc
    refine Equiv.ext fun P => ?_
    obtain ⟨x, rfl⟩ := e₀.surjective P
    apply equivar_same_of_rel (by omega : 1 ≤ p.1)
    intro j₁ j₂
    have hf1 : ∀ (y : Fin cand.m) (u v : Fin (p.1 * p.2)),
        (∃ B ∈ (e₀ y).1, u ∈ B ∧ v ∈ B) ↔ rel c₀ y u v = true := fun y u v =>
      f1RelToEquiv_rel_iff hpar.1 hpar.2.1 hcard_p (rel c₀) (hchk_all.1 c₀) (hchk_all.2 c₀) y u v
    change (∃ B ∈ (e₀ (w.left c₀ (e₀.symm (e₀ x)))).1, j₁ ∈ B ∧ j₂ ∈ B) ↔
      ∃ B ∈ (partAct (permOfWrSlice w hw c₀) (e₀ x)).1, j₁ ∈ B ∧ j₂ ∈ B
    rw [e₀.symm_apply_apply]
    rw [hf1 (w.left c₀ x) j₁ j₂]
    simp_rw [partAct_swap_mem_iff]
    constructor
    · intro hrel
      have hw' : ∀ y u v, rel c₀ (w.left c₀ y) (permOfWrSlice w hw c₀ u) (permOfWrSlice w hw c₀ v) = rel c₀ y u v :=
        fun y u v => by simpa [hwc] using hequiv_eval w hw c₀ y u v
      let u' := (permOfWrSlice w hw c₀)⁻¹ j₁
      let v' := (permOfWrSlice w hw c₀)⁻¹ j₂
      have hu : rel c₀ x u' v' = true := by
        rw [← hw' x u' v']
        simpa [u', v'] using hrel
      obtain ⟨B, hB, hj1, hj2⟩ := (hf1 x u' v').2 hu
      refine ⟨B.map (permOfWrSlice w hw c₀).toEmbedding, ⟨B, hB, rfl⟩,
        Finset.mem_map.2 ⟨u', hj1, by simp [u']⟩, Finset.mem_map.2 ⟨v', hj2, by simp [v']⟩⟩
    · rintro ⟨_, ⟨B, hB, rfl⟩, hj1, hj2⟩
      obtain ⟨u', hu', hu'eq⟩ := Finset.mem_map.1 hj1
      obtain ⟨v', hv', hv'eq⟩ := Finset.mem_map.1 hj2
      have hu : rel c₀ x u' v' = true := (hf1 x u' v').1 ⟨B, hB, hu', hv'⟩
      have hrel := hequiv_eval w hw c₀ x u' v'
      rw [hwc] at hrel
      change permOfWrSlice w hw c₀ u' = j₁ at hu'eq
      change permOfWrSlice w hw c₀ v' = j₂ at hv'eq
      rw [← hu'eq, ← hv'eq, hrel]; exact hu
  refine ⟨hcard_p, hchk_all.1, hchk_all.2, fun w hw c => ⟨permOfWrSlice w hw c, hequiv_eval w hw c⟩, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    obtain ⟨w, hw, hwc, rfl⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ h).1 hh
    exact ⟨permOfWrSlice w hw c₀, (he₀_hom w hw hwc).symm⟩
  · refine ⟨fun j₁ j₂ => ?_⟩
    let i₁ : Fin (parts_at c₀).length := Fin.cast (hd_eq c₀).symm (Fin.cast hpar.2.2.1 j₁)
    let i₂ : Fin (parts_at c₀).length := Fin.cast (hd_eq c₀).symm (Fin.cast hpar.2.2.1 j₂)
    obtain ⟨ω₁, hω1⟩ := List.exists_mem_of_ne_nil _ ((hsys c₀).1 _ (List.get_mem _ i₁))
    obtain ⟨ω₂, hω2⟩ := List.exists_mem_of_ne_nil _ ((hsys c₀).1 _ (List.get_mem _ i₂))
    obtain ⟨h, hh, hω12⟩ := hO_trans ω₁ ((hsys c₀).2.2.1 _ (List.get_mem _ i₁) _ hω1)
      ω₂ ((hsys c₀).2.2.1 _ (List.get_mem _ i₂) _ hω2)
    obtain ⟨w, hw, hwc, rfl⟩ := (f1_mem_coordCompGroup cand (GalLab f ℓ) c₀ h).1 hh
    have hσ_mem : permOfWrSlice w hw c₀ ∈
        ((CartProdCore.coordCompGroup cand (GalLab f ℓ) c₀).map (permCongrHom e₀).toMonoidHom).comap
          (partActHom p.1 p.2 (p.1 * p.2)) := by
      rw [Subgroup.mem_comap, ← he₀_hom w hw hwc]
      exact Subgroup.mem_map.2 ⟨w.left c₀, hh, rfl⟩
    refine ⟨⟨permOfWrSlice w hw c₀, hσ_mem⟩, ?_⟩
    have h1 : (actB w (c₀, Fin.cast hpar.2.2.1 j₁)).1 = c₀ :=
      (hactB_spec w hw (c₀, Fin.cast hpar.2.2.1 j₁)).1.trans hwc
    have hmem2 : ω₂ ∈ (parts_at c₀).get
        (Fin.cast (hd_eq c₀).symm (actB w (c₀, Fin.cast hpar.2.2.1 j₁)).2) := by
      have h' := ((hactB_spec w hw (c₀, Fin.cast hpar.2.2.1 j₁)).2 ω₂).2 ⟨ω₁, hω1, by rw [hwc, hω12]⟩
      revert h'
      rw [h1]
      exact id
    by_contra hne
    have hne' : Fin.cast hpar.2.2.1 (permOfWrSlice w hw c₀ j₁) ≠ Fin.cast hpar.2.2.1 j₂ :=
      Fin.cast_injective _ |>.ne hne
    rw [hperm_eval w hw c₀ j₁] at hne'
    exact (hsys c₀).2.2.2.1 _ _ (Fin.cast_injective _ |>.ne hne') ω₂ hmem2 hω2

end SliceEquivar

end GaloisGroups.E2E.Primitive.PhaseB_PA_Cameron_F1

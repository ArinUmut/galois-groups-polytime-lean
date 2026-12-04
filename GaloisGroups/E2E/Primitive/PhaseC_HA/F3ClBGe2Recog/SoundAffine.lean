import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Defs
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.Prog
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldLinAlg
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClBGe2Recog.FieldSound

/-!
# Soundness of Affine Structure and Tensor-Product Factoring

Proves soundness of:
1. `c2BuildBasisFromPerms` (regular elementary abelian translation subgroup `V_sub`);
2. `c2CheckAGL` (`G ≤ AGL_e(p)` and the linear-part homomorphism `π_GL : G →* Perm (Fin e → ZMod p)`);
3. `c2AlignSlicesFQ` + `c2ScaleTensor` (additive equivalence `ι : (Fin e → ZMod p) ≃+ A ⊗_{𝔽_q} B`);
4. `c2CheckWInN1` (`W = π_GL(G)` factors semilinearly as `gA ⊗ gB` with `σ|_{K_q} = σB`).
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial IntermediateField Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Primitive

noncomputable section

/-! ### Section 1: Orbit constancy, translation basis, and `AGL_e(p)` soundness -/

lemma c2OrbConstancy {α : Type*} {orb : List (List α)} (P : α → Bool)
    (hok : ∀ B ∈ orb, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, P t = P hd)
    {B : List α} (hB : B ∈ orb) {t0 t1 : α} (ht0 : t0 ∈ B) (ht1 : t1 ∈ B) (hp0 : P t0 = true) :
    P t1 = true := by
  obtain ⟨hd, tl, hBeq⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem ht0)
  have h0 : P t0 = P hd := hok B hB hd tl hBeq t0 ht0
  have h1 : P t1 = P hd := hok B hB hd tl hBeq t1 ht1
  rw [h1, ← h0, hp0]

lemma c2BuildBasisFromPerms_sound {n p e : ℕ} (hp : 2 ≤ p) (hn : n = p ^ e) (src0 : Fin n)
    {cands transGens : List (Perm (Fin n))}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hres : c2BuildBasisFromPerms n p e hp hn src0 cands = some (transGens, vecIdx, idxVec)) :
    transGens.length = e ∧
    (∀ x, idxVec (vecIdx x) = x) ∧
    (∀ v, vecIdx (idxVec v) = v) ∧
    idxVec 0 = src0 ∧ vecIdx src0 = 0 ∧
    (∀ i : Fin e, ∀ x, vecIdx ((transGens.getD i.1 1) x) = vecIdx x + Pi.single i 1) ∧
    (∀ t ∈ transGens, ∀ x, vecIdx (t x) = vecIdx x + vecIdx (t src0)) ∧
    (let V_sub := Subgroup.closure (transGens.toFinset : Set (Perm (Fin n)))
     (∀ π : Perm (Fin n), π ∈ V_sub ↔ ∃ v : Fin e → ZMod p, ∀ x, vecIdx (π x) = vecIdx x + v) ∧
     Nat.card V_sub = n) := by
  classical
  haveI : NeZero p := ⟨by omega⟩
  unfold c2BuildBasisFromPerms at hres
  dsimp only at hres
  split_ifs at hres with hlen hinv hall
  rcases Prod.mk.inj (Option.some.inj hres) with ⟨htr, hvi_eq⟩
  rcases Prod.mk.inj hvi_eq with ⟨hvec_eq, hidx_eq⟩
  rw [htr] at hvec_eq hidx_eq hlen hall
  have hie := congrFun hidx_eq
  simp only [hie] at hvec_eq hall
  have hve := congrFun hvec_eq
  simp only [hve] at hall
  have hlen' : transGens.length = e := beq_iff_eq.1 hlen
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at hall
  rcases hall with ⟨⟨⟨hbij1, hbij2⟩, ⟨hzeroIdx, hzeroVec⟩⟩, hadd⟩
  have hiv : ∀ v : Fin e → ZMod p, vecIdx (idxVec v) = v := fun v => by
    let idx := zvecEquivFin p e hp v
    have h := hbij2 idx
    have hv : (zvecEquivFin p e hp).symm idx = v := Equiv.symm_apply_apply _ v
    rw [hv] at h
    exact _root_.funext h
  have hzero0 : vecIdx src0 = 0 := _root_.funext hzeroVec
  have hadd' : ∀ (i : Fin e) (x : Fin n),
      vecIdx ((transGens.getD i.1 1) x) = vecIdx x + Pi.single i 1 := fun i x => by
    funext j
    have h := hadd i x j
    by_cases hji : j = i
    · subst hji; simpa [Pi.single_eq_same] using h
    · simpa [Pi.single_eq_of_ne hji, hji] using h
  have hmem_add : ∀ t ∈ transGens, ∀ x, vecIdx (t x) = vecIdx x + vecIdx (t src0) := by
    intro t ht x
    obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.1 ht
    let fi : Fin e := ⟨i, hlen' ▸ hi_lt⟩
    have hget : transGens.getD fi.1 1 = transGens[i]'hi_lt := List.getD_eq_getElem _ _ hi_lt
    have h1 := hadd' fi x
    have h0 := hadd' fi src0
    rw [hget] at h1 h0
    rw [hzero0, zero_add] at h0
    rw [h1, h0]
  let φ : Fin n ≃ (Fin e → ZMod p) := ⟨vecIdx, idxVec, hbij1, hiv⟩
  let transOf : (Fin e → ZMod p) → Perm (Fin n) := fun v => φ.symm.permCongr (Equiv.addRight v)
  have htransOf_apply : ∀ v x, vecIdx (transOf v x) = vecIdx x + v := fun v x => by
    change φ (φ.symm (φ x + v)) = φ x + v
    exact φ.apply_symm_apply _
  have htransOf_eq : ∀ (π : Perm (Fin n)) (v : Fin e → ZMod p),
      (∀ x, vecIdx (π x) = vecIdx x + v) → π = transOf v := fun π v h => by
    ext x
    have h1 : vecIdx (π x) = vecIdx (transOf v x) := (h x).trans (htransOf_apply v x).symm
    have h2 := congrArg idxVec h1
    exact congrArg Fin.val (by simpa [hbij1] using h2)
  have htransOf_add : ∀ u v, transOf u * transOf v = transOf (u + v) := fun u v =>
    htransOf_eq _ (u + v) fun x => by
      rw [Perm.mul_apply, htransOf_apply, htransOf_apply, add_assoc, add_comm v u]
  have htransOf_zero : transOf 0 = 1 :=
    (htransOf_eq 1 0 fun x => by simp).symm
  have htransOf_neg : ∀ v, (transOf v)⁻¹ = transOf (-v) := fun v =>
    inv_eq_of_mul_eq_one_right (by rw [htransOf_add, add_neg_cancel, htransOf_zero])
  have htransOf_inj : Function.Injective transOf := fun u v h => by
    have h0 := congrArg (fun π : Perm (Fin n) => vecIdx (π src0)) h
    simpa [htransOf_apply, hzero0] using h0
  let V_sub := Subgroup.closure (transGens.toFinset : Set (Perm (Fin n)))
  have hV_iff : ∀ π : Perm (Fin n), π ∈ V_sub ↔ ∃ v : Fin e → ZMod p, ∀ x, vecIdx (π x) = vecIdx x + v := by
    intro π
    constructor
    · intro hπ
      refine Subgroup.closure_induction (p := fun g _ => ∃ v, ∀ x, vecIdx (g x) = vecIdx x + v)
        (fun g hg => ?_) ⟨0, fun x => by simp⟩
        (fun g₁ g₂ _ _ ⟨v₁, h₁⟩ ⟨v₂, h₂⟩ => ⟨v₁ + v₂, fun x => by
          rw [Perm.mul_apply, h₁, h₂, add_assoc, add_comm v₂ v₁]⟩)
        (fun g _ ⟨v, hv⟩ => ⟨-v, fun x => by
          have := hv (g⁻¹ x)
          rw [show g (g⁻¹ x) = x from g.apply_symm_apply x] at this
          rw [this, add_neg_cancel_right]⟩) hπ
      have hg' : g ∈ transGens := List.mem_toFinset.1 hg
      exact ⟨vecIdx (g src0), hmem_add g hg'⟩
    · rintro ⟨v, hv⟩
      rw [htransOf_eq π v hv]
      have hgen : ∀ i : Fin e, transOf (Pi.single i 1) ∈ V_sub := fun i => by
        have hi_lt : i.1 < transGens.length := hlen'.symm ▸ i.2
        have heq : transOf (Pi.single i 1) = transGens.getD i.1 1 :=
          (htransOf_eq _ _ (hadd' i)).symm
        rw [heq, List.getD_eq_getElem _ _ hi_lt]
        exact Subgroup.subset_closure (List.mem_toFinset.2 (List.getElem_mem hi_lt))
      have hsingle : ∀ (i : Fin e) (c : ZMod p), transOf (Pi.single i c) ∈ V_sub := fun i c => by
        have hpow : ∀ k : ℕ, transOf (Pi.single i (k : ZMod p)) = (transOf (Pi.single i 1)) ^ k := by
          intro k; induction k with
          | zero => simp [htransOf_zero]
          | succ k ih =>
            rw [Nat.cast_succ, Pi.single_add, ← htransOf_add, ih, pow_succ]
        have hc : (c.val : ZMod p) = c := ZMod.natCast_zmod_val c
        rw [← hc, hpow c.val]
        exact V_sub.pow_mem (hgen i) c.val
      have hfinset : ∀ s : Finset (Fin e), transOf (∑ i ∈ s, Pi.single i (v i)) ∈ V_sub := fun s => by
        induction s using Finset.induction_on with
        | empty => simpa [htransOf_zero] using V_sub.one_mem
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, ← htransOf_add]
          exact V_sub.mul_mem (hsingle a (v a)) ih
      have hvsum : ∑ i : Fin e, Pi.single i (v i) = v := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [← hvsum]; exact hfinset Finset.univ
  have hcard : Nat.card V_sub = n := by
    let eV : (Fin e → ZMod p) ≃ V_sub :=
      Equiv.ofBijective (fun v => ⟨transOf v, (hV_iff _).2 ⟨v, htransOf_apply v⟩⟩)
        ⟨fun u v h => htransOf_inj (congrArg Subtype.val h),
         fun ⟨π, hπ⟩ => by
           obtain ⟨v, hv⟩ := (hV_iff π).1 hπ
           exact ⟨v, Subtype.ext (htransOf_eq π v hv).symm⟩⟩
    rw [← Nat.card_congr eV, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, hn]
  exact ⟨hlen', hbij1, hiv, hzeroIdx, hzero0, hadd', hmem_add, hV_iff, hcard⟩

lemma c2CheckAGL_sound {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} (hg : GoodInput f a ℓ)
    {p e : ℕ} [hp : Fact p.Prime] (_hn : f.natDegree = p ^ e)
    (vecIdx : Fin f.natDegree → Fin e → ZMod p) (idxVec : (Fin e → ZMod p) → Fin f.natDegree)
    (_hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {orb3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    (horb3 : orb3 = (tupleOrbBoundedP f a 3 (by decide)).run O)
    {orb4? : Option (List (List (Fin 4 ↪ Fin f.natDegree)))}
    (horb4 : p = 2 → orb4? = some ((tupleOrbBoundedP f a 4 (by decide)).run O))
    (hok : c2CheckAGL f.natDegree p e vecIdx orb3 orb4? = true) :
    ∀ g ∈ GalLab f ℓ, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)) := by
  have hinj : Function.Injective idxVec := fun u v h => by simpa [hiv] using congrArg vecIdx h
  let φg (g : Perm (Fin f.natDegree)) (w : Fin e → ZMod p) : Fin e → ZMod p := vecIdx (g (idxVec w))
  rcases hp.out.eq_two_or_odd' with hp2 | hodd
  · subst hp2
    have hquad4 : ∀ w0 w1 w2 w3 : Fin e → ZMod 2,
        w0 ≠ w1 → w0 ≠ w2 → w0 ≠ w3 → w1 ≠ w2 → w1 ≠ w3 → w2 ≠ w3 →
        w0 + w1 + w2 + w3 = 0 → ∀ g ∈ GalLab f ℓ, φg g w0 + φg g w1 + φg g w2 + φg g w3 = 0 := by
      intro w0 w1 w2 w3 h01 h02 h03 h12 h13 h23 hsum g hg'
      obtain ⟨_, horb⟩ := tupleOrbBoundedP_spec hO hg 4 (by decide)
      cases h4 : orb4? with
      | none => exact absurd (horb4 rfl) (by simp [h4])
      | some orb4 =>
        have horb4_eq : orb4 = (tupleOrbBoundedP f a 4 (by decide)).run O :=
          Option.some.inj (h4.symm.trans (horb4 rfl))
        rw [← horb4_eq] at horb
        let P4 : (Fin 4 ↪ Fin f.natDegree) → Bool := fun t => (List.finRange e).all fun i =>
          vecIdx (t 0) i + vecIdx (t 1) i + vecIdx (t 2) i + vecIdx (t 3) i == 0
        have hok4 : ∀ B ∈ orb4, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, P4 t = P4 hd := by
          have hok' := h4 ▸ hok; unfold c2CheckAGL at hok'; simp only [show ¬ (3 ≤ 2) by decide, ↓reduceIte] at hok'
          intro B hB hd tl hBeq t ht
          have h1 := List.all_eq_true.1 hok' B hB; rw [hBeq] at h1
          exact beq_iff_eq.1 (List.all_eq_true.1 h1 t (hBeq ▸ ht))
        let f4 : Fin 4 → Fin f.natDegree := ![idxVec w0, idxVec w1, idxVec w2, idxVec w3]
        have hf4 : Function.Injective f4 := fun i j hij => by
          fin_cases i <;> fin_cases j <;>
            simp only [f4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hij
          all_goals first | rfl | exact absurd (hinj hij) (by assumption) | exact absurd (hinj hij).symm (by assumption)
        let t0 : Fin 4 ↪ Fin f.natDegree := ⟨f4, hf4⟩
        obtain ⟨B, hB, ht0, ht1⟩ := (horb t0 (t0.trans g.toEmbedding)).2 ⟨g, hg', rfl⟩
        have ht1' := c2OrbConstancy P4 hok4 hB ht0 ht1
          (List.all_eq_true.2 fun i _ => by simpa [t0, f4, hiv] using congrFun hsum i)
        funext i; simpa [P4, φg, t0, f4] using List.all_eq_true.1 ht1' i (List.mem_finRange i)
    intro g hg' u v
    by_cases hu0 : u = 0
    · subst hu0; simp
    by_cases hv0 : v = 0
    · subst hv0; simp
    by_cases huv : u = v
    · subst huv; funext i
      have h2u : u + u = 0 := funext fun j => CharTwo.add_self_eq_zero (u j)
      change φg g (u + u) i = φg g u i + φg g u i - φg g 0 i
      rw [h2u, sub_eq_add_neg, CharTwo.neg_eq, CharTwo.add_self_eq_zero, zero_add]
    · have h0uv : (0 : Fin e → ZMod 2) ≠ u + v := fun h => huv (funext fun i => by
        have h1 := congrArg (u i + ·) (congrFun h i)
        simp only [Pi.zero_apply, Pi.add_apply, add_zero] at h1
        rwa [← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h1)
      have huuv : u ≠ u + v := fun h => hv0 (funext fun i => by
        have h1 := congrArg (u i + ·) (congrFun h i)
        simp only [Pi.add_apply] at h1
        rw [CharTwo.add_self_eq_zero, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h1
        exact h1.symm)
      have hvuv : v ≠ u + v := fun h => hu0 (funext fun i => by
        have h1 := congrArg (· + v i) (congrFun h i)
        simp only [Pi.add_apply] at h1
        rw [CharTwo.add_self_eq_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
        exact h1.symm)
      have hsum : (0 : Fin e → ZMod 2) + u + v + (u + v) = 0 := funext fun i => by
        simpa [add_assoc] using CharTwo.add_self_eq_zero (u i + v i)
      have hq := hquad4 0 u v (u + v) (Ne.symm hu0) (Ne.symm hv0) h0uv huv huuv hvuv hsum g hg'
      funext i; have hi := congrFun hq i; have hz := CharTwo.add_self_eq_zero (φg g (u + v) i)
      change φg g 0 i + φg g u i + φg g v i + φg g (u + v) i = 0 at hi
      change φg g (u + v) i = φg g u i + φg g v i - φg g 0 i
      rw [sub_eq_add_neg, CharTwo.neg_eq]; linear_combination hz - hi
  · have hp3 : 3 ≤ p := by have := hp.out.two_le; rcases hodd with ⟨k, hk⟩; omega
    have h2ne : (2 : ZMod p) ≠ 0 := fun h2 => by
      have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).1 h2); omega
    have hmid3 : ∀ x y z : Fin e → ZMod p, x ≠ y → y ≠ z → x ≠ z → x + z = (2 : ZMod p) • y →
        ∀ g ∈ GalLab f ℓ, φg g x + φg g z = (2 : ZMod p) • φg g y := by
      intro x y z hxy hyz hxz hmid g hg'
      obtain ⟨_, horb⟩ := tupleOrbBoundedP_spec hO hg 3 (by decide)
      rw [← horb3] at horb
      let P3 : (Fin 3 ↪ Fin f.natDegree) → Bool := fun t => (List.finRange e).all fun i =>
        vecIdx (t 0) i + vecIdx (t 1) i == (2 : ZMod p) * vecIdx (t 2) i
      have hok3 : ∀ B ∈ orb3, ∀ hd tl, B = hd :: tl → ∀ t ∈ B, P3 t = P3 hd := by
        unfold c2CheckAGL at hok; simp only [hp3, ↓reduceIte] at hok
        intro B hB hd tl hBeq t ht
        have h1 := List.all_eq_true.1 hok B hB; rw [hBeq] at h1
        exact beq_iff_eq.1 (List.all_eq_true.1 h1 t (hBeq ▸ ht))
      let f3 : Fin 3 → Fin f.natDegree := ![idxVec x, idxVec z, idxVec y]
      have hf3 : Function.Injective f3 := fun i j hij => by
        fin_cases i <;> fin_cases j <;>
          simp only [f3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hij
        all_goals first | rfl | exact absurd (hinj hij) (by assumption) | exact absurd (hinj hij).symm (by assumption)
      let t0 : Fin 3 ↪ Fin f.natDegree := ⟨f3, hf3⟩
      obtain ⟨B, hB, ht0, ht1⟩ := (horb t0 (t0.trans g.toEmbedding)).2 ⟨g, hg', rfl⟩
      have ht1' := c2OrbConstancy P3 hok3 hB ht0 ht1
        (List.all_eq_true.2 fun i _ => by simpa [t0, f3, hiv, two_smul, two_mul] using congrFun hmid i)
      funext i; simpa [P3, φg, t0, f3, two_smul, two_mul] using List.all_eq_true.1 ht1' i (List.mem_finRange i)
    intro g hg' u v
    by_cases hu0 : u = 0
    · subst hu0; simp
    by_cases hv0 : v = 0
    · subst hv0; simp
    let inv2 : ZMod p := (2 : ZMod p)⁻¹
    have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
    by_cases huv0 : u + v = 0
    · have hv_eq : v = -u := eq_neg_of_add_eq_zero_right huv0; subst hv_eq
      have hnu_ne : -u ≠ u := fun h => hu0 (by
        have h2u : (2 : ZMod p) • u = 0 := by
          rw [two_smul]
          exact (congrArg (u + ·) h.symm).trans (add_neg_cancel u)
        have hmul := congrArg (inv2 • ·) h2u
        rwa [smul_zero, smul_smul, mul_comm, h2inv, one_smul] at hmul)
      have hm := hmid3 (-u) 0 u (neg_ne_zero.2 hu0) (Ne.symm hu0) hnu_ne (by simp) g hg'
      funext i; have hi := congrFun hm i
      change φg g (-u) i + φg g u i = (2 : ZMod p) * φg g 0 i at hi
      change φg g (u + -u) i = φg g u i + φg g (-u) i - φg g 0 i
      rw [add_neg_cancel]; linear_combination -hi
    · let m : Fin e → ZMod p := inv2 • (u + v)
      have h2m : (2 : ZMod p) • m = u + v := by simp only [m, smul_smul, h2inv, one_smul]
      have hm0 : m ≠ 0 := fun h => huv0 (by rw [← h2m, h, smul_zero])
      have hmuv : m ≠ u + v := fun h => huv0 (by
        have h1 : (2 : ZMod p) • m = m + m := two_smul (ZMod p) m
        rw [h2m, h] at h1; exact (add_eq_left.1 h1.symm))
      have hm_top := hmid3 0 m (u + v) (Ne.symm hm0) hmuv (Ne.symm huv0) (by simpa using h2m.symm) g hg'
      by_cases huv : u = v
      · subst huv
        have hmu : m = u := funext fun i => mul_left_cancel₀ h2ne (by simpa [two_mul] using congrFun h2m i)
        funext i; have hi := congrFun hm_top i
        change φg g 0 i + φg g (u + u) i = (2 : ZMod p) * φg g m i at hi; rw [hmu] at hi
        change φg g (u + u) i = φg g u i + φg g u i - φg g 0 i; linear_combination hi
      · have hmu : u ≠ m := fun h => huv (add_left_cancel (a := u) (by simpa [← h, two_smul] using h2m))
        have hmv : m ≠ v := fun h => huv (add_right_cancel (b := v) (by simpa [h, two_smul] using h2m)).symm
        have hm_bot := hmid3 u m v hmu hmv huv h2m.symm g hg'
        funext i; have h1 := congrFun hm_top i; have h2 := congrFun hm_bot i
        change φg g 0 i + φg g (u + v) i = (2 : ZMod p) * φg g m i at h1
        change φg g u i + φg g v i = (2 : ZMod p) * φg g m i at h2
        change φg g (u + v) i = φg g u i + φg g v i - φg g 0 i; linear_combination h1 - h2

/-- Linear part homomorphism `π_GL : G →* Perm (Fin e → ZMod p)` extracted from `G ≤ AGL_e(p)`. -/
def c2LinPartHom {n p e : ℕ} {G : Subgroup (Perm (Fin n))}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ G, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0))) :
    G →* Perm (Fin e → ZMod p) := by
  let linFn : G → (Fin e → ZMod p) → (Fin e → ZMod p) :=
    fun g v => vecIdx (g.1 (idxVec v)) - vecIdx (g.1 (idxVec 0))
  have hlin_add : ∀ (g : G) (u v : Fin e → ZMod p), linFn g (u + v) = linFn g u + linFn g v := by
    intro g u v; simp only [linFn, hAGL g.1 g.2 u v]; abel
  have hlin_zero : ∀ g : G, linFn g 0 = 0 := fun g => sub_self _
  have hlin_mul : ∀ (g₁ g₂ : G) (v : Fin e → ZMod p), linFn (g₁ * g₂) v = linFn g₁ (linFn g₂ v) := by
    intro g₁ g₂ v
    have hstep : vecIdx (g₁.1 (g₂.1 (idxVec v))) =
        vecIdx (g₁.1 (idxVec (linFn g₂ v))) + vecIdx (g₁.1 (idxVec (vecIdx (g₂.1 (idxVec 0))))) -
          vecIdx (g₁.1 (idxVec 0)) := by
      have hdecomp : vecIdx (g₂.1 (idxVec v)) = linFn g₂ v + vecIdx (g₂.1 (idxVec 0)) := by
        simp [linFn]
      have h1 := hAGL g₁.1 g₁.2 (linFn g₂ v) (vecIdx (g₂.1 (idxVec 0)))
      rw [← hdecomp, hvi] at h1
      exact h1
    simp only [linFn, Subgroup.coe_mul, Perm.mul_apply]
    rw [hstep, hvi]
    abel
  have hlin_one : ∀ v : Fin e → ZMod p, linFn 1 v = v := fun v => by
    simp [linFn, hiv]
  refine
    { toFun := fun g =>
        { toFun := linFn g
          invFun := linFn g⁻¹
          left_inv := fun v => by rw [← hlin_mul, inv_mul_cancel, hlin_one]
          right_inv := fun v => by rw [← hlin_mul, mul_inv_cancel, hlin_one] }
      map_one' := by ext v i; exact congrFun (hlin_one v) i
      map_mul' := fun g₁ g₂ => by ext v i; exact congrFun (hlin_mul g₁ g₂ v) i }

lemma c2LinPartHom_apply {n p e : ℕ} {G : Subgroup (Perm (Fin n))}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ G, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    (g : G) (v : Fin e → ZMod p) :
    c2LinPartHom hvi hiv hAGL g v = vecIdx (g.1 (idxVec v)) - vecIdx (g.1 (idxVec 0)) := rfl

lemma c2LinPartHom_add {n p e : ℕ} {G : Subgroup (Perm (Fin n))}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ G, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    (g : G) (u v : Fin e → ZMod p) :
    c2LinPartHom hvi hiv hAGL g (u + v) =
      c2LinPartHom hvi hiv hAGL g u + c2LinPartHom hvi hiv hAGL g v := by
  simp only [c2LinPartHom_apply, hAGL g.1 g.2 u v]; abel

lemma c2LinPartHom_diff {n p e : ℕ} {G : Subgroup (Perm (Fin n))}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ G, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    (g : G) (x y : Fin n) :
    c2LinPartHom hvi hiv hAGL g (vecIdx y - vecIdx x) = vecIdx (g.1 y) - vecIdx (g.1 x) := by
  have h1 := c2LinPartHom_add hvi hiv hAGL g (vecIdx y - vecIdx x) (vecIdx x)
  rw [sub_add_cancel] at h1
  have h2 : c2LinPartHom hvi hiv hAGL g (vecIdx y) - c2LinPartHom hvi hiv hAGL g (vecIdx x) =
      vecIdx (g.1 y) - vecIdx (g.1 x) := by
    simp only [c2LinPartHom_apply, hvi]; abel
  rw [← h2, h1]; abel

lemma c2LinPartHom_ker_iff {n p e : ℕ} {G : Subgroup (Perm (Fin n))}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ G, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    (g : G) :
    g ∈ (c2LinPartHom hvi hiv hAGL).ker ↔
      ∃ v : Fin e → ZMod p, ∀ x, vecIdx (g.1 x) = vecIdx x + v := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hg
    refine ⟨vecIdx (g.1 (idxVec 0)), fun x => ?_⟩
    have hx := congrFun (congrArg DFunLike.coe hg) (vecIdx x)
    simp only [c2LinPartHom_apply, Perm.coe_one, id_eq, hvi] at hx
    exact eq_add_of_sub_eq hx
  · rintro ⟨v, hv⟩
    ext u i
    simp only [c2LinPartHom_apply, Perm.coe_one, id_eq, hv, hiv, Pi.add_apply, Pi.sub_apply,
      Pi.zero_apply, zero_add, add_sub_cancel_right]

lemma c2LinPartHom_conj_trans {n p e : ℕ} {G : Subgroup (Perm (Fin n))}
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    (hAGL : ∀ g ∈ G, ∀ u v : Fin e → ZMod p,
      vecIdx (g (idxVec (u + v))) =
        vecIdx (g (idxVec u)) + vecIdx (g (idxVec v)) - vecIdx (g (idxVec 0)))
    (g : G) (t : Perm (Fin n)) (v : Fin e → ZMod p) (ht : ∀ x, vecIdx (t x) = vecIdx x + v) :
    ∀ x, vecIdx ((g.1 * t * g.1⁻¹) x) = vecIdx x + c2LinPartHom hvi hiv hAGL g v := by
  intro x
  have hdiff := c2LinPartHom_diff hvi hiv hAGL g (g.1⁻¹ x) (t (g.1⁻¹ x))
  rw [ht, add_sub_cancel_left] at hdiff
  have hgx : g.1 (g.1⁻¹ x) = x := Equiv.apply_symm_apply g.1 x
  rw [hgx] at hdiff
  simpa only [Perm.mul_apply] using eq_add_of_sub_eq' hdiff.symm

/-! ### Section 2: General semilinearity from line-preservation and tensor-coordinate equivalence -/

/-- Any additive bijection of a `K`-vector space of dimension `≥ 2` that preserves `K`-lines is
`σ`-semilinear for a field automorphism `σ : K ≃+* K`. -/
lemma c2Semilinear_of_linePres {K V : Type*} [Field K] [Finite K] [AddCommGroup V] [Module K V]
    (hdim : 2 ≤ Module.finrank K V) (L : Perm V)
    (hadd : ∀ u v, L (u + v) = L u + L v)
    (hline : ∀ u : V, u ≠ 0 → ∀ c : K, c ≠ 0 → ∃ c' : K, L (c • u) = c' • L u) :
    ∃ σ : K ≃+* K, ∀ (c : K) (u : V), L (c • u) = σ c • L u := by
  classical
  haveI : Module.Finite K V := Module.finite_of_finrank_pos (by omega)
  have hL0 : L 0 = 0 := by
    have h0 := hadd 0 0; rw [add_zero] at h0
    exact (add_left_cancel (a := L 0) (by rw [add_zero]; exact h0)).symm
  have hL_nz : ∀ {u : V}, u ≠ 0 → L u ≠ 0 := fun hu h => hu (L.injective (h.trans hL0.symm))
  have hline_all : ∀ u : V, u ≠ 0 → ∀ c : K, ∃! c' : K, L (c • u) = c' • L u := by
    intro u hu c
    by_cases hc : c = 0
    · refine ⟨0, by simp [hc, hL0], fun c' hc' => ?_⟩
      simp only [hc, zero_smul, hL0] at hc'
      exact (smul_eq_zero.1 hc'.symm).resolve_right (hL_nz hu)
    · obtain ⟨c', hc'⟩ := hline u hu c hc
      refine ⟨c', hc', fun c'' hc'' => ?_⟩
      have hsub : (c'' - c') • L u = 0 := by rw [sub_smul, ← hc'', ← hc', sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right (hL_nz hu))
  -- Pick two `K`-linearly independent vectors `u₀, v₀`
  have hne_pair : ∃ u₀ v₀ : V, u₀ ≠ 0 ∧ v₀ ≠ 0 ∧ ∀ a b : K, a • u₀ + b • v₀ = 0 → a = 0 ∧ b = 0 := by
    let b := Module.finBasis K V
    have h0 : 0 < Module.finrank K V := by omega
    have h1 : 1 < Module.finrank K V := by omega
    refine ⟨b ⟨0, h0⟩, b ⟨1, h1⟩, b.ne_zero _, b.ne_zero _, fun a1 a2 h => ?_⟩
    have hli := linearIndependent_iff'.1 b.linearIndependent ({⟨0, h0⟩, ⟨1, h1⟩} : Finset _)
      (fun i => if i.1 = 0 then a1 else a2)
    have hsum : ∑ i ∈ ({⟨0, h0⟩, ⟨1, h1⟩} : Finset (Fin (Module.finrank K V))),
        (if i.1 = 0 then a1 else a2) • b i = 0 := by
      rw [Finset.sum_pair (by intro heq; have hval := congrArg Fin.val heq; simp at hval)]
      simpa using h
    have hall := hli hsum
    exact ⟨by simpa using hall ⟨0, h0⟩ (by simp), by simpa using hall ⟨1, h1⟩ (by simp)⟩
  obtain ⟨u₀, v₀, hu₀, hv₀, hind0⟩ := hne_pair
  have hInd : ∀ (u v : V) (hu : u ≠ 0) (hv : v ≠ 0),
      (∀ a b : K, a • u + b • v = 0 → a = 0 ∧ b = 0) →
      ∀ c : K, Classical.choose (hline_all u hu c) = Classical.choose (hline_all v hv c) := by
    intro u v hu hv huv c
    have huv_ne : u + v ≠ 0 := fun h => one_ne_zero (huv 1 1 (by simpa using h)).1
    set cu := Classical.choose (hline_all u hu c)
    set cv := Classical.choose (hline_all v hv c)
    set cuv := Classical.choose (hline_all (u + v) huv_ne c)
    have hcu : L (c • u) = cu • L u := (Classical.choose_spec (hline_all u hu c)).1
    have hcv : L (c • v) = cv • L v := (Classical.choose_spec (hline_all v hv c)).1
    have hcuv : L (c • (u + v)) = cuv • L (u + v) := (Classical.choose_spec (hline_all (u + v) huv_ne c)).1
    have heq : (cuv - cu) • L u + (cuv - cv) • L v = 0 := by
      have h1 : cuv • L u + cuv • L v = cu • L u + cv • L v := by
        rw [← smul_add, ← hadd, ← hcuv, smul_add, hadd, hcu, hcv]
      calc (cuv - cu) • L u + (cuv - cv) • L v
          = (cuv • L u + cuv • L v) - (cu • L u + cv • L v) := by simp [sub_smul]; abel
        _ = 0 := by rw [h1, sub_self]
    have hL_ind : ∀ a b : K, a • L u + b • L v = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      by_contra hnot
      have ha_ne : a ≠ 0 := fun ha => hnot ⟨ha, by
        rw [ha, zero_smul, zero_add] at hab; exact (smul_eq_zero.1 hab).resolve_right (hL_nz hv)⟩
      have hb_ne : b ≠ 0 := fun hb => hnot ⟨by
        rw [hb, zero_smul, add_zero] at hab; exact (smul_eq_zero.1 hab).resolve_right (hL_nz hu), hb⟩
      have hLv : L v = (-b⁻¹ * a) • L u := by
        have h1 : b • L v = -(a • L u) := eq_neg_of_add_eq_zero_right hab
        have h2 := congrArg (b⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hb_ne, one_smul, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
        exact h2
      have hsurj : ∀ d : K, d ≠ 0 → ∃ c₁ : K, L (c₁ • u) = d • L u := by
        intro d _
        let fK : K → K := fun x => Classical.choose (hline_all u hu x)
        have hfK_inj : Function.Injective fK := fun x y hxy => by
          have hx : L (x • u) = fK x • L u := (Classical.choose_spec (hline_all u hu x)).1
          have hy : L (y • u) = fK y • L u := (Classical.choose_spec (hline_all u hu y)).1
          have hLxy : L (x • u) = L (y • u) := hx.trans ((congrArg (· • L u) hxy).trans hy.symm)
          have hsub : (x - y) • u = 0 := by rw [sub_smul, L.injective hLxy, sub_self]
          exact sub_eq_zero.1 ((smul_eq_zero.1 hsub).resolve_right hu)
        obtain ⟨c₁, hc₁⟩ := (Finite.injective_iff_surjective.1 hfK_inj) d
        exact ⟨c₁, (Classical.choose_spec (hline_all u hu c₁)).1.trans (congrArg (· • L u) hc₁)⟩
      obtain ⟨c₁, hc₁⟩ := hsurj (-b⁻¹ * a) (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hb_ne)) ha_ne)
      have hvu : v = c₁ • u := L.injective (hLv.trans hc₁.symm)
      exact one_ne_zero (huv (-c₁) 1 (by rw [hvu, neg_smul, one_smul, neg_add_cancel])).2
    have hdiff := hL_ind (cuv - cu) (cuv - cv) heq
    exact (sub_eq_zero.1 hdiff.1).symm.trans (sub_eq_zero.1 hdiff.2)
  let σFun : K → K := fun c => Classical.choose (hline_all u₀ hu₀ c)
  have hσ_u0 : ∀ c : K, L (c • u₀) = σFun c • L u₀ := fun c => (Classical.choose_spec (hline_all u₀ hu₀ c)).1
  have hσ_all : ∀ (c : K) (u : V), L (c • u) = σFun c • L u := by
    intro c u
    by_cases hu : u = 0
    · simp [hu, hL0]
    · by_cases hdep : ∃ a : K, u = a • u₀
      · rcases hdep with ⟨a, rfl⟩
        have ha : a ≠ 0 := fun h => hu (by simp [h])
        have hind_av : ∀ x y : K, x • (a • u₀) + y • v₀ = 0 → x = 0 ∧ y = 0 := fun x y h => by
          have := hind0 (x * a) y (by simpa [mul_smul] using h)
          exact ⟨(mul_eq_zero.1 this.1).resolve_right ha, this.2⟩
        have h1 := hInd u₀ v₀ hu₀ hv₀ hind0 c
        have h2 := hInd (a • u₀) v₀ hu hv₀ hind_av c
        have heq : Classical.choose (hline_all (a • u₀) hu c) = σFun c := h2.trans h1.symm
        rw [← heq]; exact (Classical.choose_spec (hline_all (a • u₀) hu c)).1
      · have hind_uu0 : ∀ x y : K, x • u₀ + y • u = 0 → x = 0 ∧ y = 0 := fun x y h => by
          by_cases hy : y = 0
          · rw [hy, zero_smul, add_zero] at h
            exact ⟨(smul_eq_zero.1 h).resolve_right hu₀, hy⟩
          · exfalso; refine hdep ⟨-y⁻¹ * x, ?_⟩
            have h1 : y • u = -(x • u₀) := eq_neg_of_add_eq_zero_right h
            have h2 := congrArg (y⁻¹ • ·) h1
            rw [smul_smul, inv_mul_cancel₀ hy, one_smul, smul_neg, smul_smul, ← neg_smul, ← neg_mul] at h2
            exact h2
        have h1 := hInd u₀ u hu₀ hu hind_uu0 c
        rw [show σFun c = Classical.choose (hline_all u hu c) from h1]
        exact (Classical.choose_spec (hline_all u hu c)).1
  have hσ_add : ∀ a b : K, σFun (a + b) = σFun a + σFun b := fun a b => by
    have h1 : σFun (a + b) • L u₀ = (σFun a + σFun b) • L u₀ := by
      rw [← hσ_u0, add_smul, hadd, hσ_u0, hσ_u0, add_smul]
    have h2 : (σFun (a + b) - (σFun a + σFun b)) • L u₀ = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (hL_nz hu₀))
  have hσ_mul : ∀ a b : K, σFun (a * b) = σFun a * σFun b := fun a b => by
    have h1 : σFun (a * b) • L u₀ = (σFun a * σFun b) • L u₀ := by
      rw [← hσ_u0, mul_smul, hσ_all a (b • u₀), hσ_u0, mul_smul]
    have h2 : (σFun (a * b) - σFun a * σFun b) • L u₀ = 0 := by rw [sub_smul, h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (hL_nz hu₀))
  have hσ_inj : Function.Injective σFun := fun a b h => by
    have h1 : L (a • u₀) = L (b • u₀) := by rw [hσ_u0, hσ_u0, h]
    have h2 : (a - b) • u₀ = 0 := by rw [sub_smul, L.injective h1, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hu₀)
  have hσ_bij : Function.Bijective σFun := ⟨hσ_inj, Finite.injective_iff_surjective.1 hσ_inj⟩
  let σHom : K →+* K :=
    { toFun := σFun
      map_one' := by
        have h1 : σFun 1 • L u₀ = (1 : K) • L u₀ := by rw [← hσ_u0, one_smul, one_smul]
        have h2 : (σFun 1 - 1) • L u₀ = 0 := by rw [sub_smul, h1, sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right (hL_nz hu₀))
      map_mul' := hσ_mul
      map_zero' := by
        have h1 : σFun 0 • L u₀ = 0 := by rw [← hσ_u0, zero_smul, hL0]
        exact (smul_eq_zero.1 h1).resolve_right (hL_nz hu₀)
      map_add' := hσ_add }
  exact ⟨RingEquiv.ofBijective σHom hσ_bij, hσ_all⟩

/-- Canonical `AddEquiv` between `a₀ × b` matrices over `K_Q` and `(Fin a₀ → K_Q) ⊗_{K_q} (Fin b → K_q)`. -/
def c2MatTensorEquiv {K_q K_Q : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q] (a₀ b : ℕ) :
    (Fin a₀ → Fin b → K_Q) ≃+
      TensorProduct K_q (Fin a₀ → K_Q) (Fin b → K_q) := by
  let toT : (Fin a₀ → Fin b → K_Q) → TensorProduct K_q (Fin a₀ → K_Q) (Fin b → K_q) :=
    fun M => ∑ i : Fin a₀, ∑ m : Fin b, (Pi.single i (M i m)) ⊗ₜ[K_q] (Pi.single m (1 : K_q))
  let bil : (Fin a₀ → K_Q) →ₗ[K_q] (Fin b → K_q) →ₗ[K_q] (Fin a₀ → Fin b → K_Q) :=
    LinearMap.mk₂ K_q (fun u w i m => algebraMap K_q K_Q (w m) * u i)
      (fun u₁ u₂ w => by ext i m; simp [mul_add])
      (fun c u w => by ext i m; simp [Algebra.smul_def]; ring)
      (fun u w₁ w₂ => by ext i m; simp [add_mul])
      (fun c u w => by ext i m; simp [Algebra.smul_def]; ring)
  let fromT : TensorProduct K_q (Fin a₀ → K_Q) (Fin b → K_q) →ₗ[K_q] (Fin a₀ → Fin b → K_Q) :=
    TensorProduct.lift bil
  have hleft : ∀ M, fromT (toT M) = M := fun M => by
    ext i0 m0
    simp only [toT, map_sum, Finset.sum_apply, fromT, TensorProduct.lift.tmul, bil, LinearMap.mk₂_apply]
    rw [Finset.sum_eq_single i0 (fun i _ hi => Finset.sum_eq_zero fun m _ => by
      simp [Pi.single_eq_of_ne (Ne.symm hi)]) (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single m0 (fun m _ hm => by simp [Pi.single_eq_of_ne (Ne.symm hm)])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hright : ∀ t, toT (fromT t) = t := fun t => by
    induction t using TensorProduct.inductionOn with
    | tmul u w =>
      have hstep : toT (fromT (u ⊗ₜ[K_q] w)) =
          ∑ i : Fin a₀, ∑ m : Fin b,
            (Pi.single i (u i)) ⊗ₜ[K_q] (Pi.single m (w m)) := by
        simp only [toT, fromT, TensorProduct.lift.tmul, bil, LinearMap.mk₂_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
        have hsm : (Pi.single i (algebraMap K_q K_Q (w m) * u i) : Fin a₀ → K_Q) =
            w m • (Pi.single i (u i) : Fin a₀ → K_Q) := by
          ext j; by_cases hji : j = i
          · subst hji; simp [Algebra.smul_def]
          · simp [Pi.single_eq_of_ne hji]
        rw [hsm, TensorProduct.smul_tmul]
        congr 1; ext m'; by_cases hm' : m' = m
        · subst hm'; simp
        · simp [Pi.single_eq_of_ne hm']
      rw [hstep]
      have hsum : (∑ i : Fin a₀, ∑ m : Fin b, (Pi.single i (u i)) ⊗ₜ[K_q] (Pi.single m (w m))) =
          (∑ i : Fin a₀, Pi.single i (u i)) ⊗ₜ[K_q] (∑ m : Fin b, Pi.single m (w m)) := by
        rw [TensorProduct.sum_tmul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]
      rw [hsum]
      congr 1 <;> (ext j; simp [Finset.sum_apply, Pi.single_apply])
    | add x y ihx ihy =>
      have haddT : ∀ M₁ M₂, toT (M₁ + M₂) = toT M₁ + toT M₂ := fun M₁ M₂ => by
        simp only [toT, Pi.add_apply, Pi.single_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
      rw [map_add, haddT, ihx, ihy]
  exact
    { toFun := toT
      invFun := fromT
      left_inv := hleft
      right_inv := hright
      map_add' := fun M₁ M₂ => by
        simp only [toT, Pi.add_apply, Pi.single_add, TensorProduct.add_tmul, Finset.sum_add_distrib] }

lemma c2MatTensorEquiv_symm_tmul {K_q K_Q : Type*} [Field K_q] [Field K_Q] [Algebra K_q K_Q]
    {a₀ b : ℕ} (u : Fin a₀ → K_Q) (w : Fin b → K_q) (i : Fin a₀) (m : Fin b) :
    (c2MatTensorEquiv (K_q := K_q) (K_Q := K_Q) a₀ b).symm (u ⊗ₜ[K_q] w) i m =
      algebraMap K_q K_Q (w m) * u i := rfl

lemma c2FQCosetReps_ne_zero {p dQ f₀ : ℕ} [Fact p.Prime] (hp : 2 ≤ p) (F : C2FQFieldData p dQ)
    {eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ}
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    {r : Fin dQ → ZMod p} (hr : r ∈ c2FQCosetReps p dQ f₀ hp F) : eF r ≠ 0 := by
  have hfold : ∀ (l : List (Fin dQ → ZMod p)) (acc : List (Fin dQ → ZMod p)),
      (∀ x ∈ l, eF x ≠ 0) → (∀ x ∈ acc, eF x ≠ 0) →
      ∀ x ∈ l.foldl (fun reps x =>
        if reps.any fun r => (c2CoordsInBasisZMod p dQ (c2FQSubBasis p dQ f₀ F)
            (c2FQMul F x (c2FQInv F r))).isSome then reps else reps ++ [x]) acc, eF x ≠ 0 := by
    intro l; induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons a l ih =>
      intro acc hl hacc
      rw [List.foldl_cons]
      refine ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx)) ?_
      split_ifs
      · exact hacc
      · intro x hx
        rcases List.mem_append.1 hx with h1 | h2
        · exact hacc x h1
        · rcases List.mem_singleton.1 h2 with rfl; exact hl x List.mem_cons_self
  refine hfold _ [F.oneVec] (fun x hx => ?_) (fun x hx => ?_) r hr
  · have hfilt := (List.mem_filter.1 hx).2
    intro h0; have hz : c2IsZeroQ x = true := (c2IsZeroQ_iff he0 x).2 h0
    simp [hz] at hfilt
  · rcases List.mem_singleton.1 hx with rfl; rw [he1]; exact one_ne_zero

lemma c2TuplesCapped_mem {α : Type} {reps : List α} {cap : ℕ} :
    ∀ {len : ℕ} {t : List α}, t ∈ c2TuplesCapped reps cap len → ∀ x ∈ t, x ∈ reps
  | 0, _, ht, _, hx => by simp [c2TuplesCapped] at ht; subst ht; simp at hx
  | len + 1, t, ht, x, hx => by
    have hmem := List.mem_of_mem_take ht
    rcases List.mem_flatMap.1 hmem with ⟨sub, hsub, hmap⟩
    rcases List.mem_map.1 hmap with ⟨r, hr, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact hr
    · exact c2TuplesCapped_mem hsub x hx'

/-- Soundness of `c2AlignSlicesFQ` composed with `c2ScaleTensor`: constructs the `AddEquiv`
`ι : (Fin e → ZMod p) ≃+ (Fin a₀ → K_Q) ⊗_{K_q} (Fin b → K_q)` matching `toTensor`. -/
lemma c2AlignSlicesFQ_scaleTensor_sound {n p e f₀ dQ a₀ b : ℕ} [hp : Fact p.Prime]
    (hp2 : 2 ≤ p) (he_eq : e = dQ * a₀ * b)
    (F : C2FQFieldData p dQ) (eF : (Fin dQ → ZMod p) ≃ GaloisField p dQ)
    (he0 : eF (fun _ => 0) = 0) (he1 : eF F.oneVec = 1)
    (heAdd : ∀ x y, eF (fun k => x k + y k) = eF x + eF y)
    (heMul : ∀ x y, eF (c2FQMul F x y) = eF x * eF y)
    (alg : Algebra (GaloisField p f₀) (GaloisField p dQ))
    {vecIdx : Fin n → Fin e → ZMod p} {idxVec : (Fin e → ZMod p) → Fin n}
    (hvi : ∀ x, idxVec (vecIdx x) = x) (hiv : ∀ v, vecIdx (idxVec v) = v)
    {orb3 : List (List (Fin 3 ↪ Fin n))} {src0 : Fin n}
    {r0 : List (Fin n)} {basisSpaces : List (List (Fin n))}
    {basisGroups0 : List (List (Fin n))} {thresh : ℕ}
    {flatBasis : List (Fin e → ZMod p)}
    {rawTensor : Fin n → Fin a₀ → Fin b → Fin dQ → ZMod p}
    (halign : c2AlignSlicesFQ n p e dQ a₀ b vecIdx idxVec orb3 src0 r0 basisSpaces basisGroups0 thresh =
      some (flatBasis, rawTensor))
    {gam : List (Fin dQ → ZMod p)}
    (hgam : gam ∈ c2TuplesCapped (c2FQCosetReps p dQ f₀ hp2 F) n (b - 1)) :
    letI := alg
    let toTensor := c2ScaleTensor F rawTensor gam
    ∃ (ι : (Fin e → ZMod p) ≃+
        TensorProduct (GaloisField p f₀) (Fin a₀ → GaloisField p dQ) (Fin b → GaloisField p f₀)),
      (∀ x : Fin n, ι (vecIdx x) = ∑ i : Fin a₀, ∑ m : Fin b,
        (Pi.single i (eF (toTensor x i m))) ⊗ₜ[GaloisField p f₀] (Pi.single m 1)) ∧
      (∀ (x : Fin n) (i : Fin a₀) (m : Fin b),
        (c2MatTensorEquiv a₀ b).symm (ι (vecIdx x)) i m = eF (toTensor x i m)) ∧
      (∀ (v : Fin e → ZMod p) (i : Fin a₀) (m : Fin b),
        (c2MatTensorEquiv a₀ b).symm (ι v) i m = eF (toTensor (idxVec v) i m)) := by
  classical
  letI := alg
  have halign' : flatBasis.length = e ∧ c2RankZMod p e flatBasis = e ∧
      (∀ x : Fin n, (c2CoordsInBasisZMod p e flatBasis (vecIdx x)).isSome = true) ∧
      (∀ x i m j, rawTensor x i m j =
        match c2CoordsInBasisZMod p e flatBasis (vecIdx x) with
        | none => 0
        | some cs => cs.getD (m.1 * (a₀ * dQ) + i.1 * dQ + j.1) 0) := by
    unfold c2AlignSlicesFQ at halign
    by_cases hbne : (basisSpaces.length != b) = true
    · simp only [hbne, ↓reduceIte] at halign; cases halign
    · simp only [hbne] at halign
      revert halign
      generalize ((basisSpaces.mapIdx fun m am => (m, am)).mapM (m := Option) _) = mapRes
      intro halign
      cases mapRes with
      | none => cases halign
      | some groupsAll =>
        dsimp only at halign
        set fb := (groupsAll.flatMap (·.flatMap id)).map vecIdx
        by_cases hbad1 : (fb.length != a₀ * dQ * b || fb.length != e || c2RankZMod p e fb != e) = true
        · simp only [hbad1, ↓reduceIte] at halign; cases halign
        · simp only [hbad1, ↓reduceIte] at halign
          by_cases hbad2 : (!((List.finRange n).map fun x =>
              c2CoordsInBasisZMod p e fb (vecIdx x)).all Option.isSome) = true
          · simp only [hbad2, ↓reduceIte] at halign; cases halign
          · simp only [hbad2] at halign
            rcases Prod.mk.inj (Option.some.inj halign) with ⟨hflat_eq, hraw_eq⟩
            rw [hflat_eq] at hbad1 hbad2 hraw_eq
            simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_ne_iff] at hbad1
            simp only [Bool.not_eq_true', Bool.eq_false_iff, not_not, List.all_eq_true,
              List.mem_map, List.mem_finRange, true_and, forall_exists_index,
              forall_apply_eq_imp_iff] at hbad2
            refine ⟨hbad1.1.2, hbad1.2, hbad2, fun x i m j => ?_⟩
            rw [congrFun (congrFun (congrFun (congrFun hraw_eq.symm x) i) m) j]
            cases c2CoordsInBasisZMod p e flatBasis (vecIdx x) <;> rfl
  rcases halign' with ⟨hflat_len2, hflat_rk, hbad2, hraw_eq⟩
  -- Prove linear independence of `flatBasis` from `flatBasis.length = e` and `c2RankZMod p e flatBasis = e`
  have hlin_flat : ∀ cs : Fin flatBasis.length → ZMod p,
      (fun col => ∑ i : Fin flatBasis.length, cs i * (flatBasis.getD i.1 (fun _ => 0)) col) = 0 → cs = 0 := by
    have hinv := c2FieldRref_inv flatBasis
    have hrk : (c2FieldRref e flatBasis).1 = e := by
      have h1 := c2RrefZMod_eq_field flatBasis
      have h2 : (c2RrefZMod p e flatBasis).1 = e := hflat_rk
      rw [h1] at h2; exact h2
    have hall_piv : ∀ c : Fin e, c ∈ (c2FieldRref e flatBasis).2.1 := fun c => by
      by_contra hnc
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.subset_univ (c2FieldRref e flatBasis).2.1.toFinset,
         fun h => hnc (List.mem_toFinset.1 (by rw [h]; exact Finset.mem_univ c))⟩)
      rw [List.toFinset_card_of_nodup hinv.hnodup, hinv.hlen, hrk, Finset.card_univ, Fintype.card_fin] at hlt
      omega
    let M : Matrix (Fin e) (Fin e) (ZMod p) := fun i j => flatBasis.getD i.1 (fun _ => 0) j
    have hM_inj : Function.Injective M.mulVec := fun w₁ w₂ h => by
      have h0 : M.mulVec (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
      have horth : ∀ row ∈ flatBasis, ∑ j : Fin e, row j * (w₁ - w₂) j = 0 := by
        intro row hrow; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hrow
        have hi' := congrFun h0 ⟨i, hflat_len2 ▸ hi⟩
        simp only [M, Matrix.mulVec, dotProduct, Pi.zero_apply, List.getD_eq_getElem _ _ hi] at hi'
        exact hi'
      exact sub_eq_zero.1 (c2FieldRref_orth_of_free_zero flatBasis (w₁ - w₂) horth
        fun c hc => absurd (hall_piv c) hc)
    have hdet : M.det ≠ 0 := fun hd0 => by
      obtain ⟨w, hw0, hMw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd0
      exact hw0 (hM_inj (hMw.trans (Matrix.mulVec_zero M).symm))
    intro cs h0
    have hMT : M.transpose.mulVec (fun i : Fin e => cs ⟨i.1, hflat_len2.symm ▸ i.2⟩) = 0 := by
      ext col
      have hc : ∑ i : Fin flatBasis.length, cs i * flatBasis.getD i.1 (fun _ => 0) col = 0 := congrFun h0 col
      have hsum : ∑ i : Fin e, cs ⟨i.1, hflat_len2.symm ▸ i.2⟩ * flatBasis.getD i.1 (fun _ => 0) col =
          ∑ i : Fin flatBasis.length, cs i * flatBasis.getD i.1 (fun _ => 0) col :=
        Fintype.sum_equiv (finCongr hflat_len2.symm) _ _ fun _ => rfl
      change ∑ i : Fin e, flatBasis.getD i.1 (fun _ => 0) col * cs ⟨i.1, hflat_len2.symm ▸ i.2⟩ = 0
      calc ∑ i : Fin e, flatBasis.getD i.1 (fun _ => 0) col * cs ⟨i.1, hflat_len2.symm ▸ i.2⟩
          = ∑ i : Fin e, cs ⟨i.1, hflat_len2.symm ▸ i.2⟩ * flatBasis.getD i.1 (fun _ => 0) col :=
            Finset.sum_congr rfl fun i _ => mul_comm _ _
        _ = 0 := hsum.trans hc
    have hzero : (fun i : Fin e => cs ⟨i.1, hflat_len2.symm ▸ i.2⟩) = 0 := by
      by_contra hne
      have hd := Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hne, hMT⟩
      rw [Matrix.det_transpose] at hd; exact hdet hd
    funext i
    have hi' : i.1 < e := by have := i.2; omega
    exact congrFun hzero ⟨i.1, hi'⟩
  -- `S : (Fin e → ZMod p) →ₗ[ZMod p] (Fin e → ZMod p)` sends coordinates to linear combinations of `flatBasis`
  let S : (Fin e → ZMod p) →ₗ[ZMod p] (Fin e → ZMod p) :=
    { toFun := fun c col => ∑ k : Fin e, c k * flatBasis.getD k.1 (fun _ => 0) col
      map_add' := fun c₁ c₂ => by
        ext col; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        ext col; simp [Finset.mul_sum, mul_assoc] }
  have hsurj : Function.Surjective S := fun v => by
    have hsome := hbad2 (idxVec v)
    cases hc : c2CoordsInBasisZMod p e flatBasis (vecIdx (idxVec v)) with
    | none => simp [hc] at hsome
    | some cs =>
      have hspec := (c2CoordsInBasisZMod_spec flatBasis hlin_flat (vecIdx (idxVec v))).1 cs hc
      refine ⟨fun k => cs.getD k.1 0, funext fun col => ?_⟩
      have hcol := congrFun hspec.2 col
      rw [hiv v] at hcol
      change ∑ k : Fin e, cs.getD k.1 0 * flatBasis.getD k.1 (fun _ => 0) col = v col
      have hsum_eq : ∑ k : Fin e, cs.getD k.1 0 * flatBasis.getD k.1 (fun _ => 0) col =
          ∑ i : Fin flatBasis.length, cs.getD i.1 0 * flatBasis.getD i.1 (fun _ => 0) col :=
        Fintype.sum_equiv (finCongr hflat_len2.symm) _ _ fun _ => rfl
      rw [hsum_eq]; exact hcol.symm
  have hbij : Function.Bijective S := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  let eS : (Fin e → ZMod p) ≃ₗ[ZMod p] (Fin e → ZMod p) := LinearEquiv.ofBijective S hbij
  have hcoords_eq : ∀ (x : Fin n) (k : Fin e),
      (match c2CoordsInBasisZMod p e flatBasis (vecIdx x) with
       | none => (0 : ZMod p)
       | some cs => cs.getD k.1 0) = eS.symm (vecIdx x) k := by
    intro x k
    have hsome := hbad2 x
    cases hc : c2CoordsInBasisZMod p e flatBasis (vecIdx x) with
    | none => simp [hc] at hsome
    | some cs =>
      have hspec := (c2CoordsInBasisZMod_spec flatBasis hlin_flat (vecIdx x)).1 cs hc
      have hS_cs : S (fun j => cs.getD j.1 0) = vecIdx x := funext fun col => by
        have hsum_eq : ∑ j : Fin e, cs.getD j.1 0 * flatBasis.getD j.1 (fun _ => 0) col =
            ∑ i : Fin flatBasis.length, cs.getD i.1 0 * flatBasis.getD i.1 (fun _ => 0) col :=
          Fintype.sum_equiv (finCongr hflat_len2.symm) _ _ fun _ => rfl
        rw [show S (fun j => cs.getD j.1 0) col =
          ∑ j : Fin e, cs.getD j.1 0 * flatBasis.getD j.1 (fun _ => 0) col from rfl, hsum_eq]
        exact (congrFun hspec.2 col).symm
      have heq : (fun j => cs.getD j.1 0) = eS.symm (vecIdx x) :=
        eS.injective (by change S _ = eS (eS.symm _); rw [hS_cs, eS.apply_symm_apply])
      exact congrFun heq k
  -- Index bijection `Fin a₀ × Fin b × Fin dQ ≃ Fin e`
  have hind_lt : ∀ (i : Fin a₀) (m : Fin b) (j : Fin dQ), m.1 * (a₀ * dQ) + i.1 * dQ + j.1 < e := by
    intro i m j
    have h1 : i.1 * dQ + j.1 < a₀ * dQ := by
      calc i.1 * dQ + j.1 < i.1 * dQ + dQ := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * dQ := by ring
        _ ≤ a₀ * dQ := Nat.mul_le_mul_right dQ i.2
    have h2 : m.1 * (a₀ * dQ) + (i.1 * dQ + j.1) < b * (a₀ * dQ) := by
      calc m.1 * (a₀ * dQ) + (i.1 * dQ + j.1) < m.1 * (a₀ * dQ) + a₀ * dQ := Nat.add_lt_add_left h1 _
        _ = (m.1 + 1) * (a₀ * dQ) := by ring
        _ ≤ b * (a₀ * dQ) := Nat.mul_le_mul_right (a₀ * dQ) m.2
    rw [he_eq]; calc m.1 * (a₀ * dQ) + i.1 * dQ + j.1 = m.1 * (a₀ * dQ) + (i.1 * dQ + j.1) := by ring
      _ < b * (a₀ * dQ) := h2
      _ = dQ * a₀ * b := by ring
  let idxMap : Fin a₀ × Fin b × Fin dQ → Fin e :=
    fun ⟨i, m, j⟩ => ⟨m.1 * (a₀ * dQ) + i.1 * dQ + j.1, hind_lt i m j⟩
  have hidx_inj : Function.Injective idxMap := by
    rintro ⟨i₁, m₁, j₁⟩ ⟨i₂, m₂, j₂⟩ h
    have hv : m₁.1 * (a₀ * dQ) + i₁.1 * dQ + j₁.1 = m₂.1 * (a₀ * dQ) + i₂.1 * dQ + j₂.1 :=
      congrArg Fin.val h
    have hdQ_pos : 0 < dQ := Nat.pos_of_ne_zero fun h0 => Nat.not_lt_zero j₁.1 (h0 ▸ j₁.2)
    have ha0_pos : 0 < a₀ := Nat.pos_of_ne_zero fun h0 => Nat.not_lt_zero i₁.1 (h0 ▸ i₁.2)
    have hrem1 : i₁.1 * dQ + j₁.1 < a₀ * dQ := by
      calc i₁.1 * dQ + j₁.1 < i₁.1 * dQ + dQ := Nat.add_lt_add_left j₁.2 _
        _ = (i₁.1 + 1) * dQ := by ring
        _ ≤ a₀ * dQ := Nat.mul_le_mul_right dQ i₁.2
    have hrem2 : i₂.1 * dQ + j₂.1 < a₀ * dQ := by
      calc i₂.1 * dQ + j₂.1 < i₂.1 * dQ + dQ := Nat.add_lt_add_left j₂.2 _
        _ = (i₂.1 + 1) * dQ := by ring
        _ ≤ a₀ * dQ := Nat.mul_le_mul_right dQ i₂.2
    have hm_eq : m₁.1 = m₂.1 := by
      have hq1 := Nat.div_eq_of_lt_le (by omega : m₁.1 * (a₀ * dQ) ≤ m₁.1 * (a₀ * dQ) + i₁.1 * dQ + j₁.1)
        (by rw [Nat.succ_mul]; omega)
      have hq2 := Nat.div_eq_of_lt_le (by omega : m₂.1 * (a₀ * dQ) ≤ m₂.1 * (a₀ * dQ) + i₂.1 * dQ + j₂.1)
        (by rw [Nat.succ_mul]; omega)
      rw [hv] at hq1; exact hq1.symm.trans hq2
    have hv2 : i₁.1 * dQ + j₁.1 = i₂.1 * dQ + j₂.1 := by rw [hm_eq] at hv; omega
    have hi_eq : i₁.1 = i₂.1 := by
      have hq1 := Nat.div_eq_of_lt_le (by omega : i₁.1 * dQ ≤ i₁.1 * dQ + j₁.1)
        (by rw [Nat.succ_mul]; omega)
      have hq2 := Nat.div_eq_of_lt_le (by omega : i₂.1 * dQ ≤ i₂.1 * dQ + j₂.1)
        (by rw [Nat.succ_mul]; omega)
      rw [hv2] at hq1; exact hq1.symm.trans hq2
    have hj_eq : j₁.1 = j₂.1 := by rw [hi_eq] at hv2; omega
    exact Prod.ext (Fin.ext hi_eq) (Prod.ext (Fin.ext hm_eq) (Fin.ext hj_eq))
  have hcard_idx : Fintype.card (Fin a₀ × Fin b × Fin dQ) = Fintype.card (Fin e) := by
    simp [he_eq]; ring
  let eIdx : (Fin a₀ × Fin b × Fin dQ) ≃ Fin e :=
    Equiv.ofBijective idxMap ((Fintype.bijective_iff_injective_and_card _).2 ⟨hidx_inj, hcard_idx⟩)
  -- Slice scaling factors `c_m` are nonzero in `K_Q`
  let scaleOf (m : Fin b) : Fin dQ → ZMod p :=
    if m.1 == 0 then F.oneVec else gam.getD (m.1 - 1) F.oneVec
  have hscale_nz : ∀ m : Fin b, eF (scaleOf m) ≠ 0 := fun m => by
    dsimp only [scaleOf]
    split_ifs
    · rw [he1]; exact one_ne_zero
    · by_cases hlt : m.1 - 1 < gam.length
      · rw [List.getD_eq_getElem _ _ hlt]
        exact c2FQCosetReps_ne_zero hp2 F he0 he1 (c2TuplesCapped_mem hgam _ (List.getElem_mem hlt))
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt), he1]; exact one_ne_zero
  -- Build `matEquiv : (Fin e → ZMod p) ≃+ (Fin a₀ → Fin b → K_Q)`
  let reidx : (Fin e → ZMod p) ≃+ (Fin a₀ → Fin b → Fin dQ → ZMod p) :=
    { toFun := fun c i m j => c (eIdx (i, m, j))
      invFun := fun M k => let p := eIdx.symm k; M p.1 p.2.1 p.2.2
      left_inv := fun c => by ext k; simp
      right_inv := fun M => by ext i m j; simp
      map_add' := fun _ _ => rfl }
  let scaleAdd : (Fin a₀ → Fin b → Fin dQ → ZMod p) ≃+ (Fin a₀ → Fin b → GaloisField p dQ) :=
    { toFun := fun M i m => eF (scaleOf m) * eF (M i m)
      invFun := fun M i m => eF.symm ((eF (scaleOf m))⁻¹ * M i m)
      left_inv := fun M => by
        ext i m j; simp only [← mul_assoc, inv_mul_cancel₀ (hscale_nz m), one_mul, Equiv.symm_apply_apply]
      right_inv := fun M => by
        ext i m; simp only [Equiv.apply_symm_apply, ← mul_assoc, mul_inv_cancel₀ (hscale_nz m), one_mul]
      map_add' := fun M₁ M₂ => by
        ext i m
        change eF (scaleOf m) * eF (fun j => M₁ i m j + M₂ i m j) =
          eF (scaleOf m) * eF (M₁ i m) + eF (scaleOf m) * eF (M₂ i m)
        rw [heAdd, mul_add] }
  let matEquiv : (Fin e → ZMod p) ≃+ (Fin a₀ → Fin b → GaloisField p dQ) :=
    eS.symm.toAddEquiv.trans (reidx.trans scaleAdd)
  let ι := matEquiv.trans (c2MatTensorEquiv (K_q := GaloisField p f₀) a₀ b)
  have hmat_eq : ∀ (x : Fin n) (i : Fin a₀) (m : Fin b),
      matEquiv (vecIdx x) i m = eF (c2ScaleTensor F rawTensor gam x i m) := fun x i m => by
    change eF (scaleOf m) * eF (fun j => eS.symm (vecIdx x) (idxMap (i, m, j))) =
      eF (c2FQMul F (scaleOf m) (rawTensor x i m))
    rw [heMul]; congr 2; funext j
    rw [← hcoords_eq x (idxMap (i, m, j)), hraw_eq x i m j]
  refine ⟨ι, fun x => ?_, fun x i m => ?_, fun v i m => ?_⟩
  · change c2MatTensorEquiv a₀ b (matEquiv (vecIdx x)) = _
    change ∑ i : Fin a₀, ∑ m : Fin b, (Pi.single i (matEquiv (vecIdx x) i m)) ⊗ₜ[GaloisField p f₀] (Pi.single m 1) = _
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by rw [hmat_eq x i m]
  · change (c2MatTensorEquiv a₀ b).symm (c2MatTensorEquiv a₀ b (matEquiv (vecIdx x))) i m = _
    rw [AddEquiv.symm_apply_apply, hmat_eq]
  · have h1 := hmat_eq (idxVec v) i m
    rw [hiv v] at h1
    change (c2MatTensorEquiv a₀ b).symm (c2MatTensorEquiv a₀ b (matEquiv v)) i m = _
    rw [AddEquiv.symm_apply_apply, h1]


end

end GaloisGroups.E2E.Primitive.PhaseC_HA

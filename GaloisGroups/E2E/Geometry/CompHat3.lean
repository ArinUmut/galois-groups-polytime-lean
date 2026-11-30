import GaloisGroups.E2E.Geometry.CompHat2

/-!
# The equivalence of the abstract and computed closures (computable layer, affine step 3)

`exists_hatEquiv`: in the affine space `K^m` (`IsLineIso (LR Lb) AffOnLine ι`) there is an equivalence
`φ : Hat (LR Lb) o ≃ Fin (hatN Lb o)` which is the identity on points (`(φ (inl a)).val = a.val`),
sends a direction to the index of its canonical representative (`decode (φ (inr S)) = inr r` with
`S = lineSet o r`, `isRep r`), and carries the lines `LHat` to the lines `LHatB`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E

variable {n : ℕ} (Lb : Fin n → Fin n → Fin n → Bool) (o : Fin n)

theorem mem_dirs {r : Fin n} : r ∈ dirs Lb o ↔ isRep Lb o r = true := by
  simp [dirs]

theorem nodup_dirs : (dirs Lb o).Nodup := (List.nodup_finRange n).filter _

/-- The index of a canonical representative. -/
def dirIndex (r : Fin n) : ℕ := n + (dirs Lb o).idxOf r

theorem dirIndex_lt {r : Fin n} (hr : r ∈ dirs Lb o) : dirIndex Lb o r < hatN Lb o := by
  unfold dirIndex hatN
  have := List.idxOf_lt_length_iff.2 hr
  omega

theorem decode_dirIndex {r : Fin n} (hr : r ∈ dirs Lb o) :
    decode Lb o ⟨dirIndex Lb o r, dirIndex_lt Lb o hr⟩ = Sum.inr r := by
  unfold decode
  have h1 : ¬ dirIndex Lb o r < n := by unfold dirIndex; omega
  rw [dif_neg h1]
  congr 1
  unfold dirIndex
  rw [Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
    (List.idxOf_lt_length_iff.2 hr)]
  simp

theorem decode_point (a : Fin n) :
    decode Lb o ⟨a.1, by unfold hatN; omega⟩ = Sum.inl a := by
  unfold decode
  rw [dif_pos a.2]

section Model

variable {K : Type} [Field K] {m : ℕ} {ι : Fin n ≃ (Fin m → K)}

/-- The direction of a set, as a canonical representative. -/
theorem exists_dirEquiv (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) :
    ∃ e1 : DirO (LR Lb) o ≃ {r : Fin n // r ∈ dirs Lb o},
      ∀ S, lineSet (LR Lb) o (e1 S).1 = S.1 := by
  classical
  have hex : ∀ S : DirO (LR Lb) o, ∃ r, isRep Lb o r = true ∧ lineSet (LR Lb) o r = S.1 := by
    rintro ⟨S, d, hd, rfl⟩
    exact exists_rep Lb o hι hd
  let rep : DirO (LR Lb) o → Fin n := fun S => (hex S).choose
  have hrep : ∀ S, isRep Lb o (rep S) = true ∧ lineSet (LR Lb) o (rep S) = S.1 :=
    fun S => (hex S).choose_spec
  refine ⟨{ toFun := fun S => ⟨rep S, (mem_dirs Lb o).2 (hrep S).1⟩
            invFun := fun r => ⟨lineSet (LR Lb) o r.1, r.1, by
              have := (mem_dirs Lb o).1 r.2
              simp only [isRep, decide_eq_true_eq] at this
              exact this.1, rfl⟩
            left_inv := fun S => Subtype.ext (hrep S).2
            right_inv := fun r => by
              apply Subtype.ext
              exact rep_unique Lb o (hrep _).1 ((mem_dirs Lb o).1 r.2) (hrep _).2 }, fun S => (hrep S).2⟩

theorem parToB_iff (r a b : Fin n) (S : Set (Fin n)) (hS : lineSet (LR Lb) o r = S) :
    ParTo (LR Lb) o a b S ↔ ParToB Lb o a b r = true := by
  unfold ParTo ParToB
  rw [← hS, ← coe_lineFin, ← coe_lineFin Lb a b]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Finset.coe_inj,
    Finset.disjoint_coe]
  have : ({o, a, b} : Set (Fin n)) = ((({o, a, b} : Finset (Fin n))) : Set (Fin n)) := by
    simp
  rw [this, spanC_eq, Finset.coe_subset]

/-- **The computed closure is the abstract closure.** -/
theorem exists_hatEquiv (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) :
    ∃ φ : Hat (LR Lb) o ≃ Fin (hatN Lb o),
      (∀ a : Fin n, (φ (Sum.inl a)).1 = a.1) ∧
      (∀ S : DirO (LR Lb) o, ∃ r, isRep Lb o r = true ∧ lineSet (LR Lb) o r = S.1 ∧
        decode Lb o (φ (Sum.inr S)) = Sum.inr r) ∧
      IsLineIso (LHat (LR Lb) o) (LR (LHatB Lb o)) φ := by
  classical
  obtain ⟨e1, he1⟩ := exists_dirEquiv Lb o hι
  let f : Hat (LR Lb) o → Fin (hatN Lb o) := Sum.elim (fun a => ⟨a.1, by unfold hatN; omega⟩)
    (fun S => ⟨dirIndex Lb o (e1 S).1, dirIndex_lt Lb o (e1 S).2⟩)
  have hf : Function.Bijective f := by
    constructor
    · rintro (a | S) (b | T) h
      · have := congrArg Fin.val h
        simp only [f, Sum.elim_inl] at this
        exact congrArg Sum.inl (Fin.ext this)
      · exfalso
        have h1 := congrArg Fin.val h
        simp only [f, Sum.elim_inl, Sum.elim_inr] at h1
        have : n ≤ dirIndex Lb o (e1 T).1 := by unfold dirIndex; omega
        have := a.2
        omega
      · exfalso
        have h1 := congrArg Fin.val h
        simp only [f, Sum.elim_inl, Sum.elim_inr] at h1
        have : n ≤ dirIndex Lb o (e1 S).1 := by unfold dirIndex; omega
        have := b.2
        omega
      · have h1 := congrArg Fin.val h
        simp only [f, Sum.elim_inr] at h1
        have h2 : (dirs Lb o).idxOf (e1 S).1 = (dirs Lb o).idxOf (e1 T).1 := by
          unfold dirIndex at h1; omega
        have h3 : (e1 S).1 = (e1 T).1 := (List.idxOf_inj (e1 S).2).1 h2
        exact congrArg Sum.inr (e1.injective (Subtype.ext h3))
    · intro i
      by_cases hi : i.1 < n
      · exact ⟨Sum.inl ⟨i.1, hi⟩, rfl⟩
      · have hlt : i.1 - n < (dirs Lb o).length := by
          have := i.2; unfold hatN at this; omega
        have hr : (dirs Lb o)[i.1 - n] ∈ dirs Lb o := List.getElem_mem hlt
        refine ⟨Sum.inr (e1.symm ⟨_, hr⟩), Fin.ext ?_⟩
        simp only [f, Sum.elim_inr, Equiv.apply_symm_apply, dirIndex]
        rw [(nodup_dirs Lb o).idxOf_getElem _ hlt]
        omega
  let φ := Equiv.ofBijective f hf
  have hdec : ∀ x : Hat (LR Lb) o, decode Lb o (φ x) =
      Sum.elim Sum.inl (fun S => Sum.inr (e1 S).1) x := by
    rintro (a | S)
    · exact decode_point Lb o a
    · exact decode_dirIndex Lb o (e1 S).2
  have hrepeq : ∀ S T : DirO (LR Lb) o, (e1 S).1 = (e1 T).1 ↔ S = T := fun S T => by
    rw [← Subtype.ext_iff, e1.injective.eq_iff]
  refine ⟨φ, fun a => rfl, fun S => ⟨(e1 S).1, (mem_dirs Lb o).1 (e1 S).2, he1 S, hdec _⟩, ?_⟩
  intro x y z hxy
  show _ ↔ LHatS Lb o (decode Lb o (φ x)) (decode Lb o (φ y)) (decode Lb o (φ z)) = true
  rw [hdec, hdec, hdec]
  rcases x with a | S <;> rcases y with b | T <;> rcases z with c | U
  · simp only [Sum.elim_inl, LHat, LHatS]; exact (OnJb_iff Lb a b c).symm
  · simp only [Sum.elim_inl, Sum.elim_inr, LHat, LHatS]
    exact (parToB_iff Lb o _ a b _ (he1 U))
  · simp only [Sum.elim_inl, Sum.elim_inr, LHat, LHatS, Bool.or_eq_true, decide_eq_true_eq]
    rw [parToB_iff Lb o _ a c _ (he1 T)]
  · simp only [Sum.elim_inl, Sum.elim_inr, LHat, LHatS, decide_eq_true_eq]
    rw [hrepeq]
  · simp only [Sum.elim_inl, Sum.elim_inr, LHat, LHatS, Bool.or_eq_true, decide_eq_true_eq]
    rw [parToB_iff Lb o _ b c _ (he1 S)]
  · simp only [Sum.elim_inl, Sum.elim_inr, LHat, LHatS, decide_eq_true_eq]
    rw [hrepeq]
  · simp [LHat, LHatS]
  · simp only [Sum.elim_inr, LHat, LHatS, decide_eq_true_eq]
    have hS : S.1 = ↑(lineFin Lb o (e1 S).1) := by rw [coe_lineFin, he1]
    have hT : T.1 = ↑(lineFin Lb o (e1 T).1) := by rw [coe_lineFin, he1]
    have hU : U.1 = ↑(lineFin Lb o (e1 U).1) := by rw [coe_lineFin, he1]
    rw [hS, hT, hU, ← Finset.coe_union, spanC_eq, Finset.coe_subset]

end Model

end GaloisGroups.E2E.Geometry
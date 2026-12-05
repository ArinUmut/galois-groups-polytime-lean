import GaloisGroups.E2E.Primitive.WreathLift.GiantLinkingBase

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open GaloisGroups.E2E GaloisGroups.E2E.Core

/-! ### Part 1: the fold partition -/

/-- Invariant of the block accumulator during the linking fold. -/
private structure BlocksInv {r : ℕ} (blocks : List (List (Fin r))) (p : List (Fin r)) : Prop where
  ne : ∀ B ∈ blocks, B ≠ []
  nodup : ∀ B ∈ blocks, B.Nodup
  disj : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → ∀ x, x ∈ B₁ → x ∈ B₂ → False
  cov : ∀ x, x ∈ p ↔ ∃ B ∈ blocks, x ∈ B

/-- A successful `findSomeM?` scan returns a head of one of the scanned blocks. -/
private lemma findSomeM?_head {m r : ℕ} {nf : NFSubProg} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {O : GOracle}
    {l : List (List (Fin r))} {a c : Fin r} {iso : LinkAut m}
    (h : (l.findSomeM? (fun (B : List (Fin r)) => do
      match B.head? with
      | none => pure none
      | some c₀ =>
        match ← testPairLinkP nf m r baseNF relPolys relApprox c₀ a with
        | none => pure none
        | some iso => pure (some (c₀, iso)))).run O = some (c, iso)) :
    ∃ B ∈ l, B.head? = some c := by
  induction l with
  | nil =>
    rw [List.findSomeM?_nil] at h
    simp at h
  | cons B l ih =>
    rw [List.findSomeM?_cons] at h
    simp only [Prog.run_bind] at h
    cases hB : B.head? with
    | none =>
      simp only [hB, Prog.run_bind, Prog.run_pure'] at h
      obtain ⟨B', hB', hhead⟩ := ih h
      exact ⟨B', List.mem_cons_of_mem B hB', hhead⟩
    | some c₀ =>
      cases ht : (testPairLinkP nf m r baseNF relPolys relApprox c₀ a).run O with
      | none =>
        simp only [hB, ht, Prog.run_bind, Prog.run_pure'] at h
        obtain ⟨B', hB', hhead⟩ := ih h
        exact ⟨B', List.mem_cons_of_mem B hB', hhead⟩
      | some iso' =>
        simp only [hB, ht, Prog.run_bind, Prog.run_pure'] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨B, List.mem_cons_self, by rw [hB, h.1]⟩

/-- One fold step preserves the block invariant. -/
private lemma giantLinkStep_inv {m r : ℕ} {nf : NFSubProg} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {O : GOracle}
    {p : List (Fin r)} {acc : List (List (Fin r)) × (Fin r → Fin r → LinkAut m)}
    (hinv : BlocksInv acc.1 p) {a : Fin r} (ha : a ∉ p) :
    BlocksInv ((giantLinkStep nf m r baseNF relPolys relApprox acc a).run O).1 (p ++ [a]) := by
  unfold giantLinkStep
  simp only [Prog.run_bind]
  split
  · rename_i found hfound
    simp only [Prog.run_pure']
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B hB
      rw [List.mem_append] at hB
      rcases hB with hB | hB
      · exact hinv.ne B hB
      · rw [List.mem_singleton] at hB
        subst hB
        simp
    · intro B hB
      rw [List.mem_append] at hB
      rcases hB with hB | hB
      · exact hinv.nodup B hB
      · rw [List.mem_singleton] at hB
        subst hB
        exact List.nodup_singleton a
    · intro B₁ hB₁ B₂ hB₂ hne x hx₁ hx₂
      rw [List.mem_append] at hB₁ hB₂
      rcases hB₁ with hB₁ | hB₁ <;> rcases hB₂ with hB₂ | hB₂
      · exact hinv.disj B₁ hB₁ B₂ hB₂ hne x hx₁ hx₂
      · rw [List.mem_singleton] at hB₂
        subst hB₂
        rw [List.mem_singleton] at hx₂
        exact ha ((hinv.cov a).2 ⟨B₁, hB₁, hx₂ ▸ hx₁⟩)
      · rw [List.mem_singleton] at hB₁
        subst hB₁
        rw [List.mem_singleton] at hx₁
        exact ha ((hinv.cov a).2 ⟨B₂, hB₂, hx₁ ▸ hx₂⟩)
      · rw [List.mem_singleton] at hB₁ hB₂
        subst hB₁
        subst hB₂
        exact absurd rfl hne
    · intro x
      constructor
      · intro hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨B, hB, hxB⟩ := (hinv.cov x).1 hx
          exact ⟨B, List.mem_append_left _ hB, hxB⟩
        · rw [List.mem_singleton] at hx
          subst x
          exact ⟨[a], List.mem_append_right _ (List.mem_singleton_self [a]),
            List.mem_singleton_self a⟩
      · rintro ⟨B, hB, hxB⟩
        rw [List.mem_append] at hB
        rcases hB with hB | hB
        · exact List.mem_append_left _ ((hinv.cov x).2 ⟨B, hB, hxB⟩)
        · rw [List.mem_singleton] at hB
          subst hB
          rw [List.mem_singleton] at hxB
          subst x
          exact List.mem_append_right _ (List.mem_singleton_self a)
  · rename_i found c₀ iso hfound
    simp only [Prog.run_pure']
    obtain ⟨B₀, hB₀, hhead₀⟩ :=
      findSomeM?_head (O := O) (l := acc.1) (a := a) (c := c₀) (iso := iso) hfound
    have hmem : ∀ (B : List (Fin r)) (x : Fin r),
        x ∈ (if B.head? == some c₀ then B ++ [a] else B) ↔
          x ∈ B ∨ ((B.head? == some c₀) = true ∧ x = a) := by
      intro B x
      by_cases h : B.head? = some c₀
      · rw [if_pos (beq_iff_eq.mpr h)]
        simp [List.mem_append, List.mem_singleton, h]
      · have hb : (B.head? == some c₀) = false := beq_eq_false_iff_ne.mpr h
        rw [if_neg (by simp [hb])]
        simp [hb]
    have haB : ∀ B ∈ acc.1, a ∉ B := fun B hB hab =>
      ha ((hinv.cov a).2 ⟨B, hB, hab⟩)
    have hheadB : ∀ B ∈ acc.1, B.head? = some c₀ → c₀ ∈ B := by
      intro B hB hBh
      exact List.mem_of_mem_head? (by simpa [Option.mem_def] using hBh)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases h : (B.head? == some c₀) = true
      · rw [if_pos h]
        simp
      · rw [if_neg h]
        exact hinv.ne B hB
    · intro B' hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      by_cases h : (B.head? == some c₀) = true
      · rw [if_pos h]
        refine List.Nodup.append (hinv.nodup B hB) (List.nodup_singleton a) ?_
        rw [List.disjoint_left]
        intro x hx hxa
        rw [List.mem_singleton] at hxa
        exact haB B hB (hxa ▸ hx)
      · rw [if_neg h]
        exact hinv.nodup B hB
    · intro B₁ hB₁ B₂ hB₂ hne x hx₁ hx₂
      obtain ⟨B₁', hB₁', rfl⟩ := List.mem_map.mp hB₁
      obtain ⟨B₂', hB₂', rfl⟩ := List.mem_map.mp hB₂
      rcases (hmem B₁' x).1 hx₁ with hx₁B | ⟨hext₁, hx₁a⟩
      · rcases (hmem B₂' x).1 hx₂ with hx₂B | ⟨hext₂, hx₂a⟩
        · exact hinv.disj B₁' hB₁' B₂' hB₂' (fun h => hne (by rw [h])) x hx₁B hx₂B
        · rw [hx₂a] at hx₁B
          exact haB B₁' hB₁' hx₁B
      · rw [hx₁a] at hx₂
        rcases (hmem B₂' a).1 hx₂ with hx₂B | ⟨hext₂, hx₂a⟩
        · exact haB B₂' hB₂' hx₂B
        · exact hinv.disj B₁' hB₁' B₂' hB₂' (fun h => hne (by rw [h]))
            c₀ (hheadB B₁' hB₁' (beq_iff_eq.mp hext₁))
            (hheadB B₂' hB₂' (beq_iff_eq.mp hext₂))
    · intro x
      constructor
      · intro hx
        rw [List.mem_append] at hx
        rcases hx with hx | hx
        · obtain ⟨B, hB, hxB⟩ := (hinv.cov x).1 hx
          exact ⟨(if B.head? == some c₀ then B ++ [a] else B), List.mem_map_of_mem hB,
            (hmem B x).2 (Or.inl hxB)⟩
        · rw [List.mem_singleton] at hx
          subst x
          exact ⟨(if B₀.head? == some c₀ then B₀ ++ [a] else B₀), List.mem_map_of_mem hB₀,
            (hmem B₀ a).2 (Or.inr ⟨beq_iff_eq.mpr hhead₀, rfl⟩)⟩
      · rintro ⟨B', hB', hx⟩
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
        rcases (hmem B x).1 hx with hxB | ⟨hext, hxa⟩
        · exact List.mem_append_left _ ((hinv.cov x).2 ⟨B, hB, hxB⟩)
        · rw [hxa]
          exact List.mem_append_right _ (List.mem_singleton_self a)

/-- The fold preserves the block invariant. -/
private lemma foldlM_inv {m r : ℕ} {nf : NFSubProg} {baseNF : Fin r → NFData}
    {relPolys : Fin r → NFPoly} {relApprox : Fin r → List (ℚ × ℚ)} {O : GOracle}
    {p l : List (Fin r)} {acc : List (List (Fin r)) × (Fin r → Fin r → LinkAut m)}
    (hinv : BlocksInv acc.1 p) (hnd : (p ++ l).Nodup) :
    BlocksInv ((l.foldlM (giantLinkStep nf m r baseNF relPolys relApprox) acc).run O).1
      (p ++ l) := by
  induction l generalizing p acc with
  | nil =>
    simpa using hinv
  | cons a l ih =>
    rw [List.foldlM_cons, Prog.run_bind]
    have hdisj := (List.nodup_append.mp hnd).2.2
    have ha : a ∉ p := fun hpa => hdisj a hpa a List.mem_cons_self rfl
    have hstep := giantLinkStep_inv (m := m) (r := r) (nf := nf) (baseNF := baseNF)
      (relPolys := relPolys) (relApprox := relApprox) (O := O) (p := p) (acc := acc)
      (a := a) hinv ha
    have hnd' : ((p ++ [a]) ++ l).Nodup := by
      rwa [List.append_assoc, List.singleton_append]
    have := ih hstep hnd'
    simpa [List.append_assoc, List.singleton_append] using this

/-- **Part 1.** The fold blocks of `giantLinkingP` are nonempty `Nodup` lists partitioning `Fin r`. -/
def GiantLinkPartition (nf : NFSubProg) (m r : ℕ) (baseNF : Fin r → NFData)
    (relPolys : Fin r → NFPoly) (relApprox : Fin r → List (ℚ × ℚ)) : Prop :=
  ∀ (O : GOracle) (ld : GiantLinkData m r),
    (giantLinkingP nf m r baseNF relPolys relApprox).run O = some ld →
      (∀ B ∈ ld.blocks, B ≠ [] ∧ B.Nodup) ∧ (∀ c : Fin r, ∃! B ∈ ld.blocks, c ∈ B)

/-- **Part 1, proved.** -/
theorem giantLinkPartition (nf : NFSubProg) (m r : ℕ) (baseNF : Fin r → NFData)
    (relPolys : Fin r → NFPoly) (relApprox : Fin r → List (ℚ × ℚ)) :
    GiantLinkPartition nf m r baseNF relPolys relApprox := by
  intro O ld hrun
  unfold giantLinkingP at hrun
  by_cases hm : 5 ≤ m
  · rw [dif_pos hm] at hrun
    simp only [Prog.run_bind] at hrun
    simp only [run_foldlM, run_stepsLinP, Prog.run_pure'] at hrun
    injection hrun with hld
    obtain rfl : ld = _ := hld.symm
    have hnd : ([] ++ List.finRange r).Nodup := by
      rw [List.nil_append]
      exact List.nodup_finRange r
    have hinv := foldlM_inv (m := m) (r := r) (nf := nf) (baseNF := baseNF)
      (relPolys := relPolys) (relApprox := relApprox) (O := O) (p := [])
      (l := List.finRange r) (acc := ([], fun _ _ => LinkAut.inner 1)) (by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro B hB
          simp at hB
        · intro B hB
          simp at hB
        · intro B₁ hB₁ B₂ hB₂ hne x hx₁ hx₂
          simp at hB₁
        · intro x
          simp) hnd
    rw [run_foldlM, List.nil_append] at hinv
    refine ⟨fun B hB => ⟨hinv.ne B hB, hinv.nodup B hB⟩, fun c => ?_⟩
    obtain ⟨B, hB, hc⟩ := (hinv.cov c).1 (List.mem_finRange c)
    exact ⟨B, ⟨hB, hc⟩, fun B' hB' => by
      by_contra hne
      exact hinv.disj B' hB'.1 B hB hne c hB'.2 hc⟩
  · rw [dif_neg hm] at hrun
    simp at hrun

end GaloisGroups.E2E.Primitive

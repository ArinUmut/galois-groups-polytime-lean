import GaloisGroups.E2E.Geometry.CompCoord
import GaloisGroups.E2E.Geometry.Frame

/-!
# Greedy frame, unit points and third points (computable layer, step 4)

For a nonempty `Fin n` with a Boolean line relation `Lb`:

* `firstOut Lb S`: the first point outside `spanC Lb S` (a pass over `Fin n`, `n` rounds of closure);
* `gseq Lb m`: the greedy sequence, `gseq m = firstOut {gseq i : i < m}` (`gl`, `gseq_def`);
* `frameE Lb k : Fin (k + 3) → Fin n`, `i ↦ gseq i`;
* `thirdOf Lb a b`: the first point of the join `ab` other than `a`, `b`;
* `frameU Lb e`: `u 0 = e 0`, `u j = thirdOf (e 0) (e j)`;
* `yfC Lb e x = thirdOf (e 0) x`.

In the model `PG(d - 1, K)`, `d = k + 3`: `gseq` is linearly independent (`gseq_indep`), so
`(frameE, frameU)` is a frame (`isFrame_greedy`) and `yfC` are admissible third points
(`thirdPts_yfC`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool)

/-- A default point. -/
def dflt : Fin n := ⟨0, NeZero.pos n⟩

/-- The first point outside `spanC Lb S`. -/
def firstOut (S : Finset (Fin n)) : Fin n :=
  ((List.finRange n).find? fun z => decide (z ∉ spanC Lb S)).getD dflt

theorem firstOut_spec (S : Finset (Fin n)) (h : ∃ z, z ∉ spanC Lb S) :
    firstOut Lb S ∉ spanC Lb S := by
  unfold firstOut
  rcases hf : (List.finRange n).find? fun z => decide (z ∉ spanC Lb S) with _ | z
  · exfalso
    obtain ⟨z, hz⟩ := h
    have := List.find?_eq_none.1 hf z (List.mem_finRange z)
    simp [hz] at this
  · have := List.find?_some hf
    simpa using this

/-- The greedy lists. -/
def gl : ℕ → List (Fin n)
  | 0 => []
  | m + 1 => gl m ++ [firstOut Lb (gl m).toFinset]

/-- The greedy sequence. -/
def gseq (m : ℕ) : Fin n := firstOut Lb (gl Lb m).toFinset

theorem gl_eq (m : ℕ) : gl Lb m = (List.range m).map (gseq Lb) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show gl Lb m ++ [gseq Lb m] = _
    rw [ih, List.range_succ, List.map_append]
    rfl
theorem gseq_def (m : ℕ) : gseq Lb m = firstOut Lb ((Finset.range m).image (gseq Lb)) := by
  have : (gl Lb m).toFinset = (Finset.range m).image (gseq Lb) := by
    rw [gl_eq]
    ext z
    simp
  rw [gseq, this]
variable {k : ℕ}

/-- The frame points. -/
def frameE (k : ℕ) : Fin (k + 3) → Fin n := fun i => gseq Lb i.1

/-- The first point of the join of `a` and `b` other than `a`, `b`. -/
def thirdOf (a b : Fin n) : Fin n :=
  ((List.finRange n).find? fun z => OnJb Lb a b z && decide (z ≠ a) && decide (z ≠ b)).getD a

theorem thirdOf_spec {a b : Fin n} (h : ∃ c, OnJ (LR Lb) a b c ∧ c ≠ a ∧ c ≠ b) :
    OnJ (LR Lb) a b (thirdOf Lb a b) ∧ thirdOf Lb a b ≠ a ∧ thirdOf Lb a b ≠ b := by
  unfold thirdOf
  rcases hf : (List.finRange n).find? fun z => OnJb Lb a b z && decide (z ≠ a) && decide (z ≠ b)
    with _ | z
  · exfalso
    obtain ⟨c, hc1, hc2, hc3⟩ := h
    have := List.find?_eq_none.1 hf c (List.mem_finRange c)
    simp [(OnJb_iff Lb a b c).2 hc1, hc2, hc3] at this
  · have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨(OnJb_iff Lb a b z).1 this.1.1, this.1.2, this.2⟩

/-- The unit points. -/
def frameU (e : Fin (k + 3) → Fin n) : Fin (k + 3) → Fin n := fun j =>
  if j = i0 k then e (i0 k) else thirdOf Lb (e (i0 k)) (e j)

/-- The third points. -/
def yfC (e : Fin (k + 3) → Fin n) (x : Fin n) : Fin n := thirdOf Lb (e (i0 k)) x

section Model

variable {K : Type} [Field K] [Finite K] {ψ : Fin n ≃ ℙ K (Fin (k + 3) → K)}

theorem mem_span_rep_iff (hψ : IsLineIso (LR Lb) OnLine ψ) (S : Set (Fin n)) (x : Fin n) :
    x ∈ spanL (LR Lb) S ↔ (ψ x).rep ∈ Submodule.span K ((fun s => (ψ s).rep) '' S) := by
  rw [hψ.mem_span, mem_span_proj]
  have : (⨆ s ∈ ψ '' S, s.submodule) = Submodule.span K ((fun s => (ψ s).rep) '' S) := by
    apply le_antisymm
    · refine iSup₂_le (fun s hs => ?_)
      obtain ⟨t, ht, rfl⟩ := hs
      rw [submodule_eq, Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨t, ht, rfl⟩
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨t, ht, rfl⟩
      refine mem_iSup_of_mem' (s := ψ t) (Set.mem_image_of_mem ψ ht) ?_
      rw [submodule_eq]
      exact Submodule.mem_span_singleton_self _
  rw [this]
theorem thirdOf_exists (hψ : IsLineIso (LR Lb) OnLine ψ) {a b : Fin n} (hab : a ≠ b) :
    ∃ c, OnJ (LR Lb) a b c ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_third_point (ψ.injective.ne hab)
  refine ⟨ψ.symm c, (hψ.onJ _ _ _).2 ?_, fun h => hc2 ?_, fun h => hc3 ?_⟩
  · rw [Equiv.apply_symm_apply, onJ_proj_iff]
    exact hc1
  · rw [← h, Equiv.apply_symm_apply]
  · rw [← h, Equiv.apply_symm_apply]

/-- **The greedy sequence is linearly independent** (`m ≤ k + 3`). -/
theorem gseq_indep (hψ : IsLineIso (LR Lb) OnLine ψ) :
    ∀ m ≤ k + 3, LinearIndependent K (fun i : Fin m => (ψ (gseq Lb i)).rep) := by
  intro m
  induction m with
  | zero => intro _; exact linearIndependent_empty_type
  | succ m ih =>
    intro hm
    have hli := ih (by omega)
    set w : Fin m → (Fin (k + 3) → K) := fun i => (ψ (gseq Lb i)).rep with hw
    set S : Finset (Fin n) := (Finset.range m).image (gseq Lb) with hS
    have hSspan : Submodule.span K ((fun s => (ψ s).rep) '' (S : Set (Fin n))) =
        Submodule.span K (Set.range w) := by
      congr 1
      ext v
      simp only [hS, Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_range,
        hw]
      constructor
      · rintro ⟨s, ⟨i, hi, rfl⟩, rfl⟩; exact ⟨⟨i, hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨gseq Lb i, ⟨i, i.2, rfl⟩, rfl⟩
    have hmemC : ∀ z, z ∈ spanC Lb S ↔ (ψ z).rep ∈ Submodule.span K (Set.range w) := fun z => by
      rw [← Finset.mem_coe, ← spanC_eq, mem_span_rep_iff Lb hψ, hSspan]
    -- a point outside the span
    have hex : ∃ z, z ∉ spanC Lb S := by
      have hfin : Module.finrank K (Submodule.span K (Set.range w)) = m := by
        rw [finrank_span_eq_card hli]; simp
      have hne : Submodule.span K (Set.range w) ≠ ⊤ := by
        intro htop
        rw [htop, finrank_top, Module.finrank_fin_fun] at hfin
        omega
      obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span K (Set.range w) := by
        by_contra hcon
        push Not at hcon
        exact hne (eq_top_iff.2 fun v _ => hcon v)
      have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ Submodule.zero_mem _)
      refine ⟨ψ.symm (mk K v hv0), fun hz => hv ?_⟩
      rw [hmemC, Equiv.apply_symm_apply] at hz
      obtain ⟨c, hc, hrep⟩ := rep_eq_smul (K := K) hv0
      rw [hrep] at hz
      exact (Submodule.smul_mem_iff _ hc).1 hz
    have hz := firstOut_spec Lb S hex
    rw [← gseq_def Lb m, hmemC] at hz
    have hfun : (fun i : Fin (m + 1) => (ψ (gseq Lb i)).rep) =
        Fin.snoc (α := fun _ => Fin (k + 3) → K) w (ψ (gseq Lb m)).rep := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc, hw]
    rw [hfun, linearIndependent_finSnoc]
    exact ⟨hli, hz⟩
/-- **The greedy frame is a frame.** -/
theorem isFrame_greedy (hψ : IsLineIso (LR Lb) OnLine ψ) :
    IsFrame (LR Lb) (frameE Lb k) (frameU Lb (frameE Lb k)) where
  indep i := by
    intro hi
    have hli := gseq_indep Lb hψ (k + 3) le_rfl
    have h1 := (mem_span_rep_iff Lb hψ _ _).1 hi
    rw [Set.image_image] at h1
    exact hli.notMem_span_image (s := {j | j ≠ i}) (x := i) (by simp) (by simpa [frameE] using h1)
  unit0 := by simp [frameU]
  unit j hj := by
    have hinj : Function.Injective (frameE Lb k) := fun a b h => by
      have := (gseq_indep Lb hψ (k + 3) le_rfl).injective
      refine Fin.ext ?_
      have h' : (ψ (gseq Lb a)).rep = (ψ (gseq Lb b)).rep := by
        simp only [frameE] at h; rw [h]
      exact congrArg Fin.val (this h')
    have hne : frameE Lb k (i0 k) ≠ frameE Lb k j := fun h => hj (hinj h).symm
    have := thirdOf_spec Lb (thirdOf_exists Lb hψ hne)
    simpa [frameU, hj] using this

theorem thirdPts_yfC (hψ : IsLineIso (LR Lb) OnLine ψ) :
    ThirdPts (LR Lb) (frameE Lb k) (yfC Lb (frameE Lb k)) := by
  intro x hx
  have hfr := isFrame_greedy Lb hψ (k := k)
  have hne : frameE Lb k (i0 k) ≠ x := fun h => hfr.indep (i0 k) (h ▸ hx)
  exact thirdOf_spec Lb (thirdOf_exists Lb hψ hne)

end Model

end GaloisGroups.E2E.Geometry

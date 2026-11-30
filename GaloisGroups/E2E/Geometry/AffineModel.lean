import GaloisGroups.E2E.Geometry.AffineClosure

/-!
# The closure of `AG(k + 2, K)` is `PG(k + 2, K)`

For `V = K^{k+2}` with `|K| ≥ 3` and an origin `o`:

* `dirVec S`: a direction vector of the line `S` through `o`; `dirO_eq_iff`: two directions are equal
  iff their vectors are proportional;
* `parTo_iff`: the line `S` through `o` is parallel to `ab` iff `dirVec S ∥ b - a` (two coplanar
  disjoint lines are parallel);
* `subset_span_dir_iff`: a direction lies in the plane of two others iff its vector is a linear
  combination of theirs;
* `onLine_cons_iff`: collinearity of `[a : v], [b : w], [c : x]` in coordinates.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

section Vec

variable {K : Type*} [Field K] {k : ℕ}

theorem cons_combo (s t a b : K) (v w : Fin (k + 2) → K) :
    s • (Fin.cons a v : Fin (k + 3) → K) + t • (Fin.cons b w : Fin (k + 3) → K) =
      Fin.cons (s * a + t * b) (s • v + t • w) := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem cons_eq_iff {a b : K} {v w : Fin (k + 2) → K} :
    (Fin.cons a v : Fin (k + 3) → K) = Fin.cons b w ↔ a = b ∧ v = w :=
  ⟨fun h => ⟨by simpa using congrFun h 0, funext fun j => by simpa using congrFun h j.succ⟩,
    fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

theorem onLine_cons_iff {a b c : K} {v w x : Fin (k + 2) → K} (h1 : (Fin.cons a v : Fin (k + 3) → K) ≠ 0)
    (h2 : (Fin.cons b w : Fin (k + 3) → K) ≠ 0) (h3 : (Fin.cons c x : Fin (k + 3) → K) ≠ 0) :
    OnLine (mk K _ h1) (mk K _ h2) (mk K _ h3) ↔ ∃ s t : K, s * a + t * b = c ∧ s • v + t • w = x := by
  rw [onLine_mk_iff]
  exact exists₂_congr fun s t => by rw [cons_combo, cons_eq_iff]

theorem mk_cons_eq_iff {a b : K} {v w : Fin (k + 2) → K} (h1 : (Fin.cons a v : Fin (k + 3) → K) ≠ 0)
    (h2 : (Fin.cons b w : Fin (k + 3) → K) ≠ 0) :
    mk K _ h1 = mk K _ h2 ↔ ∃ c : K, c * b = a ∧ c • w = v := by
  rw [mk_eq_mk_iff']
  refine exists_congr fun c => ?_
  rw [show c • (Fin.cons b w : Fin (k + 3) → K) = Fin.cons (c * b) (c • w) by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp, cons_eq_iff]

theorem cons_one_ne_zero (v : Fin (k + 2) → K) : (Fin.cons 1 v : Fin (k + 3) → K) ≠ 0 := by
  intro h; have := congrFun h 0; simp at this

theorem cons_zero_ne_zero {v : Fin (k + 2) → K} (hv : v ≠ 0) : (Fin.cons 0 v : Fin (k + 3) → K) ≠ 0 := by
  intro h
  apply hv
  funext j
  have := congrFun h j.succ
  simpa using this

end Vec

section Dir

variable {K : Type*} [Field K] {k : ℕ} {o : Fin (k + 2) → K}

local notation "Vk" => Fin (k + 2) → K

/-- A direction vector of a line through `o`. -/
noncomputable def dirVec (S : DirO (AffOnLine (K := K)) o) : Vk := S.2.choose - o

theorem dirVec_ne_zero (S : DirO (AffOnLine (K := K)) o) : dirVec S ≠ 0 :=
  sub_ne_zero.2 S.2.choose_spec.1

theorem lineSet_aff (a b : Vk) :
    lineSet (AffOnLine (K := K)) a b = {z | ∃ t : K, z = a + t • (b - a)} := by
  ext z; exact onJ_aff_iff

theorem dir_eq (S : DirO (AffOnLine (K := K)) o) :
    S.1 = {z | ∃ t : K, z = o + t • dirVec S} := by
  rw [S.2.choose_spec.2, lineSet_aff]
  rfl

theorem mem_dir_iff (S : DirO (AffOnLine (K := K)) o) (z : Vk) :
    z ∈ S.1 ↔ ∃ t : K, z = o + t • dirVec S := by
  rw [dir_eq]; rfl

theorem dirO_eq_iff (S S' : DirO (AffOnLine (K := K)) o) :
    S = S' ↔ ∃ c : K, dirVec S' = c • dirVec S := by
  constructor
  · rintro rfl
    exact ⟨1, (one_smul _ _).symm⟩
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact dirVec_ne_zero S' hc
    apply Subtype.ext
    ext z
    rw [mem_dir_iff, mem_dir_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t * c⁻¹, by rw [hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t * c, by rw [hc, smul_smul]⟩

/-- **Parallelism in the model.** -/
theorem parTo_iff (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) {a b : Vk} (hab : a ≠ b)
    (S : DirO (AffOnLine (K := K)) o) :
    ParTo (AffOnLine (K := K)) o a b S.1 ↔ ∃ t : K, dirVec S = t • (b - a) := by
  have hw : dirVec S ≠ 0 := dirVec_ne_zero S
  have hu : b - a ≠ 0 := sub_ne_zero.2 (Ne.symm hab)
  have hspan : spanL (AffOnLine (K := K)) {o, a, b} =
      {z | z - o ∈ Submodule.span K ((· - o) '' {o, a, b})} := spanL_aff h3 (by simp)
  constructor
  · rintro (hS | ⟨hdis, hsub⟩)
    · have ho : o ∈ lineSet (AffOnLine (K := K)) a b := by
        rw [← hS, mem_dir_iff]; exact ⟨0, by simp⟩
      have hd : o + dirVec S ∈ lineSet (AffOnLine (K := K)) a b := by
        rw [← hS, mem_dir_iff]; exact ⟨1, by simp⟩
      rw [lineSet_aff] at ho hd
      obtain ⟨r, hr⟩ := ho
      obtain ⟨r', hr'⟩ := hd
      refine ⟨r' - r, ?_⟩
      have : dirVec S = (o + dirVec S) - o := by abel
      rw [this, hr', hr, sub_smul]
      abel
    · -- a direction in the plane `⟨o, a, b⟩` not parallel to `ab` meets it
      by_contra hpar
      push Not at hpar
      have hd : o + dirVec S ∈ spanL (AffOnLine (K := K)) {o, a, b} :=
        hsub ((mem_dir_iff S _).2 ⟨1, by simp⟩)
      rw [hspan] at hd
      simp only [Set.mem_setOf_eq, add_sub_cancel_left, Set.image_insert_eq, Set.image_singleton,
        sub_self] at hd
      rw [Submodule.span_insert_zero, Submodule.mem_span_pair] at hd
      obtain ⟨α, β, hαβ⟩ := hd
      have hs : α + β ≠ 0 := by
        intro hs
        apply hpar β
        rw [← hαβ, show α = -β by linear_combination hs]
        module
      apply Set.disjoint_left.1 hdis
        ((mem_dir_iff S (o + (α + β)⁻¹ • dirVec S)).2 ⟨(α + β)⁻¹, rfl⟩)
      rw [lineSet_aff]
      refine ⟨β / (α + β), ?_⟩
      have key : (α + β)⁻¹ * α = 1 - (α + β)⁻¹ * β := by field_simp; ring
      rw [← hαβ, smul_add, smul_smul, smul_smul, key, div_eq_inv_mul]
      module
  · rintro ⟨t, ht⟩
    have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at ht; exact hw ht
    by_cases ho : ∃ r : K, o = a + r • (b - a)
    · left
      ext z
      rw [mem_dir_iff, lineSet_aff]
      obtain ⟨r, hr⟩ := ho
      constructor
      · rintro ⟨s, rfl⟩
        exact ⟨r + s * t, by rw [ht, hr, smul_smul, add_smul, add_assoc]⟩
      · rintro ⟨s, rfl⟩
        refine ⟨(s - r) / t, ?_⟩
        rw [ht, hr, smul_smul, div_mul_cancel₀ _ ht0, sub_smul]
        abel
    · right
      push Not at ho
      refine ⟨Set.disjoint_left.2 fun z hz1 hz2 => ?_, fun z hz => ?_⟩
      · rw [mem_dir_iff] at hz1
        rw [lineSet_aff] at hz2
        obtain ⟨s, rfl⟩ := hz1
        obtain ⟨r, hr⟩ := hz2
        apply ho (r - s * t)
        rw [sub_smul, ← smul_smul, ← ht]
        rw [← sub_eq_iff_eq_add'] at hr
        rw [← hr]; abel
      · rw [hspan]
        rw [mem_dir_iff] at hz
        obtain ⟨s, rfl⟩ := hz
        simp only [Set.mem_setOf_eq, add_sub_cancel_left]
        refine Submodule.smul_mem _ _ ?_
        rw [ht]
        refine Submodule.smul_mem _ _ ?_
        have : b - a = (b - o) - (a - o) := by abel
        rw [this]
        exact Submodule.sub_mem _ (Submodule.subset_span ⟨b, by simp, rfl⟩)
          (Submodule.subset_span ⟨a, by simp, rfl⟩)

/-- **The plane of two directions.** -/
theorem subset_span_dir_iff (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) (S S' S'' : DirO (AffOnLine (K := K)) o) :
    S''.1 ⊆ spanL (AffOnLine (K := K)) (S.1 ∪ S'.1) ↔
      ∃ s t : K, dirVec S'' = s • dirVec S + t • dirVec S' := by
  have ho : o ∈ S.1 ∪ S'.1 := Or.inl ((mem_dir_iff S o).2 ⟨0, by simp⟩)
  rw [spanL_aff h3 ho]
  have hspan : Submodule.span K ((· - o) '' (S.1 ∪ S'.1)) =
      Submodule.span K {dirVec S, dirVec S'} := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨z, hz | hz, rfl⟩
      · obtain ⟨t, rfl⟩ := (mem_dir_iff S z).1 hz
        simp only [add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · obtain ⟨t, rfl⟩ := (mem_dir_iff S' z).1 hz
        simp only [add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl)
      · exact Submodule.subset_span ⟨o + dirVec S, Or.inl ((mem_dir_iff S _).2 ⟨1, by simp⟩),
          by simp⟩
      · exact Submodule.subset_span ⟨o + dirVec S', Or.inr ((mem_dir_iff S' _).2 ⟨1, by simp⟩),
          by simp⟩
  rw [hspan]
  constructor
  · intro h
    have := h ((mem_dir_iff S'' (o + dirVec S'')).2 ⟨1, by simp⟩)
    simp only [Set.mem_setOf_eq, one_smul, add_sub_cancel_left] at this
    rw [Submodule.mem_span_pair] at this
    obtain ⟨s, t, hst⟩ := this
    exact ⟨s, t, hst.symm⟩
  · rintro ⟨s, t, hst⟩ z hz
    obtain ⟨r, rfl⟩ := (mem_dir_iff S'' z).1 hz
    simp only [Set.mem_setOf_eq, add_sub_cancel_left]
    refine Submodule.smul_mem _ _ ?_
    rw [hst, Submodule.mem_span_pair]
    exact ⟨s, t, rfl⟩

end Dir


section HatIso

variable {K : Type*} [Field K] {k : ℕ} {o : Fin (k + 2) → K}

/-- `x ↦ [1 : x - o]`, `S ↦ [0 : d - o]`. -/
noncomputable def psiHatFun : Hat (AffOnLine (K := K)) o → ℙ K (Fin (k + 3) → K)
  | .inl x => mk K (Fin.cons 1 (x - o)) (cons_one_ne_zero _)
  | .inr S => mk K (Fin.cons 0 (dirVec S)) (cons_zero_ne_zero (dirVec_ne_zero S))

theorem psiHatFun_bijective : Function.Bijective (psiHatFun (K := K) (k := k) (o := o)) := by
  constructor
  · rintro (x | S) (y | S') h <;> simp only [psiHatFun] at h <;> rw [mk_cons_eq_iff] at h
    · obtain ⟨c, hc, hcv⟩ := h
      rw [mul_one] at hc
      rw [hc, one_smul, sub_left_inj] at hcv
      rw [hcv]
    · obtain ⟨c, hc, -⟩ := h
      simp at hc
    · obtain ⟨c, hc, hcv⟩ := h
      rw [mul_one] at hc
      subst hc
      rw [zero_smul] at hcv
      exact absurd hcv.symm (dirVec_ne_zero S)
    · obtain ⟨c, -, hcv⟩ := h
      exact congrArg Sum.inr ((dirO_eq_iff S' S).2 ⟨c, hcv.symm⟩).symm
  · intro p
    induction p using Projectivization.ind with
    | h v hv =>
      have hv' : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
      have hmk : mk K v hv = mk K (Fin.cons (v 0) (Fin.tail v)) (by rwa [← hv']) := by
        congr 1
      by_cases h0 : v 0 = 0
      · have ht : Fin.tail v ≠ 0 := by
          intro ht; apply hv; rw [hv', h0, ht]; ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
        let S : DirO (AffOnLine (K := K)) o := ⟨lineSet _ o (o + Fin.tail v),
          ⟨o + Fin.tail v, by simpa using ht, rfl⟩⟩
        refine ⟨.inr S, ?_⟩
        have hmem : o + Fin.tail v ∈ S.1 := onJ_aff_iff.2 ⟨1, by simp⟩
        obtain ⟨t, htd⟩ := (mem_dir_iff S _).1 hmem
        rw [add_right_inj] at htd
        simp only [psiHatFun]
        rw [hmk]
        refine (mk_cons_eq_iff _ _).2 ⟨t⁻¹, by rw [h0, mul_zero], ?_⟩
        have ht0 : t ≠ 0 := by rintro rfl; rw [zero_smul] at htd; exact ht htd
        rw [htd, smul_smul, inv_mul_cancel₀ ht0, one_smul]
      · refine ⟨.inl (o + (v 0)⁻¹ • Fin.tail v), ?_⟩
        simp only [psiHatFun, add_sub_cancel_left]
        rw [hmk]
        refine (mk_cons_eq_iff _ _).2 ⟨(v 0)⁻¹, by rw [inv_mul_cancel₀ h0], rfl⟩

/-- The isomorphism of the closure with the projective space. -/
noncomputable def psiHat : Hat (AffOnLine (K := K)) o ≃ ℙ K (Fin (k + 3) → K) :=
  Equiv.ofBijective _ psiHatFun_bijective

theorem psiHat_inl (x : Fin (k + 2) → K) :
    psiHat (Sum.inl x : Hat (AffOnLine (K := K)) o) =
      mk K (Fin.cons 1 (x - o)) (cons_one_ne_zero _) := rfl

theorem psiHat_inr (S : DirO (AffOnLine (K := K)) o) :
    psiHat (Sum.inr S : Hat (AffOnLine (K := K)) o) =
      mk K (Fin.cons 0 (dirVec S)) (cons_zero_ne_zero (dirVec_ne_zero S)) := rfl

/-- **The closure of `AG(k + 2, K)` is `PG(k + 2, K)`** (`|K| ≥ 3`). -/
theorem isLineIso_psiHat (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) :
    IsLineIso (LHat (AffOnLine (K := K)) o) OnLine (psiHat (K := K) (k := k) (o := o)) := by
  rintro (a | S) (b | S') (c | S'') hxy <;>
    simp only [LHat, psiHat_inl, psiHat_inr] <;> rw [onLine_cons_iff]
  · rw [onJ_aff_iff]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨1 - t, t, by ring, by module⟩
    · rintro ⟨s, t, h1, h2⟩
      refine ⟨t, ?_⟩
      rw [show s = 1 - t by linear_combination h1] at h2
      have : c = o + ((1 - t) • (a - o) + t • (b - o)) := by rw [h2]; abel
      rw [this]; module
  · have hab : a ≠ b := fun h => hxy (by rw [h])
    rw [parTo_iff h3 hab]
    constructor
    · rintro ⟨t, ht⟩; exact ⟨-t, t, by ring, by rw [ht]; module⟩
    · rintro ⟨s, t, h1, h2⟩
      refine ⟨t, ?_⟩
      rw [show s = -t by linear_combination h1] at h2
      rw [← h2]; module
  · constructor
    · rintro (rfl | hp)
      · exact ⟨1, 0, by ring, by simp⟩
      · by_cases hac : a = c
        · subst hac; exact ⟨1, 0, by ring, by simp⟩
        obtain ⟨t, ht⟩ := (parTo_iff h3 hac S').1 hp
        have ht0 : t ≠ 0 := by
          rintro rfl; rw [zero_smul] at ht; exact dirVec_ne_zero S' ht
        exact ⟨1, t⁻¹, by ring, by rw [ht, smul_smul, inv_mul_cancel₀ ht0]; module⟩
    · rintro ⟨s, t, h1, h2⟩
      rw [show s = 1 by linear_combination h1, one_smul] at h2
      by_cases ht : t = 0
      · left; subst ht; rw [zero_smul, add_zero, sub_left_inj] at h2; exact h2.symm
      · right
        have hac : a ≠ c := by
          intro hac; subst hac
          rw [add_eq_left, smul_eq_zero] at h2
          exact h2.elim ht (dirVec_ne_zero S')
        refine (parTo_iff h3 hac S').2 ⟨t⁻¹, ?_⟩
        have : c - a = t • dirVec S' := by
          rw [← sub_sub_sub_cancel_right c a o, ← h2]; abel
        rw [this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  · constructor
    · rintro rfl; exact ⟨0, 1, by ring, by simp⟩
    · rintro ⟨s, t, h1, h2⟩
      rw [show s = 0 by linear_combination h1, zero_smul, zero_add] at h2
      exact ((dirO_eq_iff S' S'').2 ⟨t, h2.symm⟩).symm
  · constructor
    · rintro (rfl | hp)
      · exact ⟨0, 1, by ring, by simp⟩
      · by_cases hbc : b = c
        · subst hbc; exact ⟨0, 1, by ring, by simp⟩
        obtain ⟨t, ht⟩ := (parTo_iff h3 hbc S).1 hp
        have ht0 : t ≠ 0 := by
          rintro rfl; rw [zero_smul] at ht; exact dirVec_ne_zero S ht
        exact ⟨t⁻¹, 1, by ring, by rw [ht, smul_smul, inv_mul_cancel₀ ht0]; module⟩
    · rintro ⟨s, t, h1, h2⟩
      rw [show t = 1 by linear_combination h1, one_smul] at h2
      by_cases hs : s = 0
      · left; subst hs; rw [zero_smul, zero_add, sub_left_inj] at h2; exact h2.symm
      · right
        have hbc : b ≠ c := by
          intro hbc; subst hbc
          rw [add_eq_right, smul_eq_zero] at h2
          exact h2.elim hs (dirVec_ne_zero S)
        refine (parTo_iff h3 hbc S).2 ⟨s⁻¹, ?_⟩
        have : c - b = s • dirVec S := by
          rw [← sub_sub_sub_cancel_right c b o, ← h2]; abel
        rw [this, smul_smul, inv_mul_cancel₀ hs, one_smul]
  · constructor
    · rintro rfl; exact ⟨1, 0, by ring, by simp⟩
    · rintro ⟨s, t, h1, h2⟩
      rw [show t = 0 by linear_combination h1, zero_smul, add_zero] at h2
      exact ((dirO_eq_iff S S'').2 ⟨s, h2.symm⟩).symm
  · simp
  · rw [subset_span_dir_iff h3]
    constructor
    · rintro ⟨s, t, h⟩; exact ⟨s, t, by ring, h.symm⟩
    · rintro ⟨s, t, -, h⟩; exact ⟨s, t, h.symm⟩

end HatIso
end GaloisGroups.E2E.Geometry

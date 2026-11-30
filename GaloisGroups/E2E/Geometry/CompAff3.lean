import GaloisGroups.E2E.Geometry.CompAff2

/-!
# The affine frame is a frame (affine step 6)

In the affine space `K^{k+2}` (`|K| ≥ 3`, `IsLineIso (LR Lb) AffOnLine ι`), with `o = bs 0`:

* `exists_psi`: there is an equivalence `Ψ : Fin N ≃ PG(k + 2, K)` with `IsLineIso (LR (LHatB Lb o)) OnLine Ψ`,
  `Ψ (ptN a) = [1 : ι a - ι o]`, and `Ψ (dirOf b) = [0 : s (ι b - ι o)]` for some `s ≠ 0` (`b ≠ o`);
* `affE_li`: the representatives of `Ψ (affE i)` are linearly independent;
* hence `(affE, frameU affE)` is a frame of `LHatB` with admissible third points `yfC`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n)

section Model

variable {K : Type} [Field K] [Finite K] {k : ℕ} {ι : Fin n ≃ (Fin (k + 2) → K)}

theorem repPt_spec (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) {b : Fin n} (hb : b ≠ affO bs) :
    isRep Lb (affO bs) (repPt Lb bs b) = true ∧
      lineSet (LR Lb) (affO bs) (repPt Lb bs b) = lineSet (LR Lb) (affO bs) b := by
  obtain ⟨r, hr, hrl⟩ := exists_rep Lb (affO bs) hι hb
  have hrd : r ∈ dirs Lb (affO bs) := (mem_dirs Lb _).2 hr
  have hrb : OnJb Lb (affO bs) b r = true := by
    apply (OnJb_iff Lb _ _ _).2
    have : r ∈ lineSet (LR Lb) (affO bs) r := (OnJb_iff Lb _ r r).1 (by simp [OnJb])
    rw [hrl] at this
    exact this
  unfold repPt
  rcases hf : (dirs Lb (affO bs)).find? fun r => OnJb Lb (affO bs) b r with _ | r'
  · exfalso
    have := List.find?_eq_none.1 hf r hrd
    simp [hrb] at this
  · have hr'd := List.mem_of_find?_eq_some hf
    have hr'b : OnJb Lb (affO bs) b r' = true := by simpa using List.find?_some hf
    have hr' : isRep Lb (affO bs) r' = true := (mem_dirs Lb _).1 hr'd
    have hr'o : r' ≠ affO bs := by
      simp only [isRep, decide_eq_true_eq] at hr'; exact hr'.1
    have hline : lineSet (LR Lb) (affO bs) r' = lineSet (LR Lb) (affO bs) b :=
      lineSet_eq_of_mem Lb _ hι ((OnJb_iff Lb _ _ _).1 hr'b) hr'o
    have : r' = r := rep_unique Lb _ hr' hr (hline.trans hrl.symm)
    subst this
    exact ⟨hr', hline⟩

/-- **The model of the computed closure.** -/
theorem exists_psi (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1) (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι) :
    ∃ (φ : Hat (LR Lb) (affO bs) ≃ Fin (hatN Lb (affO bs)))
      (Ψ : Fin (hatN Lb (affO bs)) ≃ ℙ K (Fin (k + 3) → K)),
      IsLineIso (LHat (LR Lb) (affO bs)) (LR (LHatB Lb (affO bs))) φ ∧
      (∀ a, φ (Sum.inl a) = ptN Lb bs a) ∧
      (∀ b, b ≠ affO bs → ∃ S : DirO (LR Lb) (affO bs), φ (Sum.inr S) = dirOf Lb bs b ∧ b ∈ S.1) ∧
      Ψ = φ.symm.trans ((hι.hatMap (affO bs)).trans (psiHat (o := ι (affO bs)))) ∧
      IsLineIso (LR (LHatB Lb (affO bs))) OnLine Ψ ∧
      (∀ a, Ψ (ptN Lb bs a) = mk K (Fin.cons 1 (ι a - ι (affO bs))) (cons_one_ne_zero _)) ∧
      (∀ b, b ≠ affO bs → ∃ s : K, s ≠ 0 ∧ ∃ hv : (Fin.cons 0 (s • (ι b - ι (affO bs))) :
          Fin (k + 3) → K) ≠ 0, Ψ (dirOf Lb bs b) = mk K _ hv) := by
  classical
  obtain ⟨φ, hφpt, hφdir, hφiso⟩ := exists_hatEquiv Lb (affO bs) hι
  have hΦ : IsLineIso (LHat (LR Lb) (affO bs)) OnLine
      ((hι.hatMap (affO bs)).trans (psiHat (o := ι (affO bs)))) :=
    (hι.isLineIso_hat (affO bs)).trans (isLineIso_psiHat h3)
  have hφdir' : ∀ b, b ≠ affO bs → ∃ S : DirO (LR Lb) (affO bs), φ (Sum.inr S) = dirOf Lb bs b ∧ b ∈ S.1 := by
    intro b hb
    set S : DirO (LR Lb) (affO bs) := ⟨lineSet (LR Lb) (affO bs) b, b, hb, rfl⟩ with hSdef
    obtain ⟨r, hr, hrl, hdec⟩ := hφdir S
    obtain ⟨hrep, hrepl⟩ := repPt_spec Lb bs hι hb
    have hrr : r = repPt Lb bs b := rep_unique Lb _ hr hrep (hrl.trans hrepl.symm)
    have hmem : repPt Lb bs b ∈ dirs Lb (affO bs) := (mem_dirs Lb _).2 hrep
    refine ⟨S, ?_, (OnJb_iff Lb (affO bs) b b).1 (by simp [OnJb])⟩
    apply decode_inj
    rw [hdec, hrr]
    unfold dirOf
    rw [dif_pos hmem]
    exact (decode_dirIndex Lb _ hmem).symm
  refine ⟨φ, φ.symm.trans ((hι.hatMap (affO bs)).trans (psiHat (o := ι (affO bs)))), hφiso,
    fun a => Fin.ext (hφpt a), hφdir', rfl,
    hφiso.symm.trans hΦ, fun a => ?_, fun b hb => ?_⟩
  · have : φ (Sum.inl a) = ptN Lb bs a := Fin.ext (hφpt a)
    rw [Equiv.trans_apply, ← this, Equiv.symm_apply_apply, Equiv.trans_apply]
    rfl
  · set S : DirO (LR Lb) (affO bs) := ⟨lineSet (LR Lb) (affO bs) b, b, hb, rfl⟩ with hSdef
    obtain ⟨r, hr, hrl, hdec⟩ := hφdir S
    obtain ⟨hrep, hrepl⟩ := repPt_spec Lb bs hι hb
    have hrr : r = repPt Lb bs b := rep_unique Lb _ hr hrep (hrl.trans hrepl.symm)
    have hmem : repPt Lb bs b ∈ dirs Lb (affO bs) := (mem_dirs Lb _).2 hrep
    have hφS : φ (Sum.inr S) = dirOf Lb bs b := by
      apply decode_inj
      rw [hdec, hrr]
      unfold dirOf
      rw [dif_pos hmem]
      exact (decode_dirIndex Lb _ hmem).symm
    set S' := hι.dirMap (affO bs) S with hS'
    have hbS : b ∈ S.1 := (OnJb_iff Lb (affO bs) b b).1 (by simp [OnJb])
    have hbS' : ι b ∈ S'.1 := ⟨b, hbS, rfl⟩
    obtain ⟨t, ht⟩ := (mem_dir_iff S' (ι b)).1 hbS'
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hb
      apply ι.injective
      simpa using ht
    have hv : dirVec S' = t⁻¹ • (ι b - ι (affO bs)) := by
      rw [ht]; simp [smul_smul, inv_mul_cancel₀ ht0]
    refine ⟨t⁻¹, inv_ne_zero ht0, ?_, ?_⟩
    · rw [← hv]; exact cons_zero_ne_zero (dirVec_ne_zero S')
    · rw [Equiv.trans_apply, ← hφS, Equiv.symm_apply_apply, Equiv.trans_apply]
      show psiHat (Sum.inr S') = _
      rw [psiHat_inr]
      exact mk_congr _ _ (by rw [hv])

/-- The linear map `v ↦ (0, v)`. -/
def consZeroL : (Fin (k + 2) → K) →ₗ[K] (Fin (k + 3) → K) where
  toFun v := Fin.cons 0 v
  map_add' v w := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' c v := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem consZeroL_inj : LinearMap.ker (consZeroL (K := K) (k := k)) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro v hv
  funext j
  have := congrFun hv j.succ
  simpa [consZeroL] using this

/-- **The representatives of the frame are linearly independent.** -/
theorem affE_li (hw : LinearIndependent K (fun i : Fin (k + 2) => ι (bs (i.1 + 1)) - ι (bs 0)))
    (Ψ : Fin (hatN Lb (affO bs)) ≃ ℙ K (Fin (k + 3) → K))
    (hΨ1 : ∀ a, Ψ (ptN Lb bs a) = mk K (Fin.cons 1 (ι a - ι (affO bs))) (cons_one_ne_zero _))
    (hΨ2 : ∀ b, b ≠ affO bs → ∃ s : K, s ≠ 0 ∧ ∃ hv : (Fin.cons 0 (s • (ι b - ι (affO bs))) :
          Fin (k + 3) → K) ≠ 0, Ψ (dirOf Lb bs b) = mk K _ hv) :
    LinearIndependent K (fun i => (Ψ (affE Lb bs k i)).rep) := by
  set w : Fin (k + 2) → (Fin (k + 2) → K) := fun i => ι (bs (i.1 + 1)) - ι (bs 0) with hwdef
  set V : Fin (k + 3) → (Fin (k + 3) → K) :=
    Fin.cons (Fin.cons 1 0) (fun j => Fin.cons 0 (w j)) with hV
  have hVli : LinearIndependent K V := by
    rw [hV, linearIndependent_finCons]
    refine ⟨?_, ?_⟩
    · have := hw.map' consZeroL consZeroL_inj
      exact this
    · intro hmem
      have : (Fin.cons 1 0 : Fin (k + 3) → K) ∈ LinearMap.ker (LinearMap.proj (R := K)
          (φ := fun _ : Fin (k + 3) => K) 0) := by
        refine (Submodule.span_le.2 ?_) hmem
        rintro _ ⟨j, rfl⟩
        simp [LinearMap.mem_ker]
      simp [LinearMap.mem_ker] at this
  have hrep : ∀ i, ∃ c : K, c ≠ 0 ∧ (Ψ (affE Lb bs k i)).rep = c • V i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 : affE Lb bs k (0 : Fin (k + 3)) = ptN Lb bs (affO bs) := by simp [affE, i0]
      rw [h0, hΨ1]
      obtain ⟨c, hc, h⟩ := rep_eq_smul (K := K) (cons_one_ne_zero (ι (affO bs) - ι (affO bs)) :
        (Fin.cons 1 (ι (affO bs) - ι (affO bs)) : Fin (k + 3) → K) ≠ 0)
      exact ⟨c, hc, by rw [h]; simp [hV]⟩
    · have hne : bs (j.1 + 1) ≠ affO bs := by
        intro h
        apply hw.ne_zero j
        simp [hwdef, affO, h]
      have h0 : affE Lb bs k j.succ = dirOf Lb bs (bs (j.1 + 1)) := by
        simp [affE, i0, Fin.succ_ne_zero]
      rw [h0]
      obtain ⟨s, hs, hv, hΨ⟩ := hΨ2 _ hne
      rw [hΨ]
      obtain ⟨c, hc, h⟩ := rep_eq_smul (K := K) hv
      refine ⟨c * s, mul_ne_zero hc hs, ?_⟩
      rw [h]
      simp only [hV, Fin.cons_succ]
      ext l
      refine Fin.cases ?_ (fun l' => ?_) l
      · simp
      · simp only [hwdef, affO]
        simp only [Fin.cons_succ, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        ring
  choose c hc hcV using hrep
  have : (fun i => (Ψ (affE Lb bs k i)).rep) = (fun i => Units.mk0 (c i) (hc i)) • V :=
    funext fun i => by simpa using hcV i
  rw [this]
  exact hVli.units_smul _

theorem affFrame_ok (h3 : ∃ μ : K, μ ≠ 0 ∧ μ ≠ 1)
    (hι : IsLineIso (LR Lb) (AffOnLine (K := K)) ι)
    (hw : LinearIndependent K (fun i : Fin (k + 2) => ι (bs (i.1 + 1)) - ι (bs 0))) :
    ∃ Ψ : Fin (hatN Lb (affO bs)) ≃ ℙ K (Fin (k + 3) → K),
      IsLineIso (LR (LHatB Lb (affO bs))) OnLine Ψ ∧
      IsFrame (LR (LHatB Lb (affO bs))) (affE Lb bs k) (frameU (LHatB Lb (affO bs)) (affE Lb bs k)) ∧
      ThirdPts (LR (LHatB Lb (affO bs))) (affE Lb bs k) (yfC (LHatB Lb (affO bs)) (affE Lb bs k)) := by
  obtain ⟨φ, Ψ, -, -, -, -, hΨ, hΨ1, hΨ2⟩ := exists_psi Lb bs h3 hι (k := k)
  have hli := affE_li Lb bs hw Ψ hΨ1 hΨ2
  exact ⟨Ψ, hΨ, isFrame_of_li _ hΨ _ hli, thirdPts_of_li _ hΨ _ hli⟩

end Model

end GaloisGroups.E2E.Geometry
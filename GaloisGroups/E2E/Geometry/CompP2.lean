import GaloisGroups.E2E.Geometry.CompP1
import GaloisGroups.E2E.Geometry.CompPerm
import GaloisGroups.E2E.Geometry.CompFrameC

/-!
# Table vectors and label permutations (computable layer, step 7)

For a Boolean line relation `Lb` on `Fin n` (`n ≠ 0`) and a dimension `k + 3`, with the greedy frame
`Eg`, `Ug`, `Yg` (`CompFrame`):

* `cvec x : Fin (k + 3) → Fin n`: the coordinates of the label `x`, points of the base line
  (`coordWithC`);
* `addP`, `mulP`: von Staudt's operations on the base line; `zeroP = e_0`;
* `baseList`: the points of the base line other than `e_1` (the elements of the computed field);
* `projEqV v w`: `w = s v` for a base point `s ≠ 0` (a search over `baseList`);
* `labelOf w`: the first label whose coordinates are proportional to `w`;
* `permV F`: the permutation `x ↦ labelOf (F (cvec x))` (`permOfFun`).

`PData` collects the facts about the computed table in the model (`exists_pdata`): a field isomorphism
`σ` of the base line with `K` and the coordinatization `ι : Ω ≃ ℙ K V` with `ι x = [σ ∘ cvec x]`, such
that `ι⁻¹ PSL ι = ψ⁻¹ PSL ψ` and `ι⁻¹ PΓL ι = ψ⁻¹ PΓL ψ`.

Uncharged local work: `projEqV`: `|baseList| · d` table operations; `labelOf`: `n` calls of `projEqV`;
`permV`: `n` calls of `labelOf`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) {k : ℕ} (F : FrameC n k)

/-- The coordinates of the label `x`. -/
def cvec (x : Fin n) : Fin (k + 3) → Fin n := coordWithC Lb (F.e) (F.u) (F.yf) x

/-- Von Staudt addition on the base line. -/
def addP (a b : Fin n) : Fin n := vsAddC Lb (F.e) (F.u) a b

/-- Von Staudt multiplication on the base line. -/
def mulP (a b : Fin n) : Fin n := vsMulC Lb (F.e) (F.u) a b

/-- The zero of the base line. -/
def zeroP : Fin n := F.e (i0 k)

/-- The one of the base line. -/
def oneP : Fin n := F.u (i1 k)

/-- The elements of the base line field. -/
def baseList : List (Fin n) :=
  (List.finRange n).filter fun z =>
    OnJb Lb (F.e (i0 k)) (F.e (i1 k)) z && decide (z ≠ F.e (i1 k))

/-- Scalar multiple of a coordinate vector. -/
def scaleV (s : Fin n) (v : Fin (k + 3) → Fin n) : Fin (k + 3) → Fin n := fun i => mulP Lb F s (v i)

/-- `w` is a nonzero scalar multiple of `v`. -/
def projEqV (v w : Fin (k + 3) → Fin n) : Bool :=
  (baseList Lb F).any fun s => decide (s ≠ zeroP F) && decide (scaleV Lb F s v = w)

/-- The first label whose coordinates are proportional to `w`. -/
def labelOf (w : Fin (k + 3) → Fin n) : Fin n :=
  ((List.finRange n).find? fun y => projEqV Lb F (cvec Lb F y) w).getD dflt

/-- The permutation induced by a map of coordinate vectors. -/
def permV (Op : (Fin (k + 3) → Fin n) → (Fin (k + 3) → Fin n)) : Perm (Fin n) :=
  permOfFun fun x => labelOf Lb F (Op (cvec Lb F x))

theorem mem_baseList {z : Fin n} :
    z ∈ baseList Lb F ↔ OnBase (LR Lb) (F.e) z := by
  simp [baseList, OnBase, OnJb_iff]

/-- σ ∘ · of a vector of base points. -/
def sv {K : Type} {k : ℕ} (σ : Fin n → K) (v : Fin (k + 3) → Fin n) : Fin (k + 3) → K := fun i => σ (v i)

/-- The facts about the computed table in the model. -/
structure PData {K : Type} [Field K] (σ : Fin n → K) (ι : Fin n ≃ ℙ K (Fin (k + 3) → K)) : Prop where
  base : ∀ x i, OnBase (LR Lb) (F.e) (cvec Lb F x i)
  closed : ∀ a b, OnBase (LR Lb) (F.e) a → OnBase (LR Lb) (F.e) b →
    OnBase (LR Lb) (F.e) (addP Lb F a b) ∧ OnBase (LR Lb) (F.e) (mulP Lb F a b)
  add : ∀ a b, OnBase (LR Lb) (F.e) a → OnBase (LR Lb) (F.e) b →
    σ (addP Lb F a b) = σ a + σ b
  mul : ∀ a b, OnBase (LR Lb) (F.e) a → OnBase (LR Lb) (F.e) b →
    σ (mulP Lb F a b) = σ a * σ b
  zero : σ (zeroP F) = 0
  zeroB : OnBase (LR Lb) (F.e) (zeroP F)
  one : σ (oneP F) = 1
  oneB : OnBase (LR Lb) (F.e) (oneP F)
  inj : ∀ s t, OnBase (LR Lb) (F.e) s → OnBase (LR Lb) (F.e) t → σ s = σ t → s = t
  surj : ∀ c : K, ∃ s, OnBase (LR Lb) (F.e) s ∧ σ s = c
  coord : ∀ x, ∃ hc : sv σ (cvec Lb F x) ≠ 0, ι x = mk K _ hc

variable {Lb} {F}

section Model

variable {K : Type} [Field K] {σ : Fin n → K} {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)}

theorem scaleV_entry_base (D : PData Lb F σ ι) {s : Fin n} (hs : OnBase (LR Lb) (F.e) s)
    {v : Fin (k + 3) → Fin n} (hv : ∀ i, OnBase (LR Lb) (F.e) (v i)) (i : Fin (k + 3)) :
    OnBase (LR Lb) (F.e) (scaleV Lb F s v i) := (D.closed _ _ hs (hv i)).2

/-- `σ ∘ ·` of a vector of base points. -/

theorem sv_scaleV (D : PData Lb F σ ι) {s : Fin n} (hs : OnBase (LR Lb) (F.e) s)
    {v : Fin (k + 3) → Fin n} (hv : ∀ i, OnBase (LR Lb) (F.e) (v i)) :
    sv σ (scaleV Lb F s v) = σ s • sv σ v := by
  funext i
  exact D.mul _ _ hs (hv i)

/-- **`projEqV` is proportionality.** -/
theorem projEqV_iff (D : PData Lb F σ ι) {v w : Fin (k + 3) → Fin n}
    (hv : ∀ i, OnBase (LR Lb) (F.e) (v i)) (hw : ∀ i, OnBase (LR Lb) (F.e) (w i)) :
    projEqV Lb F v w = true ↔ ∃ c : K, c ≠ 0 ∧ sv σ w = c • sv σ v := by
  unfold projEqV
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨s, hs, hs0, hsw⟩
    have hsB := (mem_baseList Lb F).1 hs
    refine ⟨σ s, fun h0 => hs0 (D.inj _ _ hsB D.zeroB (h0.trans D.zero.symm)), ?_⟩
    rw [← hsw, sv_scaleV D hsB hv]
  · rintro ⟨c, hc, hcw⟩
    obtain ⟨s, hsB, hsc⟩ := D.surj c
    refine ⟨s, (mem_baseList Lb F).2 hsB, fun h => hc ?_, ?_⟩
    · rw [← hsc, h, D.zero]
    · funext i
      have h1 : σ (scaleV Lb F s v i) = σ (w i) := by
        have := congrFun (sv_scaleV D hsB hv) i
        have h2 := congrFun hcw i
        simp only [sv, Pi.smul_apply, smul_eq_mul] at this h2
        rw [this, h2, hsc]
      exact D.inj _ _ (scaleV_entry_base D hsB hv i) (hw i) h1

theorem sv_ne_zero_iff_mk (a b : Fin (k + 3) → K) (ha : a ≠ 0) (hb : b ≠ 0) :
    mk K a ha = mk K b hb ↔ ∃ c : K, c ≠ 0 ∧ b = c • a := by
  rw [mk_eq_mk_iff' K a b ha hb]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c⁻¹, ?_, ?_⟩
    · intro h0
      rw [inv_eq_zero] at h0
      subst h0
      simp at hc
      exact ha hc.symm
    · rw [← hc, smul_smul, inv_mul_cancel₀, one_smul]
      rintro rfl
      simp at hc
      exact ha hc.symm
  · rintro ⟨c, hc, rfl⟩
    refine ⟨c⁻¹, ?_⟩
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **The label with the given coordinates.** -/
theorem labelOf_spec (D : PData Lb F σ ι) {w : Fin (k + 3) → Fin n}
    (hw : ∀ i, OnBase (LR Lb) (F.e) (w i)) (hc : sv σ w ≠ 0) :
    ι (labelOf Lb F w) = mk K (sv σ w) hc := by
  classical
  set y₀ := ι.symm (mk K (sv σ w) hc) with hy₀
  obtain ⟨hc0, hι0⟩ := D.coord y₀
  have hy0 : ι y₀ = mk K (sv σ w) hc := Equiv.apply_symm_apply _ _
  have hq : projEqV Lb F (cvec Lb F y₀) w = true := by
    rw [projEqV_iff D (D.base y₀) hw]
    have : mk K (sv σ (cvec Lb F y₀)) hc0 = mk K (sv σ w) hc := by rw [← hι0, hy0]
    exact (sv_ne_zero_iff_mk _ _ hc0 hc).1 this
  unfold labelOf
  rcases hf : (List.finRange n).find? fun y => projEqV Lb F (cvec Lb F y) w with _ | y
  · exfalso
    have := List.find?_eq_none.1 hf y₀ (List.mem_finRange y₀)
    simp [hq] at this
  · have hy := List.find?_some hf
    rw [projEqV_iff D (D.base y) hw] at hy
    obtain ⟨hcy, hιy⟩ := D.coord y
    show ι y = _
    rw [hιy]
    exact (sv_ne_zero_iff_mk _ _ hcy hc).2 (by simpa using hy)

end Model

section Exists

variable {K : Type} [Field K] [Finite K]

theorem eg_ne (hfr : IsFrame (LR Lb) (F.e) (F.u)) : F.e (i0 k) ≠ F.e (i1 k) := by
  intro h
  apply hfr.indep (i0 k)
  rw [h]
  exact subset_spanL _ ⟨i1 k, (i01 k).symm, rfl⟩

/-- **The model of the computed table**: for `PG(d - 1, K)` the computed tables of the greedy frame are
those of a field isomorphic to `K`, with coordinatization `ι` and the same `PSL`, `PΓL`. -/
theorem pdata_of_table (ψ : Fin n ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso (LR Lb) OnLine ψ)
    (hfr : IsFrame (LR Lb) F.e F.u) (hyf : ThirdPts (LR Lb) F.e F.yf) {σ : Fin n → K}
    (hσ : IsTableIso (LR Lb) F.e F.u σ) :
    ∃ (ι : Fin n ≃ ℙ K (Fin (k + 3) → K)), PData Lb F σ ι ∧
      tr ι.symm (PSL K (Fin (k + 3) → K)) = tr ψ.symm (PSL K (Fin (k + 3) → K)) ∧
      tr ι.symm (PGammaL K (Fin (k + 3) → K)) = tr ψ.symm (PGammaL K (Fin (k + 3) → K)) := by
  obtain ⟨ρ, g, hvec, hbase, hzero, hone, hinj, hclosed⟩ := coordMap_data ψ hψ hfr hyf hσ
  refine ⟨(ψ.trans (projPerm g).symm).trans (pmap ρ (k + 3)), ⟨?_, ?_, ?_, ?_, hzero, ?_, hone, ?_, hinj, ?_, ?_⟩, ?_, ?_⟩
  · intro x i
    have := hbase x i
    rwa [← coordWithC_eq Lb] at this
  · intro a b ha hb
    have := hclosed a b ha hb
    rwa [← vsAddC_eq, ← vsMulC_eq] at this
  · intro a b ha hb
    have := hσ.add a b ha hb
    rwa [← vsAddC_eq] at this
  · intro a b ha hb
    have := hσ.mul a b ha hb
    rwa [← vsMulC_eq] at this
  · exact ⟨onJ_left _ _, eg_ne hfr⟩
  · have h := (hfr.unit (i1 k) (i01 k).symm)
    exact ⟨h.1, h.2.2⟩
  · intro c
    obtain ⟨z, hz, hzc⟩ := hσ.bij.surjOn (Set.mem_univ c)
    exact ⟨z, hz, hzc⟩
  · intro x
    obtain ⟨c, hc, hv, hmk⟩ := hvec x
    have hv' : sv σ (cvec Lb F x) = vmap ρ (k + 3) c := by
      funext i
      have := congrFun hv i
      simpa [sv, cvec, coordWithC_eq] using this
    have hne : sv σ (cvec Lb F x) ≠ 0 := by rw [hv']; exact vmap_ne_zero ρ _ hc
    refine ⟨hne, ?_⟩
    show pmap ρ (k + 3) ((ψ.trans (projPerm g).symm) x) = _
    rw [← hmk, pmap_mk]
    exact mk_congr _ _ hv'.symm
  · have hs : ((ψ.trans (projPerm g).symm).trans (pmap ρ (k + 3))).symm =
        (pmap ρ (k + 3)).symm.trans ((projPerm g).trans ψ.symm) := Equiv.ext fun x => rfl
    rw [hs, ← tr_trans, ← tr_trans, ← (tr_eq_iff).1 (tr_pmap_PSL ρ (k + 3)), tr_projPerm_PSL]
  · have hs : ((ψ.trans (projPerm g).symm).trans (pmap ρ (k + 3))).symm =
        (pmap ρ (k + 3)).symm.trans ((projPerm g).trans ψ.symm) := Equiv.ext fun x => rfl
    rw [hs, ← tr_trans, ← tr_trans, ← (tr_eq_iff).1 (tr_pmap_PGammaL ρ (k + 3)),
      tr_projPerm_PGammaL]

/-- Existence of a table isomorphism and the model of the computed table. -/
theorem exists_pdata (ψ : Fin n ≃ ℙ K (Fin (k + 3) → K)) (hψ : IsLineIso (LR Lb) OnLine ψ)
    (hfr : IsFrame (LR Lb) F.e F.u) (hyf : ThirdPts (LR Lb) F.e F.yf) :
    ∃ (σ : Fin n → K) (ι : Fin n ≃ ℙ K (Fin (k + 3) → K)), PData Lb F σ ι ∧
      tr ι.symm (PSL K (Fin (k + 3) → K)) = tr ψ.symm (PSL K (Fin (k + 3) → K)) ∧
      tr ι.symm (PGammaL K (Fin (k + 3) → K)) = tr ψ.symm (PGammaL K (Fin (k + 3) → K)) := by
  obtain ⟨σ, hσ⟩ := exists_tableIso ψ hψ hfr (RingEquiv.refl K)
  obtain ⟨ι, hD, h1, h2⟩ := pdata_of_table ψ hψ hfr hyf hσ
  exact ⟨σ, ι, hD, h1, h2⟩

end Exists

end GaloisGroups.E2E.Geometry
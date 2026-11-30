import GaloisGroups.E2E.Geometry.CompP2
import GaloisGroups.E2E.Geometry.PGen1

/-!
# Operations on coordinate vectors and their model counterparts (computable layer, step 8)

Computable maps of coordinate vectors (`opElem`, `opDiag`, `opPow`) built from von Staudt's table
operations, and `permV_eq`: if `σ ∘ F v = M (σ ∘ v)` for `M ∈ ΓL(K^d)`, then the label permutation
`permV F` is `ι⁻¹ ∘ (induced permutation of M) ∘ ι`. The three families of maps:

* `opElem i j a`: the elementary transvection `x ↦ x + a x_j e_i` (`opElem_corr`);
* `opDiag i a`: the diagonal map `x_i ↦ a x_i` (`opDiag_corr`);
* `opPow m`: the coordinatewise power `x ↦ x^m` (`opPow_corr`, with `m = p` the characteristic).

Uncharged local work: each map is a constant number of table operations per coordinate.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) {k : ℕ} (F : FrameC n k)

/-- `x ↦ x + a x_j e_i` on coordinate vectors. -/
def opElem (i j : Fin (k + 3)) (a : Fin n) (v : Fin (k + 3) → Fin n) : Fin (k + 3) → Fin n :=
  Function.update v i (addP Lb F (v i) (mulP Lb F a (v j)))

/-- `x_i ↦ a x_i` on coordinate vectors. -/
def opDiag (i : Fin (k + 3)) (a : Fin n) (v : Fin (k + 3) → Fin n) : Fin (k + 3) → Fin n :=
  Function.update v i (mulP Lb F a (v i))

/-- The `m`-th power in the base line field. -/
def powP (a : Fin n) : ℕ → Fin n
  | 0 => oneP F
  | m + 1 => mulP Lb F (powP a m) a

/-- `x ↦ x^m` on coordinate vectors. -/
def opPow (m : ℕ) (v : Fin (k + 3) → Fin n) : Fin (k + 3) → Fin n := fun i => powP Lb F (v i) m

/-- `m · 1` in the base line field. -/
def natP : ℕ → Fin n
  | 0 => zeroP F
  | m + 1 => addP Lb F (natP m) (oneP F)

/-- The characteristic: the least `m > 0` with `m · 1 = 0`. -/
def charT : ℕ :=
  ((List.range (n + 1)).find? fun m => decide (0 < m ∧ natP Lb F m = zeroP F)).getD 0

variable {Lb} {F}

section Model

variable {K : Type} [Field K] [Finite K] {σ : Fin n → K} {ι : Fin n ≃ ℙ K (Fin (k + 3) → K)}

/-- **Label permutations of semilinear maps.** -/
theorem permV_eq (D : PData Lb F σ ι) (M : Perm (Fin (k + 3) → K))
    (hM : M ∈ GammaL K (Fin (k + 3) → K)) (Op : (Fin (k + 3) → Fin n) → (Fin (k + 3) → Fin n))
    (hF : ∀ x, (∀ i, OnBase (LR Lb) (F.e) (Op (cvec Lb F x) i)) ∧
      sv σ (Op (cvec Lb F x)) = M (sv σ (cvec Lb F x))) :
    permV Lb F Op = ι.symm.permCongr (projHom K (Fin (k + 3) → K) ⟨M, hM⟩) := by
  have hf : ∀ x, ι (labelOf Lb F (Op (cvec Lb F x))) =
      projHom K (Fin (k + 3) → K) ⟨M, hM⟩ (ι x) := by
    intro x
    obtain ⟨hc, hι⟩ := D.coord x
    have hne : sv σ (Op (cvec Lb F x)) ≠ 0 := by
      rw [(hF x).2]
      intro h0
      apply hc
      have := (M : Perm _).injective (h0.trans (GammaL_map_zero K _ hM).symm)
      exact this
    rw [labelOf_spec D (hF x).1 hne, hι]
    show _ = GaloisGroups.E2E.projPerm ⟨M, hM⟩ (mk K _ hc)
    rw [GaloisGroups.E2E.projPerm_mk ⟨M, hM⟩ _ hc (by rw [← (hF x).2]; exact hne)]
    exact mk_congr _ _ (hF x).2
  have hinj : Function.Injective fun x => labelOf Lb F (Op (cvec Lb F x)) := fun x y h => by
    have h1 := hf x
    have h2 := hf y
    simp only at h
    rw [h] at h1
    exact ι.injective ((projHom K (Fin (k + 3) → K) ⟨M, hM⟩).injective (h1.symm.trans h2))
  refine Equiv.ext fun x => ?_
  unfold permV
  rw [permOfFun_apply hinj]
  simp only [Equiv.permCongr_apply, Equiv.symm_symm]
  rw [← hf x, Equiv.symm_apply_apply]
theorem base_update (D : PData Lb F σ ι) {v : Fin (k + 3) → Fin n}
    (hv : ∀ i, OnBase (LR Lb) (F.e) (v i)) (i : Fin (k + 3)) {b : Fin n}
    (hb : OnBase (LR Lb) (F.e) b) (i' : Fin (k + 3)) :
    OnBase (LR Lb) (F.e) (Function.update v i b i') := by
  by_cases h : i' = i
  · subst h; rw [Function.update_self]; exact hb
  · rw [Function.update_of_ne h]; exact hv i'

/-- **Elementary transvections.** -/
theorem opElem_corr (D : PData Lb F σ ι) {i j : Fin (k + 3)} (hij : i ≠ j) {a : Fin n}
    (ha : OnBase (LR Lb) (F.e) a) (x : Fin n) :
    (∀ i', OnBase (LR Lb) (F.e) (opElem Lb F i j a (cvec Lb F x) i')) ∧
      sv σ (opElem Lb F i j a (cvec Lb F x)) =
        elemTransv K (k + 3) hij (σ a) (sv σ (cvec Lb F x)) := by
  have hv := D.base x
  have h1 := (D.closed a _ ha (hv j)).2
  have h2 := D.closed _ _ (hv i) (D.closed a _ ha (hv j)).2
  refine ⟨fun i' => base_update D hv i h2.1 i', ?_⟩
  funext k'
  rw [elemTransv_apply_coord]
  by_cases h : k' = i
  · subst h
    simp only [sv, opElem, Function.update_self, if_true]
    rw [D.add _ _ (hv _) h1, D.mul _ _ ha (hv j)]
  · simp [sv, opElem, Function.update_of_ne h, h]

/-- **Diagonal maps.** -/
theorem opDiag_corr (D : PData Lb F σ ι) (i : Fin (k + 3)) {a : Fin n}
    (ha : OnBase (LR Lb) (F.e) a) (ha0 : σ a ≠ 0) (x : Fin n) :
    (∀ i', OnBase (LR Lb) (F.e) (opDiag Lb F i a (cvec Lb F x) i')) ∧
      sv σ (opDiag Lb F i a (cvec Lb F x)) = dgPerm i (Units.mk0 (σ a) ha0) (sv σ (cvec Lb F x)) := by
  have hv := D.base x
  have h1 := (D.closed a _ ha (hv i)).2
  refine ⟨fun i' => base_update D hv i h1 i', ?_⟩
  funext k'
  show _ = dgLin i (Units.mk0 (σ a) ha0) (sv σ (cvec Lb F x)) k'
  rw [dgLin_apply]
  by_cases h : k' = i
  · subst h
    simp only [sv, opDiag, Function.update_self, if_true]
    rw [D.mul _ _ ha (hv _)]
    rfl
  · simp [sv, opDiag, Function.update_of_ne h, h]

theorem powP_base (D : PData Lb F σ ι) {a : Fin n} (ha : OnBase (LR Lb) (F.e) a) (m : ℕ) :
    OnBase (LR Lb) (F.e) (powP Lb F a m) ∧ σ (powP Lb F a m) = σ a ^ m := by
  induction m with
  | zero => exact ⟨D.oneB, by simpa [powP] using D.one⟩
  | succ m ih =>
    refine ⟨(D.closed _ _ ih.1 ha).2, ?_⟩
    show σ (mulP Lb F (powP Lb F a m) a) = _
    rw [D.mul _ _ ih.1 ha, ih.2, pow_succ]

/-- **Coordinatewise powers.** -/
theorem opPow_corr (D : PData Lb F σ ι) (m : ℕ) (x : Fin n) :
    (∀ i', OnBase (LR Lb) (F.e) (opPow Lb F m (cvec Lb F x) i')) ∧
      sv σ (opPow Lb F m (cvec Lb F x)) = fun i => (sv σ (cvec Lb F x) i) ^ m := by
  have hv := D.base x
  exact ⟨fun i' => (powP_base D (hv i') m).1, funext fun i => (powP_base D (hv i) m).2⟩

end Model

end GaloisGroups.E2E.Geometry
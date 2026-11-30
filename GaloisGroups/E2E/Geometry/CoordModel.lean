import GaloisGroups.E2E.Geometry.Coordinates

/-!
# Coordinates of the standard frame (Lemma 4.7, steps 4 and 5, in the model)

In `ℙ(K^d)`, `d = k + 3`, with the standard frame `E i = [e_i]`, `U j = [e_0 + e_j]` and the points
`P t = [e_0 + t e_1]` of the base line:

* `mem_H0_std`: `x ∈ H0 ↔ x_0 = 0`;
* `projC_std`: for `x_0 ≠ 0`, the projection of `x` onto `E_0 E_j` is `[x_0 e_0 + x_j e_j]`;
* `center_std`: `center j = [e_j - e_1]`;
* `ratio_std`: for `x_0 ≠ 0` and `j ≠ 0`, `ratio j x = P(x_j / x_0)`;
* `coordWith_std`: for every admissible choice of third points `yf`, the computed coordinates of
  `x` are `P(c_i)` for a coordinate vector `c` of `x`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups Projectivization

open scoped LinearAlgebra.Projectivization

section Spans

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem iSup_le_ker {S : Set (ℙ K V)} (φ : V →ₗ[K] K) (h : ∀ s ∈ S, φ s.rep = 0) :
    (⨆ s ∈ S, s.submodule) ≤ LinearMap.ker φ := by
  refine iSup₂_le fun s hs => ?_
  rw [submodule_eq s, Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
  exact h s hs

theorem mem_iSup_of_mem' {S : Set (ℙ K V)} {s : ℙ K V} (hs : s ∈ S) {v : V}
    (hv : v ∈ s.submodule) : v ∈ ⨆ s ∈ S, s.submodule :=
  (le_iSup₂ (f := fun s (_ : s ∈ S) => s.submodule) s hs) hv

theorem rep_eq_smul {v : V} (hv : v ≠ 0) : ∃ c : K, c ≠ 0 ∧ (mk K v hv).rep = c • v := by
  have := mk_rep (mk K v hv)
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' K _ _ (rep_ne_zero _) hv).1 this
  refine ⟨c, ?_, hc.symm⟩
  rintro rfl
  exact rep_ne_zero (mk K v hv) (by rw [← hc, zero_smul])

theorem mem_submodule_mk {v : V} (hv : v ≠ 0) : v ∈ (mk K v hv).submodule := by
  rw [submodule_mk]
  exact Submodule.mem_span_singleton_self _

theorem mk_eq_mk_of_smul {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (c : K) (h : v = c • w) :
    mk K v hv = mk K w hw :=
  (mk_eq_mk_iff' K _ _ hv hw).2 ⟨c, h.symm⟩

end Spans

section Model

variable {K : Type*} [Field K] {k : ℕ}

theorem single_eq_smul_ev (x : Fin (k + 3) → K) (i : Fin (k + 3)) :
    Pi.single i (x i) = x i • ev K k i := by
  ext j
  by_cases h : j = i
  · subst h; simp [ev]
  · simp [ev, Pi.single_apply, h]

theorem ev_apply_self (i : Fin (k + 3)) : ev K k i i = 1 := by simp [ev]

theorem ev_apply_ne {i j : Fin (k + 3)} (h : j ≠ i) : ev K k i j = 0 := by
  simp [ev, Pi.single_apply, h]

theorem stdE_rep (i : Fin (k + 3)) : ∃ c : K, c ≠ 0 ∧ (stdE K k i).rep = c • ev K k i :=
  rep_eq_smul _

/-- Expansion of a vector in the standard basis, without the `0`-th coordinate. -/
theorem eq_sum_erase (x : Fin (k + 3) → K) (j : Fin (k + 3)) :
    x = x j • ev K k j + ∑ i ∈ Finset.univ.erase j, x i • ev K k i := by
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), single_eq_smul_ev]
  congr 1
  exact Finset.sum_congr rfl fun i _ => single_eq_smul_ev x i

theorem mem_H0_std (x : ℙ K (Fin (k + 3) → K)) :
    x ∈ H0 OnLine (stdE K k) ↔ x.rep (i0 k) = 0 := by
  unfold H0
  rw [mem_span_proj]
  constructor
  · intro h
    have := iSup_le_ker (S := stdE K k '' {i | i ≠ i0 k}) (LinearMap.proj (i0 k)) ?_ h
    · simpa using this
    · rintro _ ⟨i, hi, rfl⟩
      obtain ⟨c, -, hc⟩ := stdE_rep (K := K) (k := k) i
      simp [hc, ev_apply_ne (Ne.symm hi)]
  · intro h
    rw [eq_sum_erase x.rep (i0 k), h, zero_smul, zero_add]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
    exact mem_iSup_of_mem' (s := stdE K k i) (Set.mem_image_of_mem _ (Finset.ne_of_mem_erase hi))
      (mem_submodule_mk (ev_ne_zero K k i))

/-- The vector `x_0 e_0 + x_j e_j`. -/
def pv (w : Fin (k + 3) → K) (j : Fin (k + 3)) : Fin (k + 3) → K :=
  w (i0 k) • ev K k (i0 k) + w j • ev K k j

theorem pv_ne_zero {w : Fin (k + 3) → K} (hw : w (i0 k) ≠ 0) {j : Fin (k + 3)} (hj : j ≠ i0 k) :
    pv w j ≠ 0 := by
  intro h
  have := congrFun h (i0 k)
  simp [pv, ev_apply_self, ev_apply_ne (Ne.symm hj)] at this
  exact hw this

theorem projC_std {x : ℙ K (Fin (k + 3) → K)} (hx : x.rep (i0 k) ≠ 0) {j : Fin (k + 3)}
    (hj : j ≠ i0 k) :
    projC OnLine (stdE K k) j x = mk K (pv x.rep j) (pv_ne_zero hx hj) := by
  set w := x.rep with hwdef
  set S := stdE K k '' {i | i ≠ i0 k ∧ i ≠ j} ∪ {x}
  unfold projC
  refine uchoose_eq ⟨?_, ?_⟩ ?_
  · rw [onJ_proj_iff, stdE, stdE, onLine_mk_iff]
    exact ⟨w (i0 k), w j, rfl⟩
  · rw [mem_span_proj]
    obtain ⟨c, -, hc⟩ := rep_eq_smul (K := K) (pv_ne_zero hx hj)
    rw [hc]
    refine Submodule.smul_mem _ _ ?_
    -- `x_0 e_0 + x_j e_j = x - Σ_{i ≠ 0, j} x_i e_i`
    have hsplit : pv w j = w - ∑ i ∈ (Finset.univ.erase (i0 k)).erase j, w i • ev K k i := by
      have h1 := eq_sum_erase w (i0 k)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)] at h1
      rw [eq_sub_iff_add_eq, pv, add_assoc]
      exact h1.symm
    rw [hsplit]
    have hxm : w ∈ ⨆ s ∈ S, s.submodule := by
      apply mem_iSup_of_mem' (s := x) (Or.inr rfl)
      rw [hwdef, submodule_eq x]
      exact Submodule.mem_span_singleton_self _
    refine Submodule.sub_mem _ hxm (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_)
    simp only [Finset.mem_erase] at hi
    exact mem_iSup_of_mem' (s := stdE K k i) (Or.inl ⟨i, ⟨hi.2.1, hi.1⟩, rfl⟩)
      (mem_submodule_mk (ev_ne_zero K k i))
  · rintro p ⟨hp1, hp2⟩
    rw [onJ_proj_iff] at hp1
    rw [mem_span_proj] at hp2
    -- the functional `w_j x_0 - w_0 x_j` vanishes on `S`
    let φ : (Fin (k + 3) → K) →ₗ[K] K :=
      w j • LinearMap.proj (i0 k) - w (i0 k) • LinearMap.proj j
    have hφ := iSup_le_ker (S := S) φ (by
      rintro s (⟨i, ⟨hi0, hij⟩, rfl⟩ | rfl)
      · obtain ⟨c, -, hc⟩ := stdE_rep (K := K) (k := k) i
        simp [φ, hc, ev_apply_ne (Ne.symm hi0), ev_apply_ne (Ne.symm hij)]
      · simp [φ, ← hwdef]; ring) hp2
    rw [LinearMap.mem_ker] at hφ
    have hp1' : OnLine (mk K (ev K k (i0 k)) (ev_ne_zero K k _)) (mk K (ev K k j) (ev_ne_zero K k _))
        (mk K p.rep p.rep_ne_zero) := by rw [mk_rep]; exact hp1
    obtain ⟨s, t, hst⟩ := (onLine_mk_iff _ _ _).1 hp1'
    have hs0 := congrFun hst (i0 k)
    have hsj := congrFun hst j
    simp [ev_apply_self, ev_apply_ne hj, ev_apply_ne (Ne.symm hj)] at hs0 hsj
    have hφ' : w j * p.rep (i0 k) - w (i0 k) * p.rep j = 0 := by simpa [φ] using hφ
    rw [← mk_rep p]
    have hs : s ≠ 0 := by
      rintro rfl
      have ht : t = 0 := by
        rw [← hs0, ← hsj] at hφ'
        simpa [hx] using hφ'
      apply p.rep_ne_zero
      rw [← hst, ht]
      simp
    refine mk_eq_mk_of_smul _ _ (s / w (i0 k)) ?_
    rw [← hst]
    ext i
    have ht : t = s * w j / w (i0 k) := by
      rw [← hs0, ← hsj] at hφ'
      field_simp
      linear_combination -hφ'
    simp only [pv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht]
    field_simp
    rw [← hwdef]
    ring

end Model


section Persp

variable {K : Type*} [Field K] {k : ℕ} {j : Fin (k + 3)}

/-- The point `[a e_0 + b e_1 + c e_j]`. -/
noncomputable def ptj (hj0 : j ≠ i0 k) (hj1 : j ≠ i1 k) (a b c : K) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ℙ K (Fin (k + 3) → K) :=
  mk K (vec K k a b c j) (vec_ne_zero_of hj0 hj1 h)

variable (hj0 : j ≠ i0 k) (hj1 : j ≠ i1 k)

include hj0 hj1 in
theorem ptj_onLine {a b c a' b' c' a'' b'' c'' : K} {h h' h''} (s t : K)
    (e0 : s * a + t * a' = a'') (e1 : s * b + t * b' = b'') (e2 : s * c + t * c' = c'') :
    OnLine (ptj hj0 hj1 a b c h) (ptj hj0 hj1 a' b' c' h') (ptj hj0 hj1 a'' b'' c'' h'') := by
  apply onLine_of_combo _ _ _ s t
  rw [vec_combo, e0, e1, e2]

include hj0 hj1 in
theorem ptj_not_onLine {a b c a' b' c' a'' b'' c'' : K} {h h' h''} (x y z : K)
    (e1 : x * a + y * b + z * c = 0) (e2 : x * a' + y * b' + z * c' = 0)
    (e3 : x * a'' + y * b'' + z * c'' ≠ 0) :
    ¬ OnLine (ptj hj0 hj1 a b c h) (ptj hj0 hj1 a' b' c' h') (ptj hj0 hj1 a'' b'' c'' h'') := by
  apply not_onLine_of_functional _ _ _ (fun3 K k x y z j)
  · rw [fun3_vec _ _ _ _ _ _ hj0 hj1]; exact e1
  · rw [fun3_vec _ _ _ _ _ _ hj0 hj1]; exact e2
  · rw [fun3_vec _ _ _ _ _ _ hj0 hj1]; exact e3

include hj0 hj1 in
theorem ptj_ne {a b c a' b' c' : K} {h h'} (x y z : K) (e1 : x * a + y * b + z * c = 0)
    (e2 : x * a' + y * b' + z * c' ≠ 0) : ptj hj0 hj1 a b c h ≠ ptj hj0 hj1 a' b' c' h' := by
  apply mk_ne_of_functional _ _ (fun3 K k x y z j)
  · rw [fun3_vec _ _ _ _ _ _ hj0 hj1]; exact e1
  · rw [fun3_vec _ _ _ _ _ _ hj0 hj1]; exact e2

theorem stdE0_j : stdE K k (i0 k) = ptj hj0 hj1 1 0 0 (Or.inl one_ne_zero) := by
  unfold stdE ptj; congr 1; simp [vec]

theorem stdE1_j : stdE K k (i1 k) = ptj hj0 hj1 0 1 0 (Or.inr (Or.inl one_ne_zero)) := by
  unfold stdE ptj; congr 1; simp [vec]

theorem stdEj_j : stdE K k j = ptj hj0 hj1 0 0 1 (Or.inr (Or.inr one_ne_zero)) := by
  unfold stdE ptj; congr 1; simp [vec]

theorem stdU1_j : stdU K k (i1 k) = ptj hj0 hj1 1 1 0 (Or.inl one_ne_zero) := by
  unfold stdU ptj; congr 1; simp [vec, (i01 k).symm]

theorem stdUj_j : stdU K k j = ptj hj0 hj1 1 0 1 (Or.inl one_ne_zero) := by
  unfold stdU ptj; congr 1; simp [vec, hj0]

theorem stdP_j (t : K) : stdP K k t = ptj hj0 hj1 1 t 0 (Or.inl one_ne_zero) := by
  unfold stdP pt ptj; congr 1; simp [vec]

/-- The centre of the perspectivity `E_0 E_j → E_0 E_1` is `[e_j - e_1]`. -/
theorem center_std :
    center OnLine (stdE K k) (stdU K k) j = ptj hj0 hj1 0 (-1) 1 (Or.inr (Or.inr one_ne_zero)) := by
  unfold center
  rw [stdEj_j hj0 hj1, stdE1_j hj0 hj1, stdUj_j hj0 hj1, stdU1_j hj0 hj1]
  exact meet_proj (ptj_ne hj0 hj1 0 1 0 (by ring) (by simp))
    (ptj_ne hj0 hj1 0 1 0 (by ring) (by simp))
    ⟨_, onLine_left _ _, ptj_not_onLine hj0 hj1 1 (-1) (-1) (by ring) (by ring) (by simp)⟩
    (ptj_onLine hj0 hj1 1 (-1) (by ring) (by ring) (by ring))
    (ptj_onLine hj0 hj1 1 (-1) (by ring) (by ring) (by ring))

/-- The perspectivity carries `[e_0 + r e_j]` to `P r`. -/
theorem persp_std (r : K) :
    meet OnLine (ptj hj0 hj1 1 0 r (Or.inl one_ne_zero))
        (ptj hj0 hj1 0 (-1) 1 (Or.inr (Or.inr one_ne_zero))) (stdE K k (i0 k)) (stdE K k (i1 k))
        (stdE K k (i0 k)) = stdP K k r := by
  rw [stdE0_j hj0 hj1, stdE1_j hj0 hj1, stdP_j hj0 hj1]
  exact meet_proj (ptj_ne hj0 hj1 r 0 (-1) (by ring) (by simp))
    (ptj_ne hj0 hj1 0 1 0 (by ring) (by simp))
    ⟨_, onLine_right _ _, ptj_not_onLine hj0 hj1 0 0 1 (by ring) (by ring) (by simp)⟩
    (ptj_onLine hj0 hj1 1 (-r) (by ring) (by ring) (by ring))
    (ptj_onLine hj0 hj1 1 r (by ring) (by ring) (by ring))

end Persp

section Ratio

variable {K : Type*} [Field K] {k : ℕ}

/-- **The coordinate ratios**: for `x_0 ≠ 0` and `j ≠ 0`, `ratio j x = P(x_j / x_0)`. -/
theorem ratio_std {x : ℙ K (Fin (k + 3) → K)} (hx : x.rep (i0 k) ≠ 0) {j : Fin (k + 3)}
    (hj : j ≠ i0 k) :
    ratio OnLine (stdE K k) (stdU K k) j x = stdP K k (x.rep j / x.rep (i0 k)) := by
  unfold ratio
  rw [projC_std hx hj]
  split_ifs with h1
  · subst h1
    unfold stdP pt
    refine mk_eq_mk_of_smul _ _ (x.rep (i0 k)) ?_
    ext i
    simp only [pv, vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    simp [ev_apply_ne (i2_ne1 k).symm, ev]
  · have hp : mk K (pv x.rep j) (pv_ne_zero hx hj) =
        ptj hj h1 1 0 (x.rep j / x.rep (i0 k)) (Or.inl one_ne_zero) := by
      unfold ptj
      refine mk_eq_mk_of_smul _ _ (x.rep (i0 k)) ?_
      ext i
      simp only [pv, vec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      simp
    rw [hp, center_std hj h1, persp_std hj h1]

/-- Admissible choices of third points: for `x ∈ H0`, a point of the line `e_0 x` other than `e_0`
and `x`. -/
def ThirdPts {Ω : Type*} (L : Ω → Ω → Ω → Prop) (e : Fin (k + 3) → Ω) (yf : Ω → Ω) : Prop :=
  ∀ x ∈ H0 L e, OnJ L (e (i0 k)) x (yf x) ∧ yf x ≠ e (i0 k) ∧ yf x ≠ x

/-- **Coordinates in the model**: the computed coordinates of `x` are `P(c_i)` for a coordinate
vector `c` of `x`. -/
theorem coordWith_std {yf : ℙ K (Fin (k + 3) → K) → ℙ K (Fin (k + 3) → K)}
    (hyf : ThirdPts OnLine (stdE K k) yf) (x : ℙ K (Fin (k + 3) → K)) :
    ∃ c : Fin (k + 3) → K, ∃ hc : c ≠ 0, mk K c hc = x ∧
      ∀ i, coordWith OnLine (stdE K k) (stdU K k) yf x i = stdP K k (c i) := by
  by_cases hx : x ∈ H0 OnLine (stdE K k)
  · have hx0 := (mem_H0_std x).1 hx
    obtain ⟨hy1, hy2, hy3⟩ := hyf x hx
    set y := yf x
    rw [onJ_proj_iff] at hy1
    have hy1' : OnLine (mk K (ev K k (i0 k)) (ev_ne_zero K k _)) (mk K x.rep x.rep_ne_zero)
        (mk K y.rep y.rep_ne_zero) := by rw [mk_rep, mk_rep]; exact hy1
    obtain ⟨s, t, hst⟩ := (onLine_mk_iff _ _ _).1 hy1'
    have hs : s ≠ 0 := by
      rintro rfl
      apply hy3
      have ht : t ≠ 0 := by
        rintro rfl
        apply y.rep_ne_zero
        rw [← hst]; simp
      rw [← mk_rep y, ← mk_rep x]
      exact mk_eq_mk_of_smul _ _ t (by rw [← hst]; simp)
    have ht : t ≠ 0 := by
      rintro rfl
      apply hy2
      rw [← mk_rep y]
      exact mk_eq_mk_of_smul _ _ s (by rw [← hst]; simp [stdE])
    have hy0 : y.rep (i0 k) = s := by
      rw [← hst]; simp [hx0, ev_apply_self]
    have hyj : ∀ i, i ≠ i0 k → y.rep i = t * x.rep i := by
      intro i hi
      rw [← hst]; simp [ev_apply_ne hi]
    refine ⟨(t / s) • x.rep, smul_ne_zero (div_ne_zero ht hs) x.rep_ne_zero, ?_, fun i => ?_⟩
    · conv_rhs => rw [← mk_rep x]
      exact mk_eq_mk_of_smul _ _ (t / s) rfl
    · unfold coordWith
      rw [if_pos hx]
      split_ifs with hi
      · subst hi
        rw [stdE0]
        unfold stdP
        congr 1
        simp [hx0]
      · rw [ratio_std (by rw [hy0]; exact hs) hi, hy0, hyj i hi]
        congr 1
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp
  · have hx0 : x.rep (i0 k) ≠ 0 := fun h => hx ((mem_H0_std x).2 h)
    refine ⟨(x.rep (i0 k))⁻¹ • x.rep, smul_ne_zero (inv_ne_zero hx0) x.rep_ne_zero, ?_,
      fun i => ?_⟩
    · conv_rhs => rw [← mk_rep x]
      exact mk_eq_mk_of_smul _ _ _ rfl
    · unfold coordWith
      rw [if_neg hx]
      split_ifs with hi
      · subst hi
        rw [stdU1]
        unfold stdP
        congr 1
        simp [hx0]
      · rw [ratio_std hx0 hi]
        congr 1
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp

end Ratio
end GaloisGroups.E2E.Geometry

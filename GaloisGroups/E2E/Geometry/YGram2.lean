import GaloisGroups.E2E.Geometry.YGram1

/-!
# Family (Y), computable layer: model of the table operations (step 2)

Under `PData` for the computed closure: `negP`, `invP` are negation and inverse on the base line, and
`bformC` evaluates the block form `Σ_a (g_a v_{2a} w_{2a+1} - g_a v_{2a+1} w_{2a})` with `g_a = σ (β a)`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}

section Model

variable {K : Type} [Field K] {σ : FeN Lb bs → K}
  {ιp : FeN Lb bs ≃ ℙ K (Fin (k + 3) → K)}

/-- Membership in the base line of the closure. -/
abbrev Bse (x : FeN Lb bs) : Prop :=
  OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e x

variable (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
include D

theorem aP_base {a b : FeN Lb bs} (ha : Bse (Lb := Lb) (bs := bs) (k := k) a)
    (hb : Bse (Lb := Lb) (bs := bs) (k := k) b) : Bse (Lb := Lb) (bs := bs) (k := k) (aP Lb bs (k := k) a b) :=
  (D.closed a b ha hb).1

theorem mP_base {a b : FeN Lb bs} (ha : Bse (Lb := Lb) (bs := bs) (k := k) a)
    (hb : Bse (Lb := Lb) (bs := bs) (k := k) b) : Bse (Lb := Lb) (bs := bs) (k := k) (mP Lb bs (k := k) a b) :=
  (D.closed a b ha hb).2

theorem σ_aP {a b : FeN Lb bs} (ha : Bse (Lb := Lb) (bs := bs) (k := k) a)
    (hb : Bse (Lb := Lb) (bs := bs) (k := k) b) : σ (aP Lb bs (k := k) a b) = σ a + σ b :=
  D.add a b ha hb

theorem σ_mP {a b : FeN Lb bs} (ha : Bse (Lb := Lb) (bs := bs) (k := k) a)
    (hb : Bse (Lb := Lb) (bs := bs) (k := k) b) : σ (mP Lb bs (k := k) a b) = σ a * σ b :=
  D.mul a b ha hb

theorem zP_base : Bse (Lb := Lb) (bs := bs) (k := k) (zP Lb bs (k := k)) := D.zeroB

theorem oP_base : Bse (Lb := Lb) (bs := bs) (k := k) (oP Lb bs (k := k)) := D.oneB

theorem σ_zP : σ (zP Lb bs (k := k)) = 0 := D.zero

theorem σ_oP : σ (oP Lb bs (k := k)) = 1 := D.one

theorem negP_spec {a : FeN Lb bs} (ha : Bse (Lb := Lb) (bs := bs) (k := k) a) :
    Bse (Lb := Lb) (bs := bs) (k := k) (negP Lb bs (k := k) a) ∧ σ (negP Lb bs (k := k) a) = - σ a := by
  obtain ⟨s, hs, hsσ⟩ := D.surj (- σ a)
  have hz : aP Lb bs (k := k) a s = zP Lb bs (k := k) :=
    D.inj _ _ (aP_base D ha hs) (zP_base D) (by rw [σ_aP D ha hs, σ_zP D, hsσ]; ring)
  unfold negP
  rcases hf : (baseL Lb bs (k := k)).find? fun t => decide (aP Lb bs (k := k) a t = zP Lb bs (k := k)) with _ | t
  · exfalso
    have hsm : s ∈ baseL Lb bs (k := k) := (mem_baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).2 hs
    have := List.find?_eq_none.1 hf s hsm
    simp [hz] at this
  · have hmem := List.mem_of_find?_eq_some hf
    have hsome := List.find?_some hf
    simp only [decide_eq_true_eq] at hsome
    have ht : Bse (Lb := Lb) (bs := bs) (k := k) t := (mem_baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).1 hmem
    refine ⟨ht, ?_⟩
    show σ t = - σ a
    have := congrArg σ hsome
    rw [σ_aP D ha ht, σ_zP D] at this
    linear_combination this

theorem invP_spec {a : FeN Lb bs} (ha : Bse (Lb := Lb) (bs := bs) (k := k) a) (h0 : σ a ≠ 0) :
    Bse (Lb := Lb) (bs := bs) (k := k) (invP Lb bs (k := k) a) ∧ σ (invP Lb bs (k := k) a) = (σ a)⁻¹ := by
  obtain ⟨s, hs, hsσ⟩ := D.surj ((σ a)⁻¹)
  have hz : mP Lb bs (k := k) a s = oP Lb bs (k := k) :=
    D.inj _ _ (mP_base D ha hs) (oP_base D) (by rw [σ_mP D ha hs, σ_oP D, hsσ]; field_simp)
  unfold invP
  rcases hf : (baseL Lb bs (k := k)).find? fun t => decide (mP Lb bs (k := k) a t = oP Lb bs (k := k)) with _ | t
  · exfalso
    have hsm : s ∈ baseL Lb bs (k := k) := (mem_baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).2 hs
    have := List.find?_eq_none.1 hf s hsm
    simp [hz] at this
  · have hmem := List.mem_of_find?_eq_some hf
    have hsome := List.find?_some hf
    simp only [decide_eq_true_eq] at hsome
    have ht : Bse (Lb := Lb) (bs := bs) (k := k) t := (mem_baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).1 hmem
    refine ⟨ht, ?_⟩
    show σ t = (σ a)⁻¹
    have := congrArg σ hsome
    rw [σ_mP D ha ht, σ_oP D] at this
    field_simp
    linear_combination this

theorem ent_base {v : Fin (k + 2) → FeN Lb bs} (hv : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (v j)) (i : ℕ) :
    Bse (Lb := Lb) (bs := bs) (k := k) (ent Lb bs v i) := by
  unfold ent
  split_ifs with h
  · exact hv _
  · exact zP_base D

theorem σ_ent {v : Fin (k + 2) → FeN Lb bs} (i : ℕ) (h : i < k + 2) :
    σ (ent Lb bs v i) = σ (v ⟨i, h⟩) := by
  unfold ent
  rw [dif_pos h]

theorem σ_ent_ge {v : Fin (k + 2) → FeN Lb bs} (i : ℕ) (h : ¬ i < k + 2) :
    σ (ent Lb bs v i) = 0 := by
  unfold ent
  rw [dif_neg h]
  exact σ_zP D

/-- **The model of `bformC`.** -/
theorem bformC_spec {β βn : ℕ → FeN Lb bs} (hβ : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (β a))
    (hβn : ∀ a, Bse (Lb := Lb) (bs := bs) (k := k) (βn a))
    {v w : Fin (k + 2) → FeN Lb bs} (hv : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (v j))
    (hw : ∀ j, Bse (Lb := Lb) (bs := bs) (k := k) (w j)) :
    Bse (Lb := Lb) (bs := bs) (k := k) (bformC Lb bs β βn v w) ∧
      σ (bformC Lb bs β βn v w) = ∑ a ∈ Finset.range ((k + 2) / 2),
        (σ (β a) * (σ (ent Lb bs v (2 * a)) * σ (ent Lb bs w (2 * a + 1))) +
          σ (βn a) * (σ (ent Lb bs v (2 * a + 1)) * σ (ent Lb bs w (2 * a)))) := by
  have key : ∀ r : ℕ, Bse (Lb := Lb) (bs := bs) (k := k)
      ((List.range r).foldl
        (fun acc a => aP Lb bs (k := k) acc
          (aP Lb bs (k := k) (mP Lb bs (k := k) (β a) (mP Lb bs (k := k) (ent Lb bs v (2 * a)) (ent Lb bs w (2 * a + 1))))
            (mP Lb bs (k := k) (βn a) (mP Lb bs (k := k) (ent Lb bs v (2 * a + 1)) (ent Lb bs w (2 * a))))))
        (zP Lb bs (k := k))) ∧
      σ ((List.range r).foldl
        (fun acc a => aP Lb bs (k := k) acc
          (aP Lb bs (k := k) (mP Lb bs (k := k) (β a) (mP Lb bs (k := k) (ent Lb bs v (2 * a)) (ent Lb bs w (2 * a + 1))))
            (mP Lb bs (k := k) (βn a) (mP Lb bs (k := k) (ent Lb bs v (2 * a + 1)) (ent Lb bs w (2 * a))))))
        (zP Lb bs (k := k))) = ∑ a ∈ Finset.range r,
        (σ (β a) * (σ (ent Lb bs v (2 * a)) * σ (ent Lb bs w (2 * a + 1))) +
          σ (βn a) * (σ (ent Lb bs v (2 * a + 1)) * σ (ent Lb bs w (2 * a)))) := by
    intro r
    induction r with
    | zero => exact ⟨zP_base D, by simp [σ_zP D]⟩
    | succ r ih =>
      rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
      simp only [List.foldl_cons, List.foldl_nil]
      obtain ⟨ih1, ih2⟩ := ih
      have e1 := ent_base D hv (2 * r)
      have e2 := ent_base D hw (2 * r + 1)
      have e3 := ent_base D hv (2 * r + 1)
      have e4 := ent_base D hw (2 * r)
      have m1 := mP_base D e1 e2
      have m2 := mP_base D e3 e4
      have t1 := mP_base D (hβ r) m1
      have t2 := mP_base D (hβn r) m2
      have s1 := aP_base D t1 t2
      refine ⟨aP_base D ih1 s1, ?_⟩
      rw [σ_aP D ih1 s1, σ_aP D t1 t2, σ_mP D (hβ r) m1, σ_mP D (hβn r) m2, σ_mP D e1 e2,
        σ_mP D e3 e4, ih2]
  exact key _

end Model

end GaloisGroups.E2E.Geometry

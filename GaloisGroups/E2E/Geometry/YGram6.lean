import GaloisGroups.E2E.Geometry.YGram5

/-!
# Family (Y), computable layer: the Gram search (step 6)

`gramB_spec`: if `zrB out T₀ (bs 0)` is the zero set of `B` seen from `bs 0`, `PartialSymp B w (k+2)` for
`w i = ι (bs i) - ι (bs 0)` and `1 ≤ a < (k+2)/2`, then `σ (gramB a) = b a / b 0` with `b = bcoef P B`.
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] {Lb : Fin n → Fin n → Fin n → Bool} {bs : ℕ → Fin n} {k : ℕ}
  {K : Type} [Field K] {ι : Fin n ≃ (Fin (k + 2) → K)}

section Gram

variable (P : CoordPack Lb bs (k := k) ι) {B : LinearMap.BilinForm K (Fin (k + 2) → K)}
  (hBa : B.IsAlt) (hPart : PartialSymp B (fun i => ι (bs i) - ι (bs 0)) (k + 2))
  (hm : (k + 2) % 2 = 0) (out : List (List (Finset (Fin n)))) (T₀ : Finset (Fin n))
  (hZ : ∀ x y, zrB out T₀ (affO bs) x y = true ↔
    B (ι x - ι (affO bs)) (ι y - ι (affO bs)) = 0)

include P hBa hPart hm hZ

theorem zr_iff_Bg (x y : Fin n) :
    zrB out T₀ (affO bs) x y = true ↔ Bg (bcoef P B) (kv P x) (kv P y) = 0 := by
  rw [hZ, ← Btr_eq_Bg P hBa hPart hm, form_kappa]
  constructor
  · intro h; rw [h, map_zero]
  · intro h; exact P.ρ.injective (by rw [h, map_zero])

theorem gramB_spec {a : ℕ} (ha1 : 1 ≤ a) (ha : a < (k + 2) / 2) :
    Bse (Lb := Lb) (bs := bs) (k := k) (gramB Lb bs (k := k) out T₀ a) ∧
      P.σ (gramB Lb bs (k := k) out T₀ a) = bcoef P B a / bcoef P B 0 := by
  have hb0 : bcoef P B 0 ≠ 0 := bcoef_ne P hBa hPart hm (by omega)
  have hba : bcoef P B a ≠ 0 := bcoef_ne P hBa hPart hm ha
  have hm4 : 2 * a + 1 < k + 2 := by omega
  have h1m : 1 < k + 2 := by omega
  -- the point `e_0 + e_{2a}`
  obtain ⟨pS, hpS⟩ := kv_surj P (pvec (k + 2) a)
  have hp0 := acoord_ptVec P a hpS
  -- the first label `z0`
  have key : ∀ z, (shapeB Lb bs (k := k) a (acoord (k := k) Lb bs z) &&
      zrB out T₀ (affO bs) (labelOfA (k := k) Lb bs (ptVec Lb bs (k := k) a)) z) = true →
      ∃ v : K, v ≠ 0 ∧ kv P z = qvec (k + 2) a v ∧
        P.σ (ent Lb bs (acoord (k := k) Lb bs z) (2 * a + 1)) = v ∧
        Bg (bcoef P B) (pvec (k + 2) a) (qvec (k + 2) a v) = 0 := by
    intro z hz
    rw [Bool.and_eq_true] at hz
    obtain ⟨hs, hr⟩ := hz
    rw [hp0, zr_iff_Bg P hBa hPart hm out T₀ hZ, hpS] at hr
    unfold shapeB at hs
    simp only [decide_eq_true_eq] at hs
    obtain ⟨hs1, hs2, hs3⟩ := hs
    set v := P.σ (ent Lb bs (acoord (k := k) Lb bs z) (2 * a + 1)) with hv
    have hv0 : v ≠ 0 := by
      intro h0
      apply hs2
      apply P.D.inj _ _ (ent_base P.D (fun j => acoord_base P z j) _) (zP_base P.D)
      rw [← hv, h0, σ_zP P.D]
    have hkz : kv P z = qvec (k + 2) a v := by
      funext j
      unfold qvec
      by_cases h1 : j.1 = 1
      · rw [if_pos h1]
        have : P.σ (ent Lb bs (acoord (k := k) Lb bs z) 1) = 1 := by rw [hs1, σ_oP P.D]
        rw [σ_ent P.D 1 h1m] at this
        have e : (⟨1, h1m⟩ : Fin (k + 2)) = j := Fin.ext (by dsimp only; omega)
        rw [e] at this
        exact this
      · rw [if_neg h1]
        by_cases h2 : j.1 = 2 * a + 1
        · rw [if_pos h2]
          rw [σ_ent P.D (2 * a + 1) hm4] at hv
          have e : (⟨2 * a + 1, hm4⟩ : Fin (k + 2)) = j := Fin.ext (by dsimp only; omega)
          rw [e] at hv
          exact hv.symm
        · rw [if_neg h2]
          show P.σ (acoord (k := k) Lb bs z j) = 0
          rw [hs3 j h1 h2, σ_zP P.D]
    refine ⟨v, hv0, hkz, rfl, ?_⟩
    rw [← hkz]
    exact hr
  have hBgv : ∀ v : K, Bg (bcoef P B) (pvec (k + 2) a) (qvec (k + 2) a v) =
      bcoef P B 0 + v * bcoef P B a := fun v => Bg_pq _ ha1 ha v
  -- existence of a candidate
  obtain ⟨zS, hzS⟩ := kv_surj P (qvec (k + 2) a (-(bcoef P B 0) / bcoef P B a))
  have hvS : -(bcoef P B 0) / bcoef P B a ≠ 0 := div_ne_zero (neg_ne_zero.2 hb0) hba
  have hshape : shapeB Lb bs (k := k) a (acoord (k := k) Lb bs zS) = true := by
    unfold shapeB
    simp only [decide_eq_true_eq]
    have hE : ∀ i (hi : i < k + 2), P.σ (ent Lb bs (acoord (k := k) Lb bs zS) i) =
        qvec (k + 2) a (-(bcoef P B 0) / bcoef P B a) ⟨i, hi⟩ := fun i hi => by
      rw [σ_ent P.D i hi, ← hzS]; rfl
    refine ⟨?_, ?_, ?_⟩
    · apply P.D.inj _ _ (ent_base P.D (fun j => acoord_base P zS j) _) (oP_base P.D)
      rw [hE 1 h1m, σ_oP P.D]
      simp [qvec]
    · intro h0
      have := hE (2 * a + 1) hm4
      rw [h0, σ_zP P.D] at this
      have h' : (0 : K) = -(bcoef P B 0) / bcoef P B a := by
        simpa [qvec, show 2 * a + 1 ≠ 1 by omega, show a ≠ 0 by omega] using this
      exact hvS h'.symm
    · intro l hl1 hl2
      apply P.D.inj _ _ (acoord_base P zS l) (zP_base P.D)
      rw [σ_zP P.D]
      have : P.σ (acoord (k := k) Lb bs zS l) = kv P zS l := rfl
      rw [this, hzS]
      simp [qvec, hl1, hl2]
  have hrel : zrB out T₀ (affO bs) (labelOfA (k := k) Lb bs (ptVec Lb bs (k := k) a)) zS = true := by
    rw [hp0, zr_iff_Bg P hBa hPart hm out T₀ hZ, hpS, hzS, hBgv]
    field_simp
    ring
  -- the label found
  have hfind : ∃ z, (shapeB Lb bs (k := k) a (acoord (k := k) Lb bs z) &&
      zrB out T₀ (affO bs) (labelOfA (k := k) Lb bs (ptVec Lb bs (k := k) a)) z) = true ∧
      gramZ Lb bs (k := k) out T₀ a = z := by
    unfold gramZ
    rcases hf : (List.finRange n).find? fun z => shapeB Lb bs (k := k) a (acoord (k := k) Lb bs z) &&
        zrB out T₀ (affO bs) (labelOfA (k := k) Lb bs (ptVec Lb bs (k := k) a)) z with _ | z
    · exfalso
      have := List.find?_eq_none.1 hf zS (List.mem_finRange zS)
      simp [hshape, hrel] at this
    · exact ⟨z, List.find?_some (p := fun z => shapeB Lb bs (k := k) a (acoord (k := k) Lb bs z) &&
        zrB out T₀ (affO bs) (labelOfA (k := k) Lb bs (ptVec Lb bs (k := k) a)) z) hf, rfl⟩
  obtain ⟨z0, hz0, hgz⟩ := hfind
  obtain ⟨v, hv0, hkz, hσv, hBv⟩ := key z0 hz0
  rw [hBgv] at hBv
  have hvval : v = -(bcoef P B 0) / bcoef P B a := by
    field_simp
    linear_combination hBv
  have hent : Bse (Lb := Lb) (bs := bs) (k := k)
      (ent Lb bs (acoord (k := k) Lb bs z0) (2 * a + 1)) :=
    ent_base P.D (fun j => acoord_base P z0 j) _
  obtain ⟨hib, hiv⟩ := invP_spec P.D hent (by rw [hσv]; exact hv0)
  obtain ⟨hnb, hnv⟩ := negP_spec P.D hib
  unfold gramB
  rw [if_neg (by omega), hgz]
  refine ⟨hnb, ?_⟩
  rw [hnv, hiv, hσv, hvval]
  field_simp

end Gram

end GaloisGroups.E2E.Geometry

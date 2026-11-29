import Mathlib
import GaloisGroups.E2E.Three.Affine
import GaloisGroups.E2E.Classical.Orders

/-!
# Hering's theorem in characteristic 2 and the affine case of Proposition 4.1

* `HeringEven`: Hering's classification of the subgroups of `GL_m(2)` transitive on the nonzero
  vectors, in the form used in the proof of Proposition 4.1 (cited hypothesis; see its docstring for
  how it relates to WP-0's `HeringTheorem`).
* `TwoTransNZ H`: `H` is `2`-transitive on the nonzero vectors.
* The four exclusions: a group of semilinear maps over `𝔽_q`, `q ≥ 3`, of dimension `≥ 2`
  (`not_twoTransNZ_GammaL`); a group of semilinear similitudes of a nondegenerate alternating form in
  dimension `≥ 3` (`not_twoTransNZ_GammaSp`); a subgroup of `ΓL_1(2^f)`, `f ≥ 3`
  (`not_twoTransNZ_GammaL_one`); a group whose order is prime to `31` on `𝔽₂^6`
  (`not_twoTransNZ_of_coprime`).
* `GL_le_of_hering`: under `HeringEven`, a subgroup of `GL_m(2)`, `m ≥ 5`, that is `2`-transitive on
  the nonzero vectors is all of `GL_m(2)`.
-/

namespace GaloisGroups.E2E

open Equiv MulAction

/-- **Hering's theorem, characteristic 2** [Her74, Her85], see [Lie87, Appendix 1] and
[Cam99, Appendix 1] (CFSG). Let `G₀ ≤ GL_m(2)` be transitive on the nonzero vectors of `V = 𝔽₂^m`.
Then for some `q = 2^f` and `a` with `fa = m` and an `𝔽_q`-structure `ι : V ≃+ 𝔽_q^a`:

* `a = 1` and `G₀ ≤ ΓL_1(q)`;
* `a ≥ 2` and `SL_a(q) ≤ G₀ ≤ ΓL_a(q)`;
* `a ≥ 4` even and `Sp_a(q) ≤ G₀ ≤ ΓSp_a(q)` for a nondegenerate alternating form;
* `a = 6` and `G₂(q)' ⊴ G₀ ≤ ΓL_6(q)`; recorded as `G₀ ≤ ΓL_6(q)` together with
  `|G₀| ∣ q⁶(q⁶-1)(q²-1)(q-1)f`, the order of the normalizer `(𝔽_q^× × G₂(q)).f` of `G₂(q)'` in
  `ΓL_6(q)` (for `q = 2` the normalizer is `G₂(2)` of order `12096`);
* `m = 4` and `G₀ ≅ A_6` or `A_7` (recorded by `m = 4`).

The extraspecial and the remaining exceptional classes of Hering's list have `p` odd, so they do not
occur here. Relation to WP-0's `HeringTheorem`: for `p = 2` that statement records the `G₂` class by
an order bound and lumps all classes with `p^m ≤ 3481` together, which leaves the degrees
`2^5, …, 2^11` of Proposition 4.1 open; `HeringEven` is the characteristic-2 case of the same
theorem with these two classes stated as in the source. (check: [Lie87, Appendix 1], classes
(A1)–(A4) and (A9)–(A11).) -/
def HeringEven : Prop :=
  ∀ (m : ℕ) (G₀ : Subgroup (Perm (Fin m → ZMod 2))),
    G₀ ≤ GLV (ZMod 2) (Fin m → ZMod 2) →
    (∀ v w : Fin m → ZMod 2, v ≠ 0 → w ≠ 0 → ∃ g ∈ G₀, g v = w) →
      ∃ f a : ℕ, 1 ≤ f ∧ 1 ≤ a ∧ f * a = m ∧
        ∃ ι : (Fin m → ZMod 2) ≃+ (Fin a → GaloisField 2 f),
          (a = 1 ∧ G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f)) ∨
          (2 ≤ a ∧ SLV (GaloisField 2 f) (Fin a → GaloisField 2 f) ≤
              G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
            G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f)) ∨
          (4 ≤ a ∧ Even a ∧
            ∃ B : LinearMap.BilinForm (GaloisField 2 f) (Fin a → GaloisField 2 f),
              B.IsAlt ∧ B.Nondegenerate ∧
              Sp (GaloisField 2 f) (Fin a → GaloisField 2 f) B ≤
                G₀.map (permCongrHom ι.toEquiv).toMonoidHom ∧
              G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
                GammaSp (GaloisField 2 f) (Fin a → GaloisField 2 f) B) ∨
          (a = 6 ∧ G₀.map (permCongrHom ι.toEquiv).toMonoidHom ≤
              GammaL (GaloisField 2 f) (Fin a → GaloisField 2 f) ∧
            Nat.card G₀ ∣ (2 ^ f) ^ 6 * ((2 ^ f) ^ 6 - 1) * ((2 ^ f) ^ 2 - 1) * (2 ^ f - 1) * f) ∨
          m = 4

section TwoTrans

variable {W : Type*} [AddCommGroup W]

/-- `H` is `2`-transitive on the nonzero vectors. -/
def TwoTransNZ (H : Subgroup (Perm W)) : Prop :=
  ∀ v w v' w' : W, v ≠ 0 → w ≠ 0 → v' ≠ 0 → w' ≠ 0 → v ≠ w → v' ≠ w' →
    ∃ g ∈ H, g v = v' ∧ g w = w'

/-- `2`-transitivity on nonzero vectors is transported by additive bijections. -/
theorem TwoTransNZ.map {W' : Type*} [AddCommGroup W'] {H : Subgroup (Perm W)} (h : TwoTransNZ H)
    (ι : W ≃+ W') : TwoTransNZ (H.map (permCongrHom ι.toEquiv).toMonoidHom) := by
  intro v w v' w' hv hw hv' hw' hvw hvw'
  have nz : ∀ u : W', u ≠ 0 → ι.symm u ≠ 0 := fun u hu h0 =>
    hu (by rw [← ι.apply_symm_apply u, h0, map_zero])
  have ne : ∀ u u' : W', u ≠ u' → ι.symm u ≠ ι.symm u' := fun u u' h e => h (ι.symm.injective e)
  obtain ⟨g, hg, h1, h2⟩ := h _ _ _ _ (nz v hv) (nz w hw) (nz v' hv') (nz w' hw') (ne _ _ hvw)
    (ne _ _ hvw')
  refine ⟨_, ⟨g, hg, rfl⟩, ?_, ?_⟩
  · change ι (g (ι.symm v)) = v'
    rw [h1, AddEquiv.apply_symm_apply]
  · change ι (g (ι.symm w)) = w'
    rw [h2, AddEquiv.apply_symm_apply]

end TwoTrans

section Exclusions

variable {K : Type*} [Field K]

/-- **Lines over `𝔽_q`, `q ≥ 3`**: a group of semilinear maps of `K^a`, `a ≥ 2`, is not
`2`-transitive on the nonzero vectors (it maps `(v, λv)` to `F_q`-dependent pairs). -/
theorem not_twoTransNZ_GammaL [Fintype K] {a : ℕ} (ha : 2 ≤ a) (hK : 3 ≤ Fintype.card K)
    (H : Subgroup (Perm (Fin a → K))) (hH : H ≤ GammaL K (Fin a → K)) : ¬ TwoTransNZ H := by
  classical
  intro h2
  obtain ⟨c, hc0, hc1⟩ : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [hall x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    have h2' : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  let i₀ : Fin a := ⟨0, by omega⟩
  let i₁ : Fin a := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let v : Fin a → K := Pi.single i₀ 1
  let w' : Fin a → K := Pi.single i₁ 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h i₀
  have hw' : w' ≠ 0 := fun h => by simpa [w'] using congrFun h i₁
  have hcv : c • v ≠ 0 := smul_ne_zero hc0 hv
  have hvcv : v ≠ c • v := fun h => hc1 (by simpa [v] using (congrFun h i₀).symm)
  have hvw' : v ≠ w' := fun h => by simpa [v, w', h01] using congrFun h i₀
  obtain ⟨g, hg, hgv, hgw⟩ := h2 v (c • v) v w' hv hcv hv hw' hvcv hvw'
  obtain ⟨σ, -, hσ⟩ := hH hg
  have := congrFun hgw i₁
  rw [hσ, hgv] at this
  simp [v, w', Ne.symm h01] at this

/-- **Alternating forms**: a group of semilinear similitudes of a nondegenerate alternating form on
`K^a`, `a ≥ 3`, is not `2`-transitive on the nonzero vectors (it preserves `B(v, w) = 0`). -/
theorem not_twoTransNZ_GammaSp {a : ℕ} (ha : 3 ≤ a) (B : LinearMap.BilinForm K (Fin a → K))
    (hBa : B.IsAlt) (hBn : B.Nondegenerate) (H : Subgroup (Perm (Fin a → K)))
    (hH : H ≤ GammaSp K (Fin a → K) B) : ¬ TwoTransNZ H := by
  classical
  intro h2
  let i₀ : Fin a := ⟨0, by omega⟩
  let i₁ : Fin a := ⟨1, by omega⟩
  let i₂ : Fin a := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let v : Fin a → K := Pi.single i₀ 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h i₀
  -- a vector `w'` with `B v w' ≠ 0`
  obtain ⟨w', hw'⟩ : ∃ w', B v w' ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (hBn.1 v hall)
  have hw'0 : w' ≠ 0 := fun h => hw' (by rw [h, map_zero])
  have hvw' : v ≠ w' := fun h => hw' (by rw [← h]; exact hBa v)
  -- a vector `w ∉ {0, v}` with `B v w = 0`
  obtain ⟨w, hw0, hvw, hBw⟩ : ∃ w, w ≠ 0 ∧ v ≠ w ∧ B v w = 0 := by
    let e₁ : Fin a → K := Pi.single i₁ 1
    let e₂ : Fin a → K := Pi.single i₂ 1
    let z : Fin a → K := B v e₂ • e₁ - B v e₁ • e₂
    have hz : B v z = 0 := by
      simp only [z, map_sub, map_smul, smul_eq_mul]
      ring
    by_cases hz0 : z = 0
    · have h1 : B v e₂ = 0 := by simpa [z, e₁, e₂, h12] using congrFun hz0 i₁
      have h2' : B v e₁ = 0 := by simpa [z, e₁, e₂, h12, Ne.symm h12] using congrFun hz0 i₂
      refine ⟨e₁, fun h => by simpa [e₁] using congrFun h i₁, fun h => ?_, h2'⟩
      simpa [v, e₁, h01] using congrFun h i₀
    · refine ⟨z, hz0, fun h => ?_, hz⟩
      simpa [v, z, e₁, e₂, h01, h02] using congrFun h i₀
  obtain ⟨g, hg, hgv, hgw⟩ := h2 v w v w' hv hw0 hv hw'0 hvw hvw'
  obtain ⟨σ, c, -, -, -, hB⟩ := hH hg
  apply hw'
  rw [← hgv, ← hgw, hB, hBw, map_zero, mul_zero]

/-- **`ΓL_1(q)`**: for `|Aut K| + 2 < |K|`, a group of semilinear maps of `K^1` is not `2`-transitive
on the nonzero vectors (the stabilizer of `1` consists of field automorphisms). -/
theorem not_twoTransNZ_GammaL_one [Fintype K] (hK : Nat.card (K ≃+* K) + 2 < Fintype.card K)
    (H : Subgroup (Perm (Fin 1 → K))) (hH : H ≤ GammaL K (Fin 1 → K)) : ¬ TwoTransNZ H := by
  classical
  intro h2
  have : Finite (K ≃+* K) :=
    Finite.of_injective (fun σ : K ≃+* K => (σ : K → K)) DFunLike.coe_injective
  letI := Fintype.ofFinite (K ≃+* K)
  have hK3 : 3 ≤ Fintype.card K := by omega
  obtain ⟨c, hc0, hc1⟩ : ∃ c : K, c ≠ 0 ∧ c ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1} := fun x _ => by
      by_cases hx : x = 0
      · simp [hx]
      · simp [hall x hx]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    have h2' : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
    omega
  let v : Fin 1 → K := fun _ => 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h 0
  have hsub : (Finset.univ.filter fun u : K => u ≠ 0 ∧ u ≠ 1) ⊆
      Finset.univ.image fun σ : K ≃+* K => σ c := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have hcv : c • v ≠ 0 := smul_ne_zero hc0 hv
    have huv : u • v ≠ 0 := smul_ne_zero hu.1 hv
    have hvcv : v ≠ c • v := fun h => hc1 (by simpa [v] using (congrFun h 0).symm)
    have hvuv : v ≠ u • v := fun h => hu.2 (by simpa [v] using (congrFun h 0).symm)
    obtain ⟨g, hg, hgv, hgw⟩ := h2 v (c • v) v (u • v) hv hcv hv huv hvcv hvuv
    obtain ⟨σ, -, hσ⟩ := hH hg
    have := congrFun hgw 0
    rw [hσ, hgv] at this
    simp only [Pi.smul_apply, v, smul_eq_mul, mul_one] at this
    exact Finset.mem_image.2 ⟨σ, Finset.mem_univ _, this⟩
  have h1 := Finset.card_le_card hsub
  have h2' := Finset.card_image_le (s := (Finset.univ : Finset (K ≃+* K))) (f := fun σ => σ c)
  have h3 : (Finset.univ.filter fun u : K => u ≠ 0 ∧ u ≠ 1).card = Fintype.card K - 2 := by
    have : (Finset.univ.filter fun u : K => u ≠ 0 ∧ u ≠ 1) = (Finset.univ \ {0, 1}) := by
      ext u
      simp [not_or]
    rw [this, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair (zero_ne_one)]
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card] at h2'
  omega

/-- **Orders prime to `31`**: a group of permutations of `𝔽₂^6` fixing `0` whose order is prime to
`31` is not `2`-transitive on the `63` nonzero vectors (orbit–stabilizer gives `62 ∣ |H|`). -/
theorem not_twoTransNZ_of_coprime (H : Subgroup (Perm (Fin 6 → ZMod 2)))
    (h0 : ∀ g ∈ H, g 0 = 0) (hH : ¬ 31 ∣ Nat.card H) : ¬ TwoTransNZ H := by
  classical
  intro h2
  let v : Fin 6 → ZMod 2 := Pi.single 0 1
  let w : Fin 6 → ZMod 2 := Pi.single 1 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrFun h 0
  have hw : w ≠ 0 := fun h => by simpa [w] using congrFun h 1
  have hvw : v ≠ w := fun h => by simpa [v, w] using congrFun h 0
  let S := stabilizer H v
  have horb : orbit S w = {u | u ≠ 0 ∧ u ≠ v} := by
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨g, rfl⟩
      have hgv : ((g : H) : Perm (Fin 6 → ZMod 2)) v = v := mem_stabilizer_iff.1 g.2
      have hg0 := h0 _ (g : H).2
      change ((g : H) : Perm (Fin 6 → ZMod 2)) w ≠ 0 ∧ ((g : H) : Perm (Fin 6 → ZMod 2)) w ≠ v
      exact ⟨fun h => hw (((g : H) : Perm _).injective (h.trans hg0.symm)),
        fun h => hvw.symm (((g : H) : Perm _).injective (h.trans hgv.symm))⟩
    · rintro ⟨hu0, huv⟩
      obtain ⟨g, hg, hgv, hgw⟩ := h2 v w v u hv hw hv hu0 hvw (Ne.symm huv)
      exact ⟨⟨⟨g, hg⟩, mem_stabilizer_iff.2 hgv⟩, hgw⟩
  have hset : ({u | u ≠ 0 ∧ u ≠ v} : Set (Fin 6 → ZMod 2)) =
      ↑((Finset.univ : Finset (Fin 6 → ZMod 2)) \ {0, v}) := by
    ext u
    simp [not_or]
  have hcard : Nat.card (orbit S w) = 62 := by
    rw [horb, hset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_pair hv.symm]
    simp
  have hdvd1 : Nat.card (orbit S w) ∣ Nat.card S := by
    rw [Nat.card_coe_set_eq, ← index_stabilizer]
    exact Subgroup.index_dvd_card _
  have hdvd2 : Nat.card S ∣ Nat.card H := Subgroup.card_subgroup_dvd_card S
  apply hH
  exact (show 31 ∣ 62 by norm_num).trans (hcard ▸ hdvd1.trans hdvd2)
end Exclusions

theorem add_two_lt_two_pow {f : ℕ} (hf : 3 ≤ f) : f + 2 < 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => norm_num
  | succ f hf ih => rw [pow_succ]; omega

/-- **The affine case of Proposition 4.1** (group-theoretic core): under `HeringEven`, a subgroup of
`GL_m(2)`, `m ≥ 5`, transitive and `2`-transitive on the nonzero vectors, is `GL_m(2)`. -/
theorem GL_le_of_hering (hH : HeringEven) {m : ℕ} (hm : 5 ≤ m)
    (G₀ : Subgroup (Perm (Fin m → ZMod 2))) (hle : G₀ ≤ GLV (ZMod 2) (Fin m → ZMod 2))
    (h1 : ∀ v w : Fin m → ZMod 2, v ≠ 0 → w ≠ 0 → ∃ g ∈ G₀, g v = w) (h2 : TwoTransNZ G₀) :
    GLV (ZMod 2) (Fin m → ZMod 2) ≤ G₀ := by
  classical
  obtain ⟨f, a, hf, ha, hfa, ι, hcases⟩ := hH m G₀ hle h1
  have hH2 := h2.map ι
  letI : Fintype (GaloisField 2 f) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 2 f) = 2 ^ f := fintype_card_galoisField 2 f (by omega)
  have hcardH : Nat.card (G₀.map (permCongrHom ι.toEquiv).toMonoidHom) = Nat.card G₀ :=
    Subgroup.card_map_of_injective (permCongrHom ι.toEquiv).injective
  have h4 : 4 ≤ Fintype.card (GaloisField 2 f) ∨ f = 1 := by
    rcases Nat.lt_or_ge f 2 with h | h
    · right; omega
    · left
      rw [hq]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ f := Nat.pow_le_pow_right (by norm_num) h
  rcases hcases with ⟨rfl, hle1⟩ | ⟨ha2, hSL, hΓ⟩ | ⟨ha4, -, B, hBa, hBn, -, hSp⟩ |
      ⟨rfl, hΓ, hdvd⟩ | hm4
  · exfalso
    have hfm : f = m := by omega
    refine not_twoTransNZ_GammaL_one (K := GaloisField 2 f) ?_ _ hle1 hH2
    rw [card_ringAut_galoisField 2 (by omega), hq]
    exact add_two_lt_two_pow (by omega)
  · rcases h4 with h4 | rfl
    · exact absurd hH2 (not_twoTransNZ_GammaL ha2 (by omega) _ hΓ)
    · have ham : a = m := by omega
      subst ham
      have hSLcard := Subgroup.card_le_of_le hSL
      rw [hcardH] at hSLcard
      have : NeZero a := ⟨by omega⟩
      have e1 := card_SLV_mul (GaloisField 2 1) a
      rw [hq, card_GLV] at e1
      rw [hq] at e1
      have e2 := card_GLV (ZMod 2) a
      rw [ZMod.card] at e2
      simp only [pow_one, Nat.add_one_sub_one, mul_one] at e1
      have := Subgroup.eq_of_le_of_card_ge hle (by rw [e2, ← e1]; exact hSLcard)
      rw [this]
  · exact absurd hH2 (not_twoTransNZ_GammaSp (by omega) B hBa hBn _ hSp)
  · rcases h4 with h4 | rfl
    · exact absurd hH2 (not_twoTransNZ_GammaL (by norm_num) (by omega) _ hΓ)
    · have hm6 : m = 6 := by omega
      subst hm6
      exfalso
      refine not_twoTransNZ_of_coprime G₀
        (fun g hg => GammaL_map_zero _ _ (GLV_le_GammaL _ _ (hle hg))) (fun h31 => ?_) h2
      have := h31.trans hdvd
      norm_num at this
  · omega

end GaloisGroups.E2E
import Mathlib
import GaloisGroups.E2E.Main.TheoremACost
import GaloisGroups.E2E.Main.Bridges

/-!
# Theorem 1.1: the running times of the algorithm of Theorem A

On giants and on `3`-transitive groups the algorithm stops after polynomially many steps (at step 3
or 4); on Cameron groups of type `(m, k, r)` with `m ≥ 5` it stops at step 5 at the latest, in time
`poly(n, s, 2^r r!)`, including the order computation on at most `2^r r! + n⁴` generators.

* `cost_stepA3_of_giant`, `cost_stepA4_of_some`, `cost_stepA5_of_some`: the costs along these paths;
* `isGiant_map_permCongr`, `isCameron_map_permCongr`: the hypotheses carried to the labels of `g`;
* `algAWith_theorem11Costs`: **`Theorem11Costs (algAWith ord)`**.
-/

namespace GaloisGroups.E2E

open Polynomial Equiv MulAction

variable {O : GOracle}

/-! ### Costs along the paths -/

theorem cost_stepA3_of_giant {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)}
    (h : ((Core.giantP g a).run O).1 = true) :
    (stepA3 ord g a).cost O = (Core.giantP g a).cost O := by
  simp only [stepA3, Prog.cost_bind]
  rw [if_pos h]
  simp

theorem cost_stepA4_of_some {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)}
    {gens : List (Perm (Fin g.natDegree))}
    (h : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).run O = some gens) :
    (stepA4 ord g a).cost O = (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).cost O +
      (Core.landauLabP g a (g.natDegree ^ 4)).cost O := by
  simp only [stepA4, Prog.cost_bind]
  rw [h]
  simp

theorem cost_stepA5_of_some {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)}
    {gens : List (Perm (Fin g.natDegree))}
    (h : (cameronProg Core.tupleOrbP Core.labResP capLandau g a).run O = some gens) :
    (stepA5 ord g a).cost O = (cameronProg Core.tupleOrbP Core.labResP capLandau g a).cost O +
      (ord g.natDegree gens).cost O := by
  simp only [stepA5, Prog.cost_bind]
  rw [h]
  simp

/-! ### Transport of the hypotheses -/

section Transport

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem isGiant_map_permCongr (e : α ≃ β) {G : Subgroup (Perm α)} (h : IsGiant G) :
    IsGiant (G.map (permCongrHom e).toMonoidHom) := by
  intro σ hσ
  refine ⟨e.symm.permCongr σ, h ?_, ?_⟩
  · rw [Equiv.Perm.mem_alternatingGroup] at hσ ⊢
    rw [Perm.sign_permCongr, hσ]
  · ext x
    simp [Equiv.permCongr_apply]

end Transport

theorem isCameron_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)} {m k r : ℕ}
    (h : IsCameron G m k r) : IsCameron (G.map (permCongrHom e).toMonoidHom) m k r := by
  obtain ⟨hk, hm, hr, h11, e', hb, ht⟩ := h
  have hmap : (G.map (permCongrHom e).toMonoidHom).map (permCongrHom (e.symm.trans e')).toMonoidHom =
      G.map (permCongrHom e').toMonoidHom := by
    rw [Subgroup.map_map]
    congr 1
    ext σ x
    simp [Equiv.permCongr_apply]
  exact ⟨hk, hm, hr, h11, e.symm.trans e', hmap ▸ hb, hmap ▸ ht⟩

/-- The labelled group of `g` is the labelled group of `f` on any labels, relabelled. -/
theorem galLab_prep_eq_map {f g : ℤ[X]} (hdeg : g.natDegree = f.natDegree) (ℓg : Labelling g)
    (ℓf ℓ : Labelling f) (hgal : GalLab f ℓf = (GalLab g ℓg).map (permCongrHom (finCongr hdeg)).toMonoidHom) :
    ∃ σ : Fin f.natDegree ≃ Fin g.natDegree,
      GalLab g ℓg = (GalLab f ℓ).map (permCongrHom σ).toMonoidHom := by
  refine ⟨(ℓ.trans ℓf.symm).trans (finCongr hdeg).symm, ?_⟩
  have h1 : GalLab g ℓg = (GalLab f ℓf).map (permCongrHom (finCongr hdeg).symm).toMonoidHom := by
    rw [hgal, Subgroup.map_map]
    conv_lhs => rw [← Subgroup.map_id (GalLab g ℓg)]
    congr 1
  rw [h1, galLab_relabel ℓ ℓf, Subgroup.map_map]
  congr 1

/-! ### The bound in `X = size f` and `E` -/

theorem final_bound {X E Y K₁ K c : ℕ} (hY : Y ≤ K₁ * (X + 2) ^ K₁) :
    K * (c * (Y + E + 2) ^ 4) ^ K ≤ K * c ^ K * (X + E + 2) ^ (4 * K * (2 * K₁ + 2)) := by
  have h1 : Y + 2 ≤ (X + 2) ^ (2 * K₁ + 1) := add_two_le_pow_of_le hY
  have h2 : (X + 2) ^ (2 * K₁ + 1) ≤ (X + E + 2) ^ (2 * K₁ + 1) := Nat.pow_le_pow_left (by omega) _
  have h3 : E + 2 ≤ (X + E + 2) ^ (2 * K₁ + 1) := (show E + 2 ≤ X + E + 2 by omega).trans
    (Nat.le_self_pow (by omega) _)
  have h4 : Y + E + 2 ≤ (X + E + 2) ^ (2 * K₁ + 2) := by
    have : 2 * (X + E + 2) ^ (2 * K₁ + 1) ≤ (X + E + 2) ^ (2 * K₁ + 2) :=
      calc 2 * (X + E + 2) ^ (2 * K₁ + 1) ≤ (X + E + 2) * (X + E + 2) ^ (2 * K₁ + 1) :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (X + E + 2) ^ (2 * K₁ + 2) := by ring
    omega
  calc K * (c * (Y + E + 2) ^ 4) ^ K
      ≤ K * (c * ((X + E + 2) ^ (2 * K₁ + 2)) ^ 4) ^ K :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left h4 _)) _)
    _ = K * c ^ K * (X + E + 2) ^ (4 * K * (2 * K₁ + 2)) := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← mul_assoc]
        ring_nf

theorem cost_stepA4_of_none {ord : OrderProg} {g : ℤ[X]} {a : List (ℚ × ℚ)}
    (h : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).run O = none) :
    (stepA4 ord g a).cost O =
      (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).cost O +
        (stepA5 ord g a).cost O := by
  simp only [stepA4, Prog.cost_bind]
  rw [h]

theorem cost_algAWith_eq {ord : OrderProg} (f : ℤ[X])
    (hdeg : ((prepP f).run O).1.natDegree = f.natDegree) :
    (algAWith ord f).cost O = (prepP f).cost O +
      (coreA ord ((prepP f).run O).1 ((prepP f).run O).2.1).cost O := by
  simp only [algAWith, Prog.cost_bind]
  rw [dif_pos hdeg]
  simp

theorem base_le_pow4 (V : ℕ) : V ≤ V ^ 4 := by
  rcases Nat.eq_zero_or_pos V with rfl | h
  · simp
  · exact Nat.le_self_pow (by norm_num) V

/-- **Theorem 1.1** for `algAWith ord`: `poly(n, s)` on giants and on `3`-transitive groups,
`poly(n, s, 2^r r!)` on Cameron groups of type `(m, k, r)` with `m ≥ 5`. -/
theorem algAWith_theorem11Costs {ord : OrderProg} (hord : IsOrderAlg ord) :
    Theorem11Costs (algAWith ord) := by
  intro O hO hA hLit hAut
  obtain ⟨K₁, hK₁⟩ := prep_cost hO hA
  obtain ⟨KP, hKP⟩ := (Core.primTest_isPrimitivityTestAlg O hO).2 hA
  obtain ⟨KL, -, hKL⟩ := (Core.landauLabP_isLandauLabSepAlg O hO).2 hA
  obtain ⟨KG, hKG⟩ := (Core.giantP_isGiantTestAlg O hO).2 hA
  obtain ⟨KA, hKA⟩ := algA3_cost O ((Core.stabOrbP_isStabOrbitsAlg O hO).2 hA)
    ((Core.tupleOrbP_isResolventTupleOrbitsAlg O hO).2 hA) ((Core.giantP_isGiantTestAlg O hO).2 hA)
    ((Core.landauLabP_isLandauLabAlg O hO).2 hA)
  have hcamA := _root_.GaloisGroups.isCameronBranchAlg_cameronProg
    Core.tupleOrbP_isResolventTupleOrbitsAlg Core.labResP_isLabelledResolventAlg
    capLandau_isLandauLabSepAlg
  obtain ⟨KC, hKCc, -⟩ := (hcamA O hO).2 hA
  obtain ⟨KO, hKO⟩ := hord.2 O hO
  have hA3 := algA3_isA3BranchAlg Core.stabOrbP_isStabOrbitsAlg
    Core.tupleOrbP_isResolventTupleOrbitsAlg Core.giantP_isGiantTestAlg
    Core.landauLabP_isLandauLabAlg (heringEven_of_literature hLit)
  set c24 := Nat.factorial 24 + 1
  -- coefficient and exponent of the final bound
  set D := K₁ + KP + KL * c24 ^ KL + KG * 2 ^ KG + KA + KL * 2 ^ KL + KC + KO * 4 ^ KO
  set Ex := K₁ + 4 * (KP + KL + KG + KA + KC + KO) * (2 * K₁ + 2)
  refine ⟨D * 8 + Ex, fun f hf ℓ => ?_⟩
  set g := ((prepP f).run O).1
  set a := ((prepP f).run O).2.1
  set n := g.natDegree
  obtain ⟨hdeg, ℓg, ℓf, hgood, hlab, hgal⟩ := (prepP_isPrepA3Alg O hO).1 f hf
  obtain ⟨σ, hσ⟩ := galLab_prep_eq_map hdeg ℓg ℓf ℓ hgal
  set X := polySize f
  set Y := inSize g a
  obtain ⟨hcp, hY⟩ := hK₁ f
  have hnY : n ≤ Y := (Core.natDegree_le_polySize g).trans (by unfold Y inSize; omega)
  have hpY : polySize g ≤ Y := by unfold Y inSize; omega
  have hP := (Core.primTest_isPrimitivityTestAlg O hO).1 g hgood.1 hgood.2.1
  have hGi := (Core.giantP_isGiantTestAlg O hO).1 hLit.sixTransitive g a ℓg hgood
  obtain ⟨hyes, hno⟩ := (hA3 O hO).1 hLit g a ℓg hgood
  -- the bounds of the terms for an exponent shift `E`
  have tP : ∀ E, (Core.primTest g).cost O ≤ KP * (1 * (Y + E + 2) ^ 4) ^ KP := fun E =>
    (hKP g).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := base_le_pow4 (Y + E + 2); omega) _))
  have tL24 : ∀ E, n ≤ 24 → (Core.landauLabP g a n.factorial).cost O ≤
      KL * (c24 * (Y + E + 2) ^ 4) ^ KL := fun E h24 => by
    refine (hKL g a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
    have hf24 : n.factorial ≤ Nat.factorial 24 := Nat.factorial_le h24
    have h4 := base_le_pow4 (Y + E + 2)
    have hP1 : 1 ≤ (Y + E + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
    have hm : Nat.factorial 24 ≤ Nat.factorial 24 * (Y + E + 2) ^ 4 := Nat.le_mul_of_pos_right _ hP1
    have he : c24 * (Y + E + 2) ^ 4 = Nat.factorial 24 * (Y + E + 2) ^ 4 + (Y + E + 2) ^ 4 := by
      show (Nat.factorial 24 + 1) * _ = _
      ring
    omega
  have tG : ∀ E, (Core.giantP g a).cost O ≤ KG * (2 * (Y + E + 2) ^ 4) ^ KG := fun E =>
    (hKG g a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := base_le_pow4 (Y + E + 2); omega) _))
  have tA3 : ∀ E, (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).cost O ≤
      KA * (1 * (Y + E + 2) ^ 4) ^ KA := fun E =>
    (hKA g a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := base_le_pow4 (Y + E + 2); omega) _))
  have tL4 : ∀ E, (Core.landauLabP g a (n ^ 4)).cost O ≤ KL * (2 * (Y + E + 2) ^ 4) ^ KL :=
    fun E => (hKL g a _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by
      have := base_le_pow4 (Y + E + 2)
      have : n ^ 4 ≤ (Y + E + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      omega) _))
  -- the conversion to `X` and the final constant
  have conv : ∀ E (K c : ℕ), K * (c * (Y + E + 2) ^ 4) ^ K ≤
      K * c ^ K * (X + E + 2) ^ (4 * K * (2 * K₁ + 2)) := fun E K c => final_bound hY
  have fin : ∀ E S, S ≤ D * 8 * (X + E + 2) ^ Ex →
      (prepP f).cost O + S ≤ (D * 8 + Ex) * (X + E + 2) ^ (D * 8 + Ex) := by
    intro E S hS
    have h1 : (prepP f).cost O ≤ K₁ * (X + E + 2) ^ Ex :=
      hcp.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by omega) _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))
    have h2 : (X + E + 2) ^ Ex ≤ (X + E + 2) ^ (D * 8 + Ex) := Nat.pow_le_pow_right (by omega) (by omega)
    have h4 : K₁ * (X + E + 2) ^ Ex ≤ Ex * (X + E + 2) ^ Ex := Nat.mul_le_mul_right _ (by omega)
    have h5 : (D * 8 + Ex) * (X + E + 2) ^ Ex ≤ (D * 8 + Ex) * (X + E + 2) ^ (D * 8 + Ex) :=
      Nat.mul_le_mul_left _ h2
    have h6 : (D * 8 + Ex) * (X + E + 2) ^ Ex = D * 8 * (X + E + 2) ^ Ex + Ex * (X + E + 2) ^ Ex := by
      ring
    omega
  have hEx : ∀ K, K ≤ KP + KL + KG + KA + KC + KO → 4 * K * (2 * K₁ + 2) ≤ Ex := fun K hK => by
    show 4 * K * (2 * K₁ + 2) ≤ K₁ + 4 * (KP + KL + KG + KA + KC + KO) * (2 * K₁ + 2)
    have := Nat.mul_le_mul_right (2 * K₁ + 2) (Nat.mul_le_mul_left 4 hK)
    omega
  have pw : ∀ E K, 4 * K * (2 * K₁ + 2) ≤ Ex → ∀ c, K * c ^ K ≤ D →
      K * c ^ K * (X + E + 2) ^ (4 * K * (2 * K₁ + 2)) ≤ D * (X + E + 2) ^ Ex := by
    intro E K hK c hc
    exact Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hK)
  have eP := pw 0 KP (hEx _ (by omega)) 1 (by simp; omega)
  rw [cost_algAWith_eq f hdeg]
  refine ⟨fun hgi => ?_, fun h3 => ?_, fun m k r hC h5 => ?_⟩
  · -- giants
    have hG' : IsGiant (GalLab g ℓg) := hσ ▸ isGiant_map_permCongr σ hgi
    have hc := cost_coreA_le (ord := ord) (B₂ := KG * (2 * (Y + 0 + 2) ^ 4) ^ KG) (tP 0) (tL24 0)
      (fun _ hn => by rw [cost_stepA3_of_giant ((hGi (by omega)).1.2 hG')]; exact tG 0)
    refine fin 0 _ (hc.trans ?_)
    have e1 := (conv 0 KP 1).trans eP
    have e2 := (conv 0 KL c24).trans (pw 0 KL (hEx _ (by omega)) c24 (by omega))
    have e3 := (conv 0 KG 2).trans (pw 0 KG (hEx _ (by omega)) 2 (by omega))
    have : D * 8 * (X + 0 + 2) ^ Ex = 8 * (D * (X + 0 + 2) ^ Ex) := by ring
    omega
  · -- `3`-transitive groups
    have h3g : IsKTransitiveGal g 3 := by
      rwa [isKTransitiveGal_iff ℓf, hgal, threeTrans_map_iff, ← isKTransitiveGal_iff ℓg] at h3
    obtain ⟨gens, hrun3, -⟩ := hyes h3g
    have hs3 : 24 < n → (stepA3 ord g a).cost O ≤
        KG * (2 * (Y + 0 + 2) ^ 4) ^ KG + (KA * (1 * (Y + 0 + 2) ^ 4) ^ KA +
          KL * (2 * (Y + 0 + 2) ^ 4) ^ KL) := by
      intro hn
      refine cost_stepA3_le (tG 0) ?_
      rw [cost_stepA4_of_some hrun3]
      exact Nat.add_le_add (tA3 0) (tL4 0)
    have hc := cost_coreA_le (ord := ord) (tP 0) (tL24 0) (fun _ hn => hs3 hn)
    refine fin 0 _ (hc.trans ?_)
    have e1 := (conv 0 KP 1).trans eP
    have e2 := (conv 0 KL c24).trans (pw 0 KL (hEx _ (by omega)) c24 (by omega))
    have e3 := (conv 0 KG 2).trans (pw 0 KG (hEx _ (by omega)) 2 (by omega))
    have e4 := (conv 0 KA 1).trans (pw 0 KA (hEx _ (by omega)) 1 (by simp; omega))
    have e5 := (conv 0 KL 2).trans (pw 0 KL (hEx _ (by omega)) 2 (by omega))
    have : D * 8 * (X + 0 + 2) ^ Ex = 8 * (D * (X + 0 + 2) ^ Ex) := by ring
    omega
  · -- Cameron groups
    have hC' : IsCameron (GalLab g ℓg) m k r := hσ ▸ isCameron_map_permCongr σ hC
    set E := 2 ^ r * r.factorial
    have tC : (Literature → AutAlternating → IsPrimitiveGal g →
        (cameronProg Core.tupleOrbP Core.labResP capLandau g a).cost O ≤
          KC * (1 * (Y + E + 2) ^ 4) ^ KC) := fun hL hA' hprim =>
      (hKCc hL hA' g a ℓg m k r hgood hprim hC' h5).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by have := base_le_pow4 (Y + E + 2); omega) _))
    have hTO : TupSpecO O Core.tupleOrbP := fun f a ℓ t hg =>
      ((Core.tupleOrbP_isResolventTupleOrbitsAlg O hO).1 f a ℓ t hg).2
    have hs3 : (Core.primTest g).run O = true → 24 < n → (stepA3 ord g a).cost O ≤
        KG * (2 * (Y + E + 2) ^ 4) ^ KG + (KA * (1 * (Y + E + 2) ^ 4) ^ KA +
          (KL * (2 * (Y + E + 2) ^ 4) ^ KL + (KC * (1 * (Y + E + 2) ^ 4) ^ KC +
            KO * (4 * (Y + E + 2) ^ 4) ^ KO))) := by
      intro hp hn
      have hprim : IsPrimitiveGal g := hP.1 hp
      refine cost_stepA3_le (tG E) ?_
      cases hrun3 : (algA3 Core.stabOrbP Core.tupleOrbP Core.giantP Core.landauLabP g a).run O with
      | some gens =>
        rw [cost_stepA4_of_some hrun3]
        exact (Nat.add_le_add (tA3 E) (tL4 E)).trans (by omega)
      | none =>
        rw [cost_stepA4_of_none hrun3]
        obtain ⟨gens, hgens⟩ := ((hcamA O hO).1 hLit hAut g a ℓg hgood hprim).2 m k r hC' h5
        rw [cost_stepA5_of_some hgens]
        have hlen : gens.length ≤ E + n ^ 4 := length_cameronProg_le_of_cameron hTO
          (Core.labResP_isLabelledResolventAlg O hO).1 hO.lll hO.fhs hLit.sixTransitive
          (_root_.GaloisGroups.imrichMiller_of_E2E hLit.imrichMiller)
          (_root_.GaloisGroups.sabidussi_of_E2E hLit.sabidussi)
          (capLandau_isLandauLabSepAlg O hO).1 hgood hprim hC' h5 hgens
        have tO : (ord n gens).cost O ≤ KO * (4 * (Y + E + 2) ^ 4) ^ KO := by
          refine (hKO n gens).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))
          have h4 := base_le_pow4 (Y + E + 2)
          have : n ^ 4 ≤ (Y + E + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          omega
        have := tA3 E
        have := tC hLit hAut hprim
        have tO' : (ord g.natDegree gens).cost O ≤ KO * (4 * (Y + E + 2) ^ 4) ^ KO := tO
        omega
    have hc := cost_coreA_le (ord := ord) (tP E) (tL24 E) hs3
    refine fin E _ (hc.trans ?_)
    have e1 := (conv E KP 1).trans (pw E KP (hEx _ (by omega)) 1 (by simp; omega))
    have e2 := (conv E KL c24).trans (pw E KL (hEx _ (by omega)) c24 (by omega))
    have e3 := (conv E KG 2).trans (pw E KG (hEx _ (by omega)) 2 (by omega))
    have e4 := (conv E KA 1).trans (pw E KA (hEx _ (by omega)) 1 (by simp; omega))
    have e5 := (conv E KL 2).trans (pw E KL (hEx _ (by omega)) 2 (by omega))
    have e6 := (conv E KC 1).trans (pw E KC (hEx _ (by omega)) 1 (by simp; omega))
    have e7 := (conv E KO 4).trans (pw E KO (hEx _ (by omega)) 4 (by omega))
    have : D * (X + E + 2) ^ Ex * 8 ≤ D * 8 * (X + E + 2) ^ Ex := le_of_eq (by ring)
    omega

end GaloisGroups.E2E

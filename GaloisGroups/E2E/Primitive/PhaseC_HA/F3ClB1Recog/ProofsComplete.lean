import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ProofsAux

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

/-!
# Completeness of `f3ClB1RecogP` (`F3ClB1Recog/ProofsComplete.lean`)

Exports `f3ClB1RecogP_complete`.
-/

noncomputable section

private theorem f3ClB1RecogP_complete_unitary (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ)
    (hLarge : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (p f0 a0 : ℕ) (hFact : Fact p.Prime) (hf0 : 1 ≤ f0) (ha14 : 14 ≤ a0)
    (hn_eq : f.natDegree = (p ^ (2 * f0)) ^ a0)
    (σ : GaloisField p (2 * f0) ≃+* GaloisField p (2 * f0))
    (B : (Fin a0 → GaloisField p (2 * f0)) → (Fin a0 → GaloisField p (2 * f0)) →
      GaloisField p (2 * f0))
    (hσσ : σ.symm = σ) (hσne : σ ≠ RingEquiv.refl _) (hB : IsHermitianForm σ B)
    (ι : Fin f.natDegree ≃ (Fin a0 → GaloisField p (2 * f0)))
    (hVT : VTrans (GaloisField p (2 * f0)) a0 ≤ Geometry.tr ι (GalLab f ℓ))
    (hAGL : Geometry.tr ι (GalLab f ℓ) ≤
      AGammaL (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)))
    (hSU : SUV (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)) B ≤
      Geometry.tr ι (GalLab f ℓ))
    (hGam : (Geometry.tr ι (GalLab f ℓ) ⊓
        MulAction.stabilizer (Perm (Fin a0 → GaloisField p (2 * f0)))
          (0 : Fin a0 → GaloisField p (2 * f0))) ≤
      GammaUV (GaloisField p (2 * f0)) (Fin a0 → GaloisField p (2 * f0)) B)
    (hrun_none : (f3ClB1RecogP f a).run O = none) : False := by
  have : Fact p.Prime := hFact
  have hp : p.Prime := hFact.out
  let n := f.natDegree
  let G := GalLab f ℓ
  let fDeg := 2 * f0
  let d := fDeg * a0
  let q := p ^ fDeg
  have hsep : Core.SepInput f a ℓ :=
    ⟨hg.1, (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable, hg.2.2⟩
  let out3 := (Core.setOrbP f a 3).run O
  let o2 := (tupleOrbFastP f a 2).run O
  have hout3 : Geometry.OrbitOK G out3 :=
    ⟨(Core.setOrb_spec hO hg 3).1, (Core.setOrb_spec hO hg 3).2.2⟩
  have ho2 := tupleOrbFastP_spec hO hg 2
  have hpd : p ^ d = n := by change p ^ ((2 * f0) * a0) = f.natDegree; rw [hn_eq, ← pow_mul]
  have hd14 : 14 ≤ d := by
    have : 2 * 14 ≤ fDeg * a0 := Nat.mul_le_mul (by omega) ha14; omega
  have hn2 : 2 ≤ n := by
    rw [← hpd]; calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos (by omega)
  have hfac : factorPrimePow? n = some (p, d) := by
    rw [← hpd]; exact factorPrimePow?_complete hp (by omega)
  have ho8 : (Core.landauLabP f a (n ^ 8)).run O = none :=
    (Core.landauLab_spec hO hsep (Nat.one_le_pow 8 n (by omega))).2 hLarge
  let o4? : Option (List (List (Fin 4 ↪ Fin n))) :=
    if p == 2 ∧ 15 ≤ d then some ((tupleOrbFastP f a 4).run O) else none
  have htry_none : tryAllCands? (by omega : 0 < n) p d out3 o2 o4? = none := by
    rw [← f3ClB1RecogP_run_eq O f a hn2 hfac hd14 ho8]
    exact hrun_none
  have hfDeg_mem : fDeg ∈ divisorsOf d :=
    (divisorsOf_mem (by omega) (by omega)).2 ⟨a0, rfl⟩
  have hbody_none := List.findSome?_eq_none_iff.1 htry_none fDeg hfDeg_mem
  have ha0_div : d / fDeg = a0 := Nat.mul_div_cancel_left a0 (by omega)
  have hq3 : 3 ≤ q := by
    have hp2 : 2 ≤ p := hp.two_le
    calc 3 ≤ 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ fDeg := Nat.pow_le_pow_right hp.pos (by omega)
  let K := GaloisField p (2 * f0)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * f0) (by omega)]
  have hcstar_iff : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      (({x, y, z} : Finset (Fin n)) ∈ Geometry.Cstar G ↔ AffOnLine (K := K) (ι x) (ι y) (ι z)) :=
    fun x y z hxy hxz hyz =>
      Geometry.cstar_iff_aff ι (by omega) hAGL
        (fun a b c hab hac hbc hnc =>
          unitary_hmany_of_suV hPrimLit.wittGeneral hf0 (by omega) hσσ hσne hB ι hVT hSU hab hac hbc hnc)
        hxy hxz hyz
  obtain ⟨ac, hExt3⟩ := extractAffGeom3?_complete (p := p) (fDeg := fDeg) (a0 := a0)
    (by omega) (by omega) rfl hq3 (by omega) hn_eq hout3 ι hcstar_iff
  obtain ⟨_, _, _, hOps, e, ι', hC', _, hOr', _, _, hRel'⟩ :=
    extractAffGeom3?_sound hLit (by omega) (by omega) rfl hn_eq hout3 hExt3
  let _ : Field (FFCarrier q ac.ops) := ac.ops.toField hOps
  have hψ_AGL : ι.symm.trans ι' ∈ AGammaL K (Fin a0 → K) := by
    apply hLit.ftpgAffine K a0 (by omega) (by rw [hcardK]; omega) (ι.symm.trans ι')
    intro u v w huv
    have hxy : ι.symm u ≠ ι.symm v := ι.symm.injective.ne huv
    have hrel1 : Geometry.lineRel G (ι.symm u) (ι.symm v) (ι.symm w) ↔ AffOnLine (K := K) u v w := by
      unfold Geometry.lineRel
      by_cases hwu : w = u
      · subst hwu; simp only [true_or, true_iff]; exact ⟨0, by simp⟩
      by_cases hwv : w = v
      · subst hwv; simp only [true_or, or_true, true_iff]; exact ⟨1, by simp⟩
      have h1 : ι.symm w ≠ ι.symm u := ι.symm.injective.ne hwu
      have h2 : ι.symm w ≠ ι.symm v := ι.symm.injective.ne hwv
      simp only [h1, h2, false_or]
      simpa [Equiv.apply_symm_apply] using hcstar_iff (ι.symm u) (ι.symm v) (ι.symm w) hxy h1.symm h2.symm
    rw [← hrel1, hRel']
    rfl
  obtain ⟨ψ₀, hψ₀_GL, hψ₀0, htr_eq⟩ := shift_AGammaL_to_GammaL ι ι' hVT hψ_AGL
  obtain ⟨B', hB', _, hSU'_eq, hGam'_eq⟩ := conj_hermForm_and_suV (by omega) hB hψ₀_GL
  set G₀' := Geometry.tr ι' G ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)
  have hSU' : SUV K (Fin a0 → K) B' ≤ G₀' := by
    intro g hg
    rw [hSU'_eq] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    refine ⟨htr_eq ▸ Subgroup.mem_map_of_mem _ (hSU hh), ?_⟩
    change ψ₀ (h (ψ₀⁻¹ 0)) = 0
    have h0 : ψ₀⁻¹ 0 = 0 := ψ₀.injective (by simp [hψ₀0])
    obtain ⟨L, hLh, _⟩ := hh.1
    have hh0 : h 0 = 0 := by rw [hLh]; exact L.map_zero
    rw [h0, hh0, hψ₀0]
  have hGam' : G₀' ≤ GammaUV K (Fin a0 → K) B' := by
    rintro g ⟨hg_tr, hg0⟩
    rw [htr_eq] at hg_tr
    obtain ⟨h, hh, rfl⟩ := hg_tr
    have h0 : ψ₀⁻¹ 0 = 0 := ψ₀.injective (by simp [hψ₀0])
    have hh0 : h 0 = 0 := by
      change ψ₀ (h (ψ₀⁻¹ 0)) = 0 at hg0
      rw [h0] at hg0; exact ψ₀.injective (hg0.trans hψ₀0.symm)
    rw [hGam'_eq]
    exact Subgroup.mem_map_of_mem _ (hGam ⟨hh, hh0⟩)
  obtain ⟨hFrob_ok, hσ_pow⟩ := checkFrobAut_pow_q0 hf0 ac.ops hOps e
  have hσ_eq : ∀ x : Fin q, σ (e ⟨x⟩) = e ⟨ac.ops.pow x (p ^ f0)⟩ := hσ_pow σ hσσ hσne
  obtain ⟨v₀, _, hv₀_ne, hBv₀, _, _⟩ :=
    exists_hyperbolic_pair_hermitian hσσ hσne hB' (by rw [Module.finrank_fin_fun]; omega)
  have horig0 : ι' ac.origin = 0 := funext fun j => by
    rw [hC', congrFun hOr' j]; exact map_zero e
  let z0 : Fin n := ι'.symm v₀
  have hz0_ne : z0 ≠ ac.origin := fun h => by
    change ι'.symm v₀ = ac.origin at h
    exact hv₀_ne (by rw [← ι'.apply_symm_apply v₀, h, horig0])
  have horb' : ∀ v : Fin a0 → K, v ≠ 0 →
      n ≤ 4 * q * q * Nat.card (MulAction.orbit G₀' v) := fun v hv => by
    have h1 := unitary_orbit_card_ge hPrimLit.wittGeneral hf0 (by omega) hσσ hσne hB' hSU' hv
    change f.natDegree ≤ _
    rw [hn_eq]; convert h1 using 1; ring
  let Z := g0OrbitOf ac.origin z0 o2
  have hZ_mem : Z ∈ candidateOrbits n q ac.origin o2 :=
    candidateOrbits_complete ι' horig0 ho2.2 horb' hz0_ne
  obtain ⟨_, hZ_iff⟩ := g0OrbitOf_spec ho2.2 hz0_ne
  have hB'Z : ∀ z ∈ Z, B' (fun j => e ⟨ac.coord z j⟩) (fun j => e ⟨ac.coord z j⟩) = 0 := by
    intro z hz
    have hfun : (fun j => e ⟨ac.coord z j⟩) = ι' z := funext fun j => (hC' z j).symm
    rw [hfun]
    obtain ⟨g, hg, hgo, hgz⟩ := (hZ_iff z).1 hz
    have hg'0 : ι'.permCongr g ∈ G₀' := ⟨Geometry.permCongr_mem_tr hg, by
      change ι' (g (ι'.symm 0)) = 0; rw [← horig0, Equiv.symm_apply_apply, hgo, horig0]⟩
    obtain ⟨_, ρ, c, _, _, hBg⟩ := hGam' hg'0
    have hz_eq : ι' z = (ι'.permCongr g) v₀ := by
      change ι' z = ι' (g (ι'.symm v₀)); rw [hgz]
    rw [hz_eq, hBg, hBv₀, map_zero, mul_zero]
  have hZ_all_iso : ∀ v : Fin a0 → K, v ≠ 0 → B' v v = 0 → ι'.symm v ∈ Z := by
    intro v hv hBv
    obtain ⟨g', hg'SU, hg'v⟩ :=
      (hPrimLit.classicalPolarTrans.1 p f0 a0 σ B' hf0 (by omega) hσσ hσne hB').1 v₀ v hv₀_ne hv hBv₀ hBv
    have hg'0 := hSU' hg'SU
    obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'0.1
    rw [hZ_iff]
    refine ⟨g, hg, ?_, ?_⟩
    · apply ι'.injective; rw [← hgg', horig0]; exact hg'0.2
    · apply ι'.injective; rw [← hgg', Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hg'v
  have hB'uniq : ∀ B'' : (Fin a0 → K) → (Fin a0 → K) → K,
      (∀ x y z, B'' x (y + z) = B'' x y + B'' x z) →
      (∀ c x y, B'' x (c • y) = c * B'' x y) →
      (∀ x y, B'' x y = σ (B'' y x)) →
      (∀ z ∈ Z, B'' (fun j => e ⟨ac.coord z j⟩) (fun j => e ⟨ac.coord z j⟩) = 0) →
      ∃ c : K, σ c = c ∧ ∀ u v, B'' u v = c * B' u v := by
    intro B'' hadd'' hsmul'' hsym'' hZ''
    refine hermForm_unique_of_vanish_isotropic hσσ hσne hB' (by rw [Module.finrank_fin_fun]; omega)
      B'' hadd'' hsmul'' hsym'' fun v hv => ?_
    by_cases hv0 : v = 0
    · subst hv0; simpa using hsmul'' 0 0 0
    · have h := hZ'' (ι'.symm v) (hZ_all_iso v hv0 hv)
      have hfun : (fun j => e ⟨ac.coord (ι'.symm v) j⟩) = v := funext fun j => by
        rw [← hC', Equiv.apply_symm_apply]
      rwa [hfun] at h
  obtain ⟨hMat, hhMat⟩ := solveUnitaryForm?_complete (by omega) ac.ops hOps
    (fun x => ac.ops.pow x (p ^ f0)) hFrob_ok ac.coord Z e σ hσσ hσ_eq B' hB' hB'Z hB'uniq
  dsimp only at hbody_none
  split at hbody_none
  · cases hbody_none
  · have hcond : 14 ≤ d / fDeg ∧ (fDeg % 2 == 0) = true := ⟨by omega, by simp [fDeg]⟩
    rw [ite_eq_left hcond] at hbody_none
    have hf0_div : fDeg / 2 = f0 := by omega
    have hE3' : ∀ (a0' : ℕ) (h : a0' = a0),
        extractAffGeom3? (by omega : 0 < n) (p ^ fDeg) a0' out3 = some (h.symm ▸ ac) := by
      intro a0' h; subst a0'; exact hExt3
    rw [hE3' (d / fDeg) ha0_div] at hbody_none
    dsimp only at hbody_none
    have hFrob' : ∀ (a0' : ℕ) (h : a0' = a0),
        (!checkFrobAut (p ^ fDeg) (h.symm ▸ ac).ops (fun x => (h.symm ▸ ac).ops.pow x (p ^ (fDeg / 2)))) = false := by
      intro a0' h; subst a0'; rw [hf0_div, hFrob_ok]; rfl
    rw [hFrob' (d / fDeg) ha0_div] at hbody_none
    simp only [Bool.false_eq_true, ↓reduceIte] at hbody_none
    have hZ_mem' : ∀ (a0' : ℕ) (h : a0' = a0),
        Z ∈ candidateOrbits n (p ^ fDeg) (h.symm ▸ ac).origin o2 := by
      intro a0' h; subst a0'; exact hZ_mem
    have hz := List.findSome?_eq_none_iff.1 hbody_none Z (hZ_mem' (d / fDeg) ha0_div)
    have hhMat' : ∀ (a0' : ℕ) (h : a0' = a0),
        solveUnitaryForm? (h.symm ▸ ac).ops (fun x => (h.symm ▸ ac).ops.pow x (p ^ (fDeg / 2)))
          a0' (h.symm ▸ ac).coord Z = some (h.symm ▸ hMat) := by
      intro a0' h; subst a0'; rw [hf0_div]; exact hhMat
    rw [hhMat' (d / fDeg) ha0_div] at hz; cases hz

private theorem orth_q2_complete_geom (hPrimLit : PrimitiveLiterature)
    {n p fDeg a0 : ℕ} (hp2 : p = 2) (hf1 : fDeg = 1) (hFact : Fact p.Prime)
    [Fintype (GaloisField p fDeg)]
    (hn : 0 < n) (ha15 : 15 ≤ a0) (hn_eq : n = (p ^ fDeg) ^ a0)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {G : Subgroup (Perm (Fin n))} (ι : Fin n ≃ (Fin a0 → GaloisField p fDeg))
    (hVT : VTrans (GaloisField p fDeg) a0 ≤ Geometry.tr ι G)
    (hAGL : Geometry.tr ι G ≤ AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hOm : OmegaV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q ≤ Geometry.tr ι G)
    {out3 : List (List (Finset (Fin n)))} (hout3 : Geometry.OrbitOK G out3)
    {o4 : List (List (Fin 4 ↪ Fin n))}
    (ho4_cov : ∀ t : Fin 4 ↪ Fin n, ∃ B ∈ o4, t ∈ B)
    (ho4_eq_iff : ∀ t₁ t₂ : Fin 4 ↪ Fin n, (∃ B ∈ o4, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂)
    (ho4_closed : ∀ B ∈ o4, ∀ t ∈ B, ∀ π ∈ G, t.trans π.toEmbedding ∈ B) :
    ∃ (ac2 : AffCoords n 2 a0) (ac : AffCoords n (p ^ fDeg) a0)
      (hOps : checkFieldOps (p ^ fDeg) ac.ops = true)
      (e : let _ : Field (FFCarrier (p ^ fDeg) ac.ops) := ac.ops.toField hOps;
        FFCarrier (p ^ fDeg) ac.ops ≃+* GaloisField p fDeg)
      (ι' : Fin n ≃ (Fin a0 → GaloisField p fDeg)),
      extractAffGeom2? hn a0 out3 o4 = some ac2 ∧
      (∀ (hq2 : (p ^ fDeg == 2) = true),
        ac = ⟨cast (by rw [beq_iff_eq.1 hq2]) ac2.ops, ac2.origin,
          cast (by rw [beq_iff_eq.1 hq2]) ac2.coord, cast (by rw [beq_iff_eq.1 hq2]) ac2.uncoord⟩) ∧
      (∀ x j, ι' x j = e ⟨ac.coord x j⟩) ∧
      ac.coord ac.origin = (fun _ => ac.ops.zero) ∧
      ι.symm.trans ι' ∈ AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) := by
  subst hp2; subst hf1
  have hn2_eq : n = 2 ^ a0 := by simpa using hn_eq
  obtain ⟨hW_ι0, ac2, hExt2⟩ := extractAffGeom2?_complete hPrimLit.wittGeneral
    hPrimLit.classicalPolarTrans hn ha15 hn2_eq Q hQnd ι hVT hAGL hOm
    hout3 ho4_cov ho4_eq_iff ho4_closed
  obtain ⟨_, _, hOps, e, ι', hC', _, hOr', _, _, hW_ι'⟩ :=
    extractAffGeom2?_sound hn hn2_eq hout3 ho4_cov ho4_eq_iff hExt2
  have hcard2 : Nat.card (GaloisField 2 1) = 2 := by
    rw [GaloisField.card 2 1 (by norm_num)]; norm_num
  have hψ_AGL : ι.symm.trans ι' ∈ AGammaL (GaloisField 2 1) (Fin a0 → GaloisField 2 1) := by
    suffices h : ι.symm.trans ι' ∈ AGL (GaloisField 2 1) (Fin a0 → GaloisField 2 1) by
      obtain ⟨L, hL, b, hb⟩ := h
      exact ⟨L, GLV_le_GammaL _ _ hL, b, hb⟩
    apply Geometry.mem_AGL_of_planes hcard2
    intro s hs
    obtain ⟨u, v, w, t, huv, huw, hut, hvw, hvt, hwt, rfl⟩ := Geometry.card_eq_four hs.1
    obtain ⟨_, hs4⟩ := Geometry.sum_four_id huv huw hut hvw hvt hwt
    have ht_eq : t = u + v + w := Geometry.eq_of_add_two hcard2 (by rw [add_comm]; exact hs4 ▸ hs.2)
    let ψ : Perm (Fin a0 → GaloisField 2 1) := ι.symm.trans ι'
    have hψt : ψ t = ψ u + ψ v + ψ w := by
      apply ι'.symm.injective
      have h1 := hW_ι0 (ι.symm u) (ι.symm v) (ι.symm w)
        (ι.symm.injective.ne huv) (ι.symm.injective.ne huw) (ι.symm.injective.ne hvw)
      have h2 := hW_ι' (ι.symm u) (ι.symm v) (ι.symm w)
        (ι.symm.injective.ne huv) (ι.symm.injective.ne huw) (ι.symm.injective.ne hvw)
      simp only [Equiv.apply_symm_apply] at h1
      rw [show ι'.symm (ψ t) = ι.symm t by simp [ψ], ht_eq, ← h1, h2]; rfl
    have hne : ∀ {a b : Fin a0 → GaloisField 2 1}, a ≠ b → ψ a ≠ ψ b := fun h => ψ.injective.ne h
    obtain ⟨hc', hs'⟩ := Geometry.sum_four_id (hne huv) (hne huw) (hne hut) (hne hvw) (hne hvt) (hne hwt)
    simp only [Finset.map_insert, Finset.map_singleton, Equiv.coe_toEmbedding]
    exact ⟨hc', by rw [hs', hψt, Geometry.add_self_two hcard2]⟩
  exact ⟨ac2, ac2, hOps, e, ι', hExt2, fun _ => rfl, hC', hOr', hψ_AGL⟩

private theorem f3ClB1RecogP_complete_orth (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ)
    (hLarge : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (p fDeg a0 : ℕ) (hFact : Fact p.Prime) (hfDeg : 1 ≤ fDeg) (ha15 : 15 ≤ a0)
    (hn_eq : f.natDegree = (p ^ fDeg) ^ a0)
    (Q : QuadraticForm (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    (ι : Fin f.natDegree ≃ (Fin a0 → GaloisField p fDeg))
    (hVT : VTrans (GaloisField p fDeg) a0 ≤ Geometry.tr ι (GalLab f ℓ))
    (hAGL : Geometry.tr ι (GalLab f ℓ) ≤
      AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hOm : OmegaV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q ≤
      Geometry.tr ι (GalLab f ℓ))
    (hGam : (Geometry.tr ι (GalLab f ℓ) ⊓
        MulAction.stabilizer (Perm (Fin a0 → GaloisField p fDeg))
          (0 : Fin a0 → GaloisField p fDeg)) ≤
      GammaOV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q)
    (hrun_none : (f3ClB1RecogP f a).run O = none) : False := by
  have : Fact p.Prime := hFact
  have hp : p.Prime := hFact.out
  let n := f.natDegree
  let G := GalLab f ℓ
  let d := fDeg * a0
  let q := p ^ fDeg
  have hsep : Core.SepInput f a ℓ :=
    ⟨hg.1, (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable, hg.2.2⟩
  let out3 := (Core.setOrbP f a 3).run O
  let o2 := (tupleOrbFastP f a 2).run O
  have hout3 : Geometry.OrbitOK G out3 :=
    ⟨(Core.setOrb_spec hO hg 3).1, (Core.setOrb_spec hO hg 3).2.2⟩
  have ho2 := tupleOrbFastP_spec hO hg 2
  have hpd : p ^ d = n := by change p ^ (fDeg * a0) = f.natDegree; rw [hn_eq, ← pow_mul]
  have hd15 : 15 ≤ d := by
    have : 1 * 15 ≤ fDeg * a0 := Nat.mul_le_mul hfDeg ha15; omega
  have hn2 : 2 ≤ n := by
    rw [← hpd]; calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ d := Nat.pow_le_pow_right hp.pos (by omega)
  have hfac : factorPrimePow? n = some (p, d) := by
    rw [← hpd]; exact factorPrimePow?_complete hp (by omega)
  have ho8 : (Core.landauLabP f a (n ^ 8)).run O = none :=
    (Core.landauLab_spec hO hsep (Nat.one_le_pow 8 n (by omega))).2 hLarge
  let o4? : Option (List (List (Fin 4 ↪ Fin n))) :=
    if p == 2 ∧ 15 ≤ d then some ((tupleOrbFastP f a 4).run O) else none
  have ha0_div : d / fDeg = a0 := Nat.mul_div_cancel_left a0 (by omega)
  let K := GaloisField p fDeg
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega)]
  have hGeom : ∃ (ac : AffCoords n q a0) (hOps : checkFieldOps q ac.ops = true)
      (e : let _ : Field (FFCarrier q ac.ops) := ac.ops.toField hOps; FFCarrier q ac.ops ≃+* K)
      (ι' : Fin n ≃ (Fin a0 → K)),
      ((hq2 : (q == 2) = true) → ∃ (o4 : List (List (Fin 4 ↪ Fin n))) (ac2 : AffCoords n 2 a0),
        o4? = some o4 ∧ extractAffGeom2? (by omega) a0 out3 o4 = some ac2 ∧
        ac = ⟨cast (by rw [beq_iff_eq.1 hq2]) ac2.ops, ac2.origin,
          cast (by rw [beq_iff_eq.1 hq2]) ac2.coord, cast (by rw [beq_iff_eq.1 hq2]) ac2.uncoord⟩) ∧
      ((q == 2) ≠ true → extractAffGeom3? (by omega) q a0 out3 = some ac) ∧
      (∀ x j, ι' x j = e ⟨ac.coord x j⟩) ∧
      ac.coord ac.origin = (fun _ => ac.ops.zero) ∧
      ι.symm.trans ι' ∈ AGammaL K (Fin a0 → K) := by
    by_cases hq2 : (q == 2) = true
    · have hq2_eq : p ^ fDeg = 2 := beq_iff_eq.1 hq2
      have hp2 : p = 2 := by
        have h2le : 2 ≤ p := hp.two_le
        have hple : p ≤ p ^ fDeg := le_trans (by simp) (Nat.pow_le_pow_right hp.pos hfDeg)
        omega
      have hf1 : fDeg = 1 := by
        rw [hp2] at hq2_eq
        exact Nat.pow_right_injective (by norm_num) (hq2_eq.trans (pow_one 2).symm)
      have ho4_eq : o4? = some ((tupleOrbFastP f a 4).run O) := by
        simp only [o4?, hp2, beq_self_eq_true, hd15, and_self, ↓reduceIte]
      have h4spec := tupleOrbFastP_spec hO hg 4
      have h4closed := tupleOrbFastP_block_closed hO hg 4
      obtain ⟨ac2, ac, hOps, e, ι', hExt2, hac_eq, hC', hOr', hψ_AGL⟩ :=
        orth_q2_complete_geom hPrimLit hp2 hf1 hFact (by omega) ha15 hn_eq Q hQnd ι
          hVT hAGL hOm hout3 h4spec.1 h4spec.2 h4closed
      exact ⟨ac, hOps, e, ι',
        fun hq2' => ⟨(tupleOrbFastP f a 4).run O, ac2, ho4_eq, hExt2, hac_eq hq2'⟩,
        fun hne => absurd hq2 hne, hC', hOr', hψ_AGL⟩
    · have hq3 : 3 ≤ q := by
        have hq_ne2 : q ≠ 2 := fun h => hq2 (beq_iff_eq.2 h)
        have hq2' : 2 ≤ q := calc 2 ≤ p := hp.two_le
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ fDeg := Nat.pow_le_pow_right hp.pos hfDeg
        omega
      have hcstar_iff : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
          (({x, y, z} : Finset (Fin n)) ∈ Geometry.Cstar G ↔ AffOnLine (K := K) (ι x) (ι y) (ι z)) :=
        fun x y z hxy hxz hyz =>
          Geometry.cstar_iff_aff ι (by omega) hAGL
            (fun a b c hab hac hbc hnc =>
              orth_hmany_of_omegaV hPrimLit.wittGeneral hPrimLit.classicalPolarTrans hfDeg (by omega)
                Q hQnd ι hVT hOm hab hac hbc hnc)
            hxy hxz hyz
      obtain ⟨ac, hExt3⟩ := extractAffGeom3?_complete (p := p) (fDeg := fDeg) (a0 := a0)
        (by omega) hfDeg rfl hq3 (by omega) hn_eq hout3 ι hcstar_iff
      obtain ⟨_, _, _, hOps, e, ι', hC', _, hOr', _, _, hRel'⟩ :=
        extractAffGeom3?_sound hLit (by omega) hfDeg rfl hn_eq hout3 hExt3
      have hψ_AGL : ι.symm.trans ι' ∈ AGammaL K (Fin a0 → K) := by
        apply hLit.ftpgAffine K a0 (by omega) (by rw [hcardK]; omega) (ι.symm.trans ι')
        intro u v w huv
        have hxy : ι.symm u ≠ ι.symm v := ι.symm.injective.ne huv
        have hrel1 : Geometry.lineRel G (ι.symm u) (ι.symm v) (ι.symm w) ↔ AffOnLine (K := K) u v w := by
          unfold Geometry.lineRel
          by_cases hwu : w = u
          · subst hwu; simp only [true_or, true_iff]; exact ⟨0, by simp⟩
          by_cases hwv : w = v
          · subst hwv; simp only [true_or, or_true, true_iff]; exact ⟨1, by simp⟩
          have h1 : ι.symm w ≠ ι.symm u := ι.symm.injective.ne hwu
          have h2 : ι.symm w ≠ ι.symm v := ι.symm.injective.ne hwv
          simp only [h1, h2, false_or]
          simpa [Equiv.apply_symm_apply] using hcstar_iff (ι.symm u) (ι.symm v) (ι.symm w) hxy h1.symm h2.symm
        rw [← hrel1, hRel']
        rfl
      exact ⟨ac, hOps, e, ι', fun hq2' => absurd hq2' hq2, fun _ => hExt3, hC', hOr', hψ_AGL⟩
  obtain ⟨ac, hOps, e, ι', hCoords_q2, hCoords_q3, hC', hOr', hψ_AGL⟩ := hGeom
  let _ : Field (FFCarrier q ac.ops) := ac.ops.toField hOps
  obtain ⟨ψ₀, hψ₀_GL, hψ₀0, htr_eq⟩ := shift_AGammaL_to_GammaL ι ι' hVT hψ_AGL
  obtain ⟨Q', hQ'nd, _, hOm'_eq, hGam'_eq⟩ := conj_quadForm_and_omegaV (by omega) Q hQnd hψ₀_GL
  set G₀' := Geometry.tr ι' G ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)
  have hOm' : OmegaV K (Fin a0 → K) Q' ≤ G₀' := by
    intro g hg
    rw [hOm'_eq] at hg
    obtain ⟨h, hh, rfl⟩ := hg
    refine ⟨htr_eq ▸ Subgroup.mem_map_of_mem _ (hOm hh), ?_⟩
    change ψ₀ (h (ψ₀⁻¹ 0)) = 0
    have h0 : ψ₀⁻¹ 0 = 0 := ψ₀.injective (by simp [hψ₀0])
    obtain ⟨L, hLh, _⟩ := OmegaV_le_GOV Q hh
    have hh0 : h 0 = 0 := by rw [hLh]; exact L.map_zero
    rw [h0, hh0, hψ₀0]
  have hGam' : G₀' ≤ GammaOV K (Fin a0 → K) Q' := by
    rintro g ⟨hg_tr, hg0⟩
    rw [htr_eq] at hg_tr
    obtain ⟨h, hh, rfl⟩ := hg_tr
    have h0 : ψ₀⁻¹ 0 = 0 := ψ₀.injective (by simp [hψ₀0])
    have hh0 : h 0 = 0 := by
      change ψ₀ (h (ψ₀⁻¹ 0)) = 0 at hg0
      rw [h0] at hg0; exact ψ₀.injective (hg0.trans hψ₀0.symm)
    rw [hGam'_eq]
    exact Subgroup.mem_map_of_mem _ (hGam ⟨hh, hh0⟩)
  obtain ⟨v₀, _, hv₀_ne, hQv₀, _, _⟩ :=
    exists_hyperbolic_pair_quadratic Q' hQ'nd (by rw [Module.finrank_fin_fun]; omega)
  have horig0 : ι' ac.origin = 0 := funext fun j => by
    rw [hC', congrFun hOr' j]; exact map_zero e
  let z0 : Fin n := ι'.symm v₀
  have hz0_ne : z0 ≠ ac.origin := fun h => by
    change ι'.symm v₀ = ac.origin at h
    exact hv₀_ne (by rw [← ι'.apply_symm_apply v₀, h, horig0])
  have horb' : ∀ v : Fin a0 → K, v ≠ 0 →
      n ≤ 4 * q * q * Nat.card (MulAction.orbit G₀' v) := fun v hv => by
    have h1 := orth_orbit_card_ge hPrimLit.wittGeneral hPrimLit.classicalPolarTrans hfDeg (by omega)
      Q' hQ'nd hOm' hv
    change f.natDegree ≤ _
    rw [hn_eq]; convert h1 using 1; ring
  let Z := g0OrbitOf ac.origin z0 o2
  have hZ_mem : Z ∈ candidateOrbits n q ac.origin o2 :=
    candidateOrbits_complete ι' horig0 ho2.2 horb' hz0_ne
  obtain ⟨_, hZ_iff⟩ := g0OrbitOf_spec ho2.2 hz0_ne
  have hQ'Z : ∀ z ∈ Z, Q' (fun j => e ⟨ac.coord z j⟩) = 0 := by
    intro z hz
    have hfun : (fun j => e ⟨ac.coord z j⟩) = ι' z := funext fun j => (hC' z j).symm
    rw [hfun]
    obtain ⟨g, hg, hgo, hgz⟩ := (hZ_iff z).1 hz
    have hg'0 : ι'.permCongr g ∈ G₀' := ⟨Geometry.permCongr_mem_tr hg, by
      change ι' (g (ι'.symm 0)) = 0; rw [← horig0, Equiv.symm_apply_apply, hgo, horig0]⟩
    obtain ⟨_, ρ, c, _, _, hQg⟩ := hGam' hg'0
    have hz_eq : ι' z = (ι'.permCongr g) v₀ := by
      change ι' z = ι' (g (ι'.symm v₀)); rw [hgz]
    rw [hz_eq, hQg, hQv₀, map_zero, mul_zero]
  have hZ_all_sing : ∀ v : Fin a0 → K, v ≠ 0 → Q' v = 0 → ι'.symm v ∈ Z := by
    intro v hv hQv
    obtain ⟨g', hg'Om, hg'v⟩ :=
      (hPrimLit.classicalPolarTrans.2 p fDeg a0 Q' hfDeg (by omega) hQ'nd).1 v₀ v hv₀_ne hv hQv₀ hQv
    have hg'0 := hOm' hg'Om
    obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'0.1
    rw [hZ_iff]
    refine ⟨g, hg, ?_, ?_⟩
    · apply ι'.injective; rw [← hgg', horig0]; exact hg'0.2
    · apply ι'.injective; rw [← hgg', Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hg'v
  have hQ'uniq : ∀ Q'' : QuadraticForm K (Fin a0 → K),
      (∀ z ∈ Z, Q'' (fun j => e ⟨ac.coord z j⟩) = 0) →
      ∃ c : K, ∀ v, Q'' v = c * Q' v := by
    intro Q'' hZ''
    refine quadForm_unique_of_vanish_singular Q' hQ'nd (by rw [Module.finrank_fin_fun]; omega) Q'' fun v hv => ?_
    by_cases hv0 : v = 0
    · subst hv0; exact map_zero Q''
    · have h := hZ'' (ι'.symm v) (hZ_all_sing v hv0 hv)
      have hfun : (fun j => e ⟨ac.coord (ι'.symm v) j⟩) = v := funext fun j => by
        rw [← hC', Equiv.apply_symm_apply]
      rwa [hfun] at h
  obtain ⟨qMat, hqMat⟩ := solveOrthForm?_complete (by omega) ac.ops hOps ac.coord Z e Q' hQ'nd hQ'Z hQ'uniq
  have htry_none : tryAllCands? (by omega : 0 < n) p d out3 o2 o4? = none := by
    rw [← f3ClB1RecogP_run_eq O f a hn2 hfac (by omega) ho8]
    exact hrun_none
  have hfDeg_mem : fDeg ∈ divisorsOf d :=
    (divisorsOf_mem hfDeg (by omega)).2 ⟨a0, rfl⟩
  have hbody_none := List.findSome?_eq_none_iff.1 htry_none fDeg hfDeg_mem
  dsimp only at hbody_none
  split at hbody_none
  · cases hbody_none
  · rename_i horth_none
    have h15' : 15 ≤ d / fDeg := by omega
    rw [ite_eq_left h15'] at horth_none
    split at horth_none
    · rename_i hcoords_none
      by_cases hq2 : (p ^ fDeg == 2) = true
      · obtain ⟨o4, ac2, ho4, hE2, _⟩ := hCoords_q2 hq2
        rw [dite_eq_left hq2, ho4] at hcoords_none
        dsimp only at hcoords_none
        have hE2' : ∀ (a0' : ℕ) (h : a0' = a0),
            extractAffGeom2? (by omega : 0 < n) a0' out3 o4 = some (h.symm ▸ ac2) := by
          intro a0' h; subst a0'; exact hE2
        rw [hE2' (d / fDeg) ha0_div] at hcoords_none; cases hcoords_none
      · have hE3' : ∀ (a0' : ℕ) (h : a0' = a0),
            extractAffGeom3? (by omega : 0 < n) (p ^ fDeg) a0' out3 = some (h.symm ▸ ac) := by
          intro a0' h; subst a0'; exact hCoords_q3 hq2
        rw [dite_eq_right hq2, hE3' (d / fDeg) ha0_div] at hcoords_none; cases hcoords_none
    · rename_i ac' hcoords_some
      have hac'_eq : ac' = ha0_div.symm ▸ ac := by
        by_cases hq2 : (p ^ fDeg == 2) = true
        · obtain ⟨o4, ac2, ho4, hE2, hac_eq⟩ := hCoords_q2 hq2
          rw [dite_eq_left hq2, ho4] at hcoords_some
          dsimp only at hcoords_some
          have hE2' : ∀ (a0' : ℕ) (h : a0' = a0),
              extractAffGeom2? (by omega : 0 < n) a0' out3 o4 = some (h.symm ▸ ac2) := by
            intro a0' h; subst a0'; exact hE2
          rw [hE2' (d / fDeg) ha0_div] at hcoords_some
          have hcast_eq : ∀ (a0' : ℕ) (h : a0' = a0),
              ({ ops := cast (by rw [beq_iff_eq.1 hq2]) (h.symm ▸ ac2).ops,
                 origin := (h.symm ▸ ac2).origin,
                 coord := cast (by rw [beq_iff_eq.1 hq2]) (h.symm ▸ ac2).coord,
                 uncoord := cast (by rw [beq_iff_eq.1 hq2]) (h.symm ▸ ac2).uncoord } :
                AffCoords n (p ^ fDeg) a0') = h.symm ▸ ac := by
            intro a0' h; subst a0'; exact hac_eq.symm
          exact (Option.some.inj hcoords_some).symm.trans (hcast_eq (d / fDeg) ha0_div)
        · have hE3' : ∀ (a0' : ℕ) (h : a0' = a0),
              extractAffGeom3? (by omega : 0 < n) (p ^ fDeg) a0' out3 = some (h.symm ▸ ac) := by
            intro a0' h; subst a0'; exact hCoords_q3 hq2
          rw [dite_eq_right hq2, hE3' (d / fDeg) ha0_div] at hcoords_some
          exact (Option.some.inj hcoords_some).symm
      subst hac'_eq
      have hZ_mem' : ∀ (a0' : ℕ) (h : a0' = a0),
          Z ∈ candidateOrbits n (p ^ fDeg) (h.symm ▸ ac).origin o2 := by
        intro a0' h; subst a0'; exact hZ_mem
      have hz := List.findSome?_eq_none_iff.1 horth_none Z (hZ_mem' (d / fDeg) ha0_div)
      have hqMat' : ∀ (a0' : ℕ) (h : a0' = a0),
          solveOrthForm? (h.symm ▸ ac).ops a0' (h.symm ▸ ac).coord Z =
            some (h.symm ▸ qMat) := by
        intro a0' h; subst a0'; exact hqMat
      rw [hqMat' (d / fDeg) ha0_div] at hz; cases hz

theorem f3ClB1RecogP_complete (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ)
    (hF3 : IsF3ClB1Gal f ℓ) :
    ∃ M : F3ClB1Model f.natDegree, (f3ClB1RecogP f a).run O = some M := by
  by_contra hnone
  have hrun_none : (f3ClB1RecogP f a).run O = none := by
    cases hr : (f3ClB1RecogP f a).run O with
    | none => rfl
    | some M => exact absurd ⟨M, hr⟩ hnone
  obtain ⟨hLarge, hCase⟩ := hF3
  rcases hCase with
    ⟨p, f0, a0, hFact, hf0, ha14, hn_eq, σ, B, hσσ, hσne, hB, ι, hVT, hAGL, hSU, hGam⟩ |
    ⟨p, fDeg, a0, hFact, hfDeg, ha15, hn_eq, Q, hQnd, ι, hVT, hAGL, hOm, hGam⟩
  · exact f3ClB1RecogP_complete_unitary hLit hPrimLit hO hg hLarge p f0 a0 hFact hf0 ha14
      hn_eq σ B hσσ hσne hB ι hVT hAGL hSU hGam hrun_none
  · exact f3ClB1RecogP_complete_orth hLit hPrimLit hO hg hLarge p fDeg a0 hFact hfDeg ha15
      hn_eq Q hQnd ι hVT hAGL hOm hGam hrun_none

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

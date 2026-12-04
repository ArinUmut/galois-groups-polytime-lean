import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.ProofsAux

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical

/-!
# Soundness of `f3ClB1RecogP` (`F3ClB1Recog/ProofsSound.lean`)

Exports `f3ClB1RecogP_sound`.
-/

noncomputable section

private theorem mem_of_findSome?_eq_some {α β : Type*} {l : List α} {f : α → Option β} {b : β}
    (h : l.findSome? f = some b) : ∃ a ∈ l, f a = some b := by
  obtain ⟨l₁, a, l₂, rfl, ha, _⟩ := List.findSome?_eq_some_iff.1 h
  exact ⟨a, by simp, ha⟩

private theorem orth_q2_geom {n p fDeg a0 : ℕ} (hp2 : p = 2) (hf1 : fDeg = 1)
    (hn : 0 < n) (hnq : n = (p ^ fDeg) ^ a0)
    {G : Subgroup (Perm (Fin n))}
    {out3 : List (List (Finset (Fin n)))} (hout3 : Geometry.OrbitOK G out3)
    {o4 : List (List (Fin 4 ↪ Fin n))}
    (ho4_cov : ∀ t : Fin 4 ↪ Fin n, ∃ B ∈ o4, t ∈ B)
    (ho4_eq : ∀ t₁ t₂ : Fin 4 ↪ Fin n, (∃ B ∈ o4, t₁ ∈ B ∧ t₂ ∈ B) ↔
      ∃ π ∈ G, t₁.trans π.toEmbedding = t₂)
    (hq2 : (p ^ fDeg == 2) = true)
    (ac2 : AffCoords n 2 a0) (hE2 : extractAffGeom2? hn a0 out3 o4 = some ac2)
    (ac : AffCoords n (p ^ fDeg) a0)
    (hac : ac = ⟨cast (by rw [beq_iff_eq.1 hq2]) ac2.ops, ac2.origin,
      cast (by rw [beq_iff_eq.1 hq2]) ac2.coord, cast (by rw [beq_iff_eq.1 hq2]) ac2.uncoord⟩) :
    ∃ (hFact : Fact p.Prime)
      (hOps : checkFieldOps (p ^ fDeg) ac.ops = true)
      (e : let _ : Field (FFCarrier (p ^ fDeg) ac.ops) := ac.ops.toField hOps;
        FFCarrier (p ^ fDeg) ac.ops ≃+* GaloisField p fDeg)
      (ι : Fin n ≃ (Fin a0 → GaloisField p fDeg)),
      (∀ x j, ι x j = e ⟨ac.coord x j⟩) ∧
      (∀ v, ac.uncoord v = ι.symm (fun j => e ⟨v j⟩)) ∧
      ac.coord ac.origin = (fun _ => ac.ops.zero) ∧
      Geometry.tr ι G ≤ AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) ∧
      (∀ [Fintype (GaloisField p fDeg)] (x y z : Fin a0 → GaloisField p fDeg),
        x ≠ y → x ≠ z → y ≠ z →
        ({x, y, z} : Finset (Fin a0 → GaloisField p fDeg)) ∈ Geometry.Cstar (Geometry.tr ι G) →
        AffOnLine (K := GaloisField p fDeg) x y z) := by
  subst hp2; subst hf1; subst hac
  let _ : Fintype (GaloisField 2 1) := Fintype.ofFinite _
  obtain ⟨_, _, hOps, e, ι, hC, hU, hOr, hAGL, hCs, _⟩ :=
    extractAffGeom2?_sound hn (by simpa using hnq) hout3 ho4_cov ho4_eq hE2
  exact ⟨⟨Nat.prime_two⟩, hOps, e, ι, hC, hU, hOr, hAGL,
    fun x y z hxy hxz hyz hmem => hCs x y z hxy hxz hyz (by convert hmem)⟩

private theorem f3ClB1RecogP_sound_orth (hPrimLit : PrimitiveLiterature)
    {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hprim : IsPrimitiveGal f)
    {p d fDeg a0 : ℕ}
    (hp : p.Prime) (hfDeg_pos : 1 ≤ fDeg) (ha15 : 15 ≤ a0) (hmul_d : fDeg * a0 = d)
    (hpd : p ^ d = f.natDegree) (hLarge : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (ho2 : (∀ t : Fin 2 ↪ Fin f.natDegree, ∃ B ∈ (tupleOrbFastP f a 2).run O, t ∈ B) ∧
      ∀ t₁ t₂ : Fin 2 ↪ Fin f.natDegree,
        (∃ B ∈ (tupleOrbFastP f a 2).run O, t₁ ∈ B ∧ t₂ ∈ B) ↔
        ∃ π ∈ GalLab f ℓ, t₁.trans π.toEmbedding = t₂)
    (ac : AffCoords f.natDegree (p ^ fDeg) a0)
    (hFact : Fact p.Prime)
    (hOps : checkFieldOps (p ^ fDeg) ac.ops = true)
    (e : let _ : Field (FFCarrier (p ^ fDeg) ac.ops) := ac.ops.toField hOps;
      FFCarrier (p ^ fDeg) ac.ops ≃+* GaloisField p fDeg)
    (ι : Fin f.natDegree ≃ (Fin a0 → GaloisField p fDeg))
    (hC : ∀ x j, ι x j = e ⟨ac.coord x j⟩)
    (hU : ∀ v, ac.uncoord v = ι.symm (fun j => e ⟨v j⟩))
    (hOr : ac.coord ac.origin = (fun _ => ac.ops.zero))
    (hAGL : Geometry.tr ι (GalLab f ℓ) ≤ AGammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg))
    (hCs : ∀ [Fintype (GaloisField p fDeg)] (x y z : Fin a0 → GaloisField p fDeg),
      x ≠ y → x ≠ z → y ≠ z →
      ({x, y, z} : Finset (Fin a0 → GaloisField p fDeg)) ∈ Geometry.Cstar (Geometry.tr ι (GalLab f ℓ)) →
      AffOnLine (K := GaloisField p fDeg) x y z)
    (Z : List (Fin f.natDegree))
    (hZ : Z ∈ candidateOrbits f.natDegree (p ^ fDeg) ac.origin ((tupleOrbFastP f a 2).run O))
    (qMat : Fin a0 → Fin a0 → Fin (p ^ fDeg))
    (hQ : solveOrthForm? ac.ops a0 ac.coord Z = some qMat) :
    F3ClB1Model.Valid f ℓ
      { kind := .orth, p := p, fDeg := fDeg, a0 := a0, q := p ^ fDeg, q0 := p ^ fDeg,
        ops := ac.ops, frob := id, origin := ac.origin,
        coord := ac.coord, uncoord := ac.uncoord,
        gensV := mkGensV ac.ops ac.coord ac.uncoord,
        qMat := qMat, hMat := fun _ _ => ac.ops.zero, singOrb := Z } := by
  have : Fact p.Prime := hFact
  let n := f.natDegree
  let G := GalLab f ℓ
  let q := p ^ fDeg
  have hnq : n = q ^ a0 := by change f.natDegree = (p ^ fDeg) ^ a0; rw [← hpd, ← hmul_d, pow_mul]
  let _ : Field (FFCarrier q ac.ops) := ac.ops.toField hOps
  let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
  let ρ : Fin q ≃ GaloisField p fDeg :=
    { toFun := fun x => e ⟨x⟩
      invFun := fun y => (e.symm y).val
      left_inv := fun x => congrArg FFCarrier.val (e.symm_apply_apply ⟨x⟩)
      right_inv := fun y => e.apply_symm_apply y }
  have hρ0 : ρ ac.ops.zero = 0 := map_zero e
  have hρ1 : ρ ac.ops.one = 1 := map_one e
  have hρAdd : ∀ x y, ρ (ac.ops.add x y) = ρ x + ρ y := fun x y => map_add e ⟨x⟩ ⟨y⟩
  have hρMul : ∀ x y, ρ (ac.ops.mul x y) = ρ x * ρ y := fun x y => map_mul e ⟨x⟩ ⟨y⟩
  have horig0 : ι ac.origin = 0 := funext fun j => by
    rw [hC, congrFun hOr j]; exact hρ0
  obtain ⟨hQnd, hQZ, hQuniq⟩ :=
    solveOrthForm?_sound hfDeg_pos rfl (by omega) ac.ops hOps ac.coord Z qMat hQ e
  obtain ⟨hZinv, horb_G0⟩ := candidateOrbits_sound ι horig0 ho2.2 hZ
  set G' := Geometry.tr ι G
  set G₀ := G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p fDeg)) (0 : Fin a0 → GaloisField p fDeg)
  set Q := quadFormOfMat ρ qMat
  have hG0_GL : G₀ ≤ GammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) :=
    g0_le_GammaL_of_AGammaL hAGL
  have hG0_Gam : G₀ ≤ GammaOV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q := by
    refine g0_le_GammaOV_of_unique_vanish (by omega) Q hQnd hG0_GL
      {v | ∃ z ∈ Z, ι z = v} ?_ ?_ ?_
    · rintro g hg _ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hz'eq⟩ := hZinv g hg z hz
      exact ⟨z', hz', hz'eq⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hfun : ι z = fun j => ρ (ac.coord z j) := funext fun j => hC z j
      rw [hfun]; exact hQZ z hz
    · intro Q' hQ'
      exact hQuniq Q' fun z hz => by
        have hfun : (fun j => e ⟨ac.coord z j⟩) = ι z := funext fun j => (hC z j).symm
        change Q' (fun j => e ⟨ac.coord z j⟩) = 0
        rw [hfun]; exact hQ' (ι z) ⟨z, hz, rfl⟩
  have hcardG' : (p ^ fDeg) ^ (8 * a0) < Nat.card G' := by
    rw [card_tr_eq, mul_comm 8 a0, pow_mul, ← hnq]; exact hLarge
  have horb_G0' : ∀ v : Fin a0 → GaloisField p fDeg, v ≠ 0 →
      (p ^ fDeg) ^ a0 ≤ 4 * (p ^ fDeg) ^ 2 * Nat.card (MulAction.orbit ↥G₀ v) := fun v hv => by
    have h1 := horb_G0 v hv
    change n ≤ _ at h1
    rw [hnq] at h1
    convert h1 using 1
    ring
  have hVT : VTrans (GaloisField p fDeg) a0 ≤ G' :=
    vTrans_le_of_form_and_orbits hPrimLit hfDeg_pos (by omega)
      (isPreprimitive_tr ι ((isPrimitiveGal_iff ℓ).1 hprim)) hAGL hcardG' horb_G0'
      (fun x y z hxy hxz hyz hmem => hCs x y z hxy hxz hyz hmem)
      (Or.inl ⟨ha15, Q, hQnd, hG0_Gam⟩)
  have hcardG0 : (p ^ fDeg) ^ (7 * a0) < Nat.card ↥G₀ := by
    have h1 := card_g0_of_vTrans hVT
    have hcardK : Fintype.card (GaloisField p fDeg) = p ^ fDeg := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega)]
    rw [hcardK] at h1
    have h2 : (p ^ fDeg) ^ a0 * (p ^ fDeg) ^ (7 * a0) < (p ^ fDeg) ^ a0 * Nat.card ↥G₀ := by
      rw [← h1, ← pow_add, show a0 + 7 * a0 = 8 * a0 by omega]; exact hcardG'
    exact Nat.lt_of_mul_lt_mul_left h2
  have hOm : OmegaV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q ≤ G₀ :=
    omegaV_le_g0_of_vtrans_and_orbits hPrimLit hfDeg_pos ha15 Q hQnd hAGL hVT hG0_Gam
      hcardG0 horb_G0' (fun x y z hxy hxz hyz hmem => hCs x y z hxy hxz hyz hmem)
  have hNorm : ((OmegaV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) Q).subgroupOf G₀).Normal :=
    normal_subgroupOf_of_le hOm hG0_Gam (normal_GammaOV_OmegaV (by omega) Q)
  refine ⟨hp, hfDeg_pos, rfl, hnq, hLarge, hFact, ρ, hρ0, hρ1, hρAdd, hρMul,
    ι, hC, hU, hOr, mkGensV_eq_VTrans ac.ops ρ hρAdd ac.coord ac.uncoord ι hC hU,
    hVT, hAGL, ha15, hQnd, hOm, hNorm, hG0_Gam⟩

private theorem f3ClB1RecogP_sound_unitary (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hprim : IsPrimitiveGal f)
    (hn2 : 2 ≤ f.natDegree) {p d fDeg a0 : ℕ}
    (hp : p.Prime) (hfDeg_pos : 1 ≤ fDeg) (ha14 : 14 ≤ a0) (hfeven : (fDeg % 2 == 0) = true)
    (hmul_d : fDeg * a0 = d)
    (hpd : p ^ d = f.natDegree) (hLarge : f.natDegree ^ 8 < Nat.card (GalLab f ℓ))
    (hout3 : Geometry.OrbitOK (GalLab f ℓ) ((Core.setOrbP f a 3).run O))
    (ho2 : (∀ t : Fin 2 ↪ Fin f.natDegree, ∃ B ∈ (tupleOrbFastP f a 2).run O, t ∈ B) ∧
      ∀ t₁ t₂ : Fin 2 ↪ Fin f.natDegree,
        (∃ B ∈ (tupleOrbFastP f a 2).run O, t₁ ∈ B ∧ t₂ ∈ B) ↔
        ∃ π ∈ GalLab f ℓ, t₁.trans π.toEmbedding = t₂)
    (ac : AffCoords f.natDegree (p ^ fDeg) a0)
    (hE3 : extractAffGeom3? (by omega : 0 < f.natDegree) (p ^ fDeg) a0 ((Core.setOrbP f a 3).run O) = some ac)
    (hFrob : checkFrobAut (p ^ fDeg) ac.ops (fun x => ac.ops.pow x (p ^ (fDeg / 2))) = true)
    (Z : List (Fin f.natDegree))
    (hZ : Z ∈ candidateOrbits f.natDegree (p ^ fDeg) ac.origin ((tupleOrbFastP f a 2).run O))
    (hMat : Fin a0 → Fin a0 → Fin (p ^ fDeg))
    (hH : solveUnitaryForm? ac.ops (fun x => ac.ops.pow x (p ^ (fDeg / 2))) a0 ac.coord Z = some hMat) :
    F3ClB1Model.Valid f ℓ
      { kind := .unitary, p := p, fDeg := fDeg, a0 := a0, q := p ^ fDeg, q0 := p ^ (fDeg / 2),
        ops := ac.ops, frob := fun x => ac.ops.pow x (p ^ (fDeg / 2)), origin := ac.origin,
        coord := ac.coord, uncoord := ac.uncoord,
        gensV := mkGensV ac.ops ac.coord ac.uncoord,
        qMat := fun _ _ => ac.ops.zero, hMat := hMat, singOrb := Z } := by
  let n := f.natDegree
  let G := GalLab f ℓ
  let q := p ^ fDeg
  have hnq : n = q ^ a0 := by change f.natDegree = (p ^ fDeg) ^ a0; rw [← hpd, ← hmul_d, pow_mul]
  have hf2dvd : 2 ∣ fDeg := Nat.dvd_of_mod_eq_zero (beq_iff_eq.1 hfeven)
  let f0 := fDeg / 2
  have hf0_pos : 1 ≤ f0 := by omega
  have hfDeg_eq : fDeg = 2 * f0 := (Nat.mul_div_cancel' hf2dvd).symm
  let q0 := p ^ f0
  have : Fact p.Prime := ⟨hp⟩
  let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
  obtain ⟨_, _, _, hOps, e, ι, hC, hU, hOr, hAGL, hCs, _⟩ :=
    extractAffGeom3?_sound hLit (by omega) hfDeg_pos rfl hnq hout3 hE3
  let _ : Field (FFCarrier q ac.ops) := ac.ops.toField hOps
  let ρ : Fin q ≃ GaloisField p fDeg :=
    { toFun := fun x => e ⟨x⟩
      invFun := fun y => (e.symm y).val
      left_inv := fun x => congrArg FFCarrier.val (e.symm_apply_apply ⟨x⟩)
      right_inv := fun y => e.apply_symm_apply y }
  have hρ0 : ρ ac.ops.zero = 0 := map_zero e
  have hρ1 : ρ ac.ops.one = 1 := map_one e
  have hρAdd : ∀ x y, ρ (ac.ops.add x y) = ρ x + ρ y := fun x y => map_add e ⟨x⟩ ⟨y⟩
  have hρMul : ∀ x y, ρ (ac.ops.mul x y) = ρ x * ρ y := fun x y => map_mul e ⟨x⟩ ⟨y⟩
  have horig0 : ι ac.origin = 0 := funext fun j => by
    rw [hC, congrFun hOr j]; exact hρ0
  obtain ⟨σ, hσσ, hσne, hσρ, hHerm, hBZ, hBuniq⟩ :=
    solveUnitaryForm?_sound hfDeg_pos rfl (by omega) ac.ops hOps
      (fun x => ac.ops.pow x q0) hFrob ac.coord Z hMat hH e
  obtain ⟨hZinv, horb_G0⟩ := candidateOrbits_sound ι horig0 ho2.2 hZ
  set G' := Geometry.tr ι G
  set G₀ := G' ⊓ MulAction.stabilizer (Perm (Fin a0 → GaloisField p fDeg)) (0 : Fin a0 → GaloisField p fDeg)
  set B := hermFormOfMat σ ρ hMat
  have hG0_GL : G₀ ≤ GammaL (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) :=
    g0_le_GammaL_of_AGammaL hAGL
  have hG0_Gam : G₀ ≤ GammaUV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) B := by
    refine g0_le_GammaUV_of_unique_vanish (by omega) hHerm hG0_GL
      {v | ∃ z ∈ Z, ι z = v} ?_ ?_ ?_
    · rintro g hg _ ⟨z, hz, rfl⟩
      obtain ⟨z', hz', hz'eq⟩ := hZinv g hg z hz
      exact ⟨z', hz', hz'eq⟩
    · rintro _ ⟨z, hz, rfl⟩
      have hfun : ι z = fun j => ρ (ac.coord z j) := funext fun j => hC z j
      rw [hfun]; exact hBZ z hz
    · intro B' hB' hB'Z
      exact hBuniq B' hB' fun z hz => by
        have hfun : (fun j => e ⟨ac.coord z j⟩) = ι z := funext fun j => (hC z j).symm
        change B' (fun j => e ⟨ac.coord z j⟩) (fun j => e ⟨ac.coord z j⟩) = 0
        rw [hfun]; exact hB'Z (ι z) ⟨z, hz, rfl⟩
  have hcardG' : (p ^ fDeg) ^ (8 * a0) < Nat.card G' := by
    rw [card_tr_eq, mul_comm 8 a0, pow_mul, ← hnq]; exact hLarge
  have horb_G0' : ∀ v : Fin a0 → GaloisField p fDeg, v ≠ 0 →
      (p ^ fDeg) ^ a0 ≤ 4 * (p ^ fDeg) ^ 2 * Nat.card (MulAction.orbit ↥G₀ v) := fun v hv => by
    have h1 := horb_G0 v hv
    change n ≤ _ at h1
    rw [hnq] at h1
    convert h1 using 1
    ring
  have hVT : VTrans (GaloisField p fDeg) a0 ≤ G' :=
    vTrans_le_of_form_and_orbits hPrimLit hfDeg_pos ha14
      (isPreprimitive_tr ι ((isPrimitiveGal_iff ℓ).1 hprim)) hAGL hcardG' horb_G0'
      hCs (Or.inr ⟨f0, σ, B, hf0_pos, hfDeg_eq, hσσ, hσne, hHerm, hG0_Gam⟩)
  have hcardG0 : (p ^ fDeg) ^ (7 * a0) < Nat.card ↥G₀ := by
    have h1 := card_g0_of_vTrans hVT
    have hcardK : Fintype.card (GaloisField p fDeg) = p ^ fDeg := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card p fDeg (by omega)]
    rw [hcardK] at h1
    have h2 : (p ^ fDeg) ^ a0 * (p ^ fDeg) ^ (7 * a0) < (p ^ fDeg) ^ a0 * Nat.card ↥G₀ := by
      rw [← h1, ← pow_add, show a0 + 7 * a0 = 8 * a0 by omega]; exact hcardG'
    exact Nat.lt_of_mul_lt_mul_left h2
  have hSU : SUV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) B ≤ G₀ := by
    have hsu' : ∀ (f' : ℕ) (hf' : fDeg = 2 * f'), 1 ≤ f' →
        SUV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) B ≤ G₀ := by
      intro f' hf' hf'1
      subst hf'
      exact suV_le_g0_of_vtrans_and_orbits hPrimLit hf'1 ha14 hσσ hσne hHerm
        hAGL hVT hG0_Gam hcardG0 horb_G0' hCs
    exact hsu' f0 hfDeg_eq hf0_pos
  have hNorm : ((SUV (GaloisField p fDeg) (Fin a0 → GaloisField p fDeg) B).subgroupOf G₀).Normal :=
    normal_subgroupOf_of_le hSU hG0_Gam (normal_GammaUV_SUV (by omega) B)
  refine ⟨hp, hfDeg_pos, rfl, hnq, hLarge, ⟨hp⟩, ρ, hρ0, hρ1, hρAdd, hρMul,
    ι, hC, hU, hOr, mkGensV_eq_VTrans ac.ops ρ hρAdd ac.coord ac.uncoord ι hC hU,
    hVT, hAGL, ha14, f0, hf0_pos, hfDeg_eq, rfl, σ, hσσ, hσne, hσρ, hHerm,
    hSU, hNorm, hG0_Gam⟩

theorem f3ClB1RecogP_sound (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    {O : GOracle} (hO : Level0Spec O)
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hg : GoodInput f a ℓ) (hprim : IsPrimitiveGal f)
    {M : F3ClB1Model f.natDegree} (hrun : (f3ClB1RecogP f a).run O = some M) :
    F3ClB1Model.Valid f ℓ M := by
  obtain ⟨hn2, p, d, hfac, hd14, ho8, htry⟩ := f3ClB1RecogP_run_some_elim O f a hrun
  obtain ⟨hp, hd1, hpd⟩ := factorPrimePow?_sound hfac
  have hsep : Core.SepInput f a ℓ :=
    ⟨hg.1, (irreducible_map_rat hg.1.isPrimitive hg.2.1).separable, hg.2.2⟩
  have hLarge : f.natDegree ^ 8 < Nat.card (GalLab f ℓ) := by
    by_contra hle
    obtain ⟨els, hels, _⟩ :=
      (Core.landauLab_spec hO hsep (Nat.one_le_pow 8 f.natDegree (by omega))).1 (by omega)
    rw [ho8] at hels; cases hels
  have hout3 : Geometry.OrbitOK (GalLab f ℓ) ((Core.setOrbP f a 3).run O) :=
    ⟨(Core.setOrb_spec hO hg 3).1, (Core.setOrb_spec hO hg 3).2.2⟩
  have ho2 := tupleOrbFastP_spec hO hg 2
  unfold tryAllCands? at htry
  obtain ⟨fDeg, hfDeg_mem, hbody⟩ := mem_of_findSome?_eq_some htry
  have hfDeg_pos : 1 ≤ fDeg := by
    simp only [divisorsOf, List.mem_filter, List.mem_map, List.mem_range] at hfDeg_mem
    obtain ⟨⟨k, _, rfl⟩, _⟩ := hfDeg_mem; omega
  have hfDeg_dvd : fDeg ∣ d := (divisorsOf_mem hfDeg_pos hd1).1 hfDeg_mem
  have hmul_d : fDeg * (d / fDeg) = d := Nat.mul_div_cancel' hfDeg_dvd
  have hnq : f.natDegree = (p ^ fDeg) ^ (d / fDeg) := by rw [← pow_mul, hmul_d, hpd]
  dsimp only at hbody
  split at hbody
  · rename_i m horth
    obtain ⟨rfl⟩ := Option.some.inj hbody
    by_cases ha15 : 15 ≤ d / fDeg
    · rw [ite_eq_left ha15] at horth
      split at horth
      · cases horth
      rename_i ac hcoords
      obtain ⟨Z, hZ, hZbody⟩ := mem_of_findSome?_eq_some horth
      cases hQ : solveOrthForm? ac.ops (d / fDeg) ac.coord Z with
      | none => rw [hQ] at hZbody; cases hZbody
      | some qMat =>
        rw [hQ] at hZbody
        obtain ⟨rfl⟩ := Option.some.inj hZbody
        by_cases hq2 : (p ^ fDeg == 2) = true
        · have hq2_eq : p ^ fDeg = 2 := beq_iff_eq.1 hq2
          have hp2 : p = 2 := by
            have h2le : 2 ≤ p := hp.two_le
            have hple : p ≤ p ^ fDeg := le_trans (by simp) (Nat.pow_le_pow_right hp.pos hfDeg_pos)
            omega
          have hf1 : fDeg = 1 := by
            rw [hp2] at hq2_eq
            exact Nat.pow_right_injective (by norm_num) (hq2_eq.trans (pow_one 2).symm)
          have hd15 : 15 ≤ d := by
            have := Nat.mul_le_mul hfDeg_pos ha15; omega
          rw [dite_eq_left hq2, ite_eq_left ⟨by simp [hp2], hd15⟩] at hcoords
          dsimp only at hcoords
          cases hE2 : extractAffGeom2? (by omega : 0 < f.natDegree) (d / fDeg) ((Core.setOrbP f a 3).run O)
              ((tupleOrbFastP f a 4).run O) with
          | none => rw [hE2] at hcoords; cases hcoords
          | some ac2 =>
            rw [hE2] at hcoords
            have hac_eq := (Option.some.inj hcoords).symm
            have h4spec := tupleOrbFastP_spec hO hg 4
            obtain ⟨hFact, hOps, e, ι, hC, hU, hOr, hAGL, hCs⟩ :=
              orth_q2_geom hp2 hf1 (by omega) hnq hout3 h4spec.1 h4spec.2 hq2 ac2 hE2 ac hac_eq
            exact f3ClB1RecogP_sound_orth hPrimLit hprim hp hfDeg_pos ha15 hmul_d hpd hLarge ho2
              ac hFact hOps e ι hC hU hOr hAGL hCs Z hZ qMat hQ
        · rw [dite_eq_right hq2] at hcoords
          have : Fact p.Prime := ⟨hp⟩
          let _ : Fintype (GaloisField p fDeg) := Fintype.ofFinite _
          obtain ⟨_, _, _, hOps, e, ι, hC, hU, hOr, hAGL, hCs, _⟩ :=
            extractAffGeom3?_sound hLit (by omega) hfDeg_pos rfl hnq hout3 hcoords
          exact f3ClB1RecogP_sound_orth hPrimLit hprim hp hfDeg_pos ha15 hmul_d hpd hLarge ho2
            ac ⟨hp⟩ hOps e ι hC hU hOr hAGL
            (fun x y z hxy hxz hyz hmem => hCs x y z hxy hxz hyz (by convert hmem)) Z hZ qMat hQ
    · rw [ite_eq_right ha15] at horth; cases horth
  · by_cases hucond : 14 ≤ d / fDeg ∧ (fDeg % 2 == 0) = true
    · rw [ite_eq_left hucond] at hbody
      cases hE3 : extractAffGeom3? (by omega : 0 < f.natDegree) (p ^ fDeg) (d / fDeg)
          ((Core.setOrbP f a 3).run O) with
      | none => rw [hE3] at hbody; cases hbody
      | some ac =>
        rw [hE3] at hbody; dsimp only at hbody
        by_cases hnfrob : (!checkFrobAut (p ^ fDeg) ac.ops (fun x => ac.ops.pow x (p ^ (fDeg / 2)))) = true
        · rw [ite_eq_left hnfrob] at hbody; cases hbody
        · rw [ite_eq_right hnfrob] at hbody
          obtain ⟨Z, hZ, hZbody⟩ := mem_of_findSome?_eq_some hbody
          cases hH : solveUnitaryForm? ac.ops (fun x => ac.ops.pow x (p ^ (fDeg / 2)))
              (d / fDeg) ac.coord Z with
          | none => rw [hH] at hZbody; cases hZbody
          | some hMat =>
            rw [hH] at hZbody
            obtain ⟨rfl⟩ := Option.some.inj hZbody
            have hFrob : checkFrobAut (p ^ fDeg) ac.ops (fun x => ac.ops.pow x (p ^ (fDeg / 2))) = true := by
              cases hc : checkFrobAut (p ^ fDeg) ac.ops (fun x => ac.ops.pow x (p ^ (fDeg / 2))) with
              | true => rfl
              | false => exact absurd (by simp [hc]) hnfrob
            exact f3ClB1RecogP_sound_unitary hLit hPrimLit hprim hn2 hp hfDeg_pos hucond.1 hucond.2
              hmul_d hpd hLarge hout3 ho2 ac hE3 hFrob Z hZ hMat hH
    · rw [ite_eq_right hucond] at hbody; cases hbody

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

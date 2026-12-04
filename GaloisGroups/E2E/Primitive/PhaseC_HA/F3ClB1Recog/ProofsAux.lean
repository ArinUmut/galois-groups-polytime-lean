import GaloisGroups.E2E.Core.LandauCost
import GaloisGroups.E2E.Core.Orbits2
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.CoordGeom2
import GaloisGroups.E2E.Primitive.PhaseC_HA.F3ClB1Recog.VTransCert

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.PhaseC_HA

open Polynomial Equiv MulAction GaloisGroups GaloisGroups.E2E GaloisGroups.E2E.Primitive
open scoped Classical commutatorElement

/-!
# Shared Proof Helpers and Cost Bound (`F3ClB1Recog/ProofsAux.lean`)

Provides:
* Option / `f3ClB1RecogP` evaluation helpers (`match_opt_or_none`, `match_opt_or_some`,
  `f3ClB1RecogP_run_eq`, `f3ClB1RecogP_run_some_elim`, `coords?_q2_eval`, `coords?_q2_elim`).
* Group-action and form transport lemmas (`isPreprimitive_tr`, `card_tr_eq`,
  `g0_le_GammaL_of_AGammaL`, `card_g0_of_vTrans`, `normal_subgroupOf_of_le`,
  `shift_AGammaL_to_GammaL`, `slv_eq_map_permCongr`, `conj_quadForm_and_omegaV`,
  `conj_hermForm_and_suV`).
* Polynomial cost theorem `f3ClB1RecogP_cost`.
-/

noncomputable section

/-! ### 1. Option and `f3ClB1RecogP` evaluation helpers -/

theorem match_opt_or_none {α : Type*} {a b : Option α}
    (h : (match a with | some m => some m | none => b) = none) :
    a = none ∧ b = none := by
  cases a <;> simp_all

theorem match_opt_or_some {α : Type*} {a b : Option α} {m : α}
    (h : (match a with | some x => some x | none => b) = some m) :
    a = some m ∨ (a = none ∧ b = some m) := by
  cases a <;> simp_all

theorem f3ClB1RecogP_run_eq (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    (hn2 : 2 ≤ f.natDegree) {p d : ℕ}
    (hfac : factorPrimePow? f.natDegree = some (p, d)) (hd14 : 14 ≤ d)
    (ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O = none) :
    (f3ClB1RecogP f a).run O =
      tryAllCands? (by omega) p d ((Core.setOrbP f a 3).run O) ((tupleOrbFastP f a 2).run O)
        (if p == 2 ∧ 15 ≤ d then some ((tupleOrbFastP f a 4).run O) else none) := by
  unfold f3ClB1RecogP
  dsimp only
  rw [dite_eq_left hn2, hfac]
  dsimp only
  rw [ite_eq_right (by omega : ¬ d < 14)]
  simp only [Prog.run_bind, ho8]
  by_cases h2d : (p == 2) = true ∧ 15 ≤ d
  · rw [ite_eq_left h2d, ite_eq_left h2d]
    simp only [Prog.run_bind, Prog.run_pure']
  · rw [ite_eq_right h2d, ite_eq_right h2d]
    simp only [Prog.run_bind, Prog.run_pure']

theorem f3ClB1RecogP_run_some_elim (O : GOracle) (f : ℤ[X]) (a : List (ℚ × ℚ))
    {M : F3ClB1Model f.natDegree} (hrun : (f3ClB1RecogP f a).run O = some M) :
    ∃ (hn2 : 2 ≤ f.natDegree) (p d : ℕ),
      factorPrimePow? f.natDegree = some (p, d) ∧ 14 ≤ d ∧
      (Core.landauLabP f a (f.natDegree ^ 8)).run O = none ∧
      tryAllCands? (by omega) p d ((Core.setOrbP f a 3).run O) ((tupleOrbFastP f a 2).run O)
        (if p == 2 ∧ 15 ≤ d then some ((tupleOrbFastP f a 4).run O) else none) = some M := by
  have hex : ∃ (hn2 : 2 ≤ f.natDegree) (p d : ℕ),
      factorPrimePow? f.natDegree = some (p, d) ∧ 14 ≤ d ∧
      (Core.landauLabP f a (f.natDegree ^ 8)).run O = none := by
    have h0 := hrun
    unfold f3ClB1RecogP at h0
    dsimp only at h0
    by_cases hn2 : 2 ≤ f.natDegree
    · rw [dite_eq_left hn2] at h0
      cases hfac : factorPrimePow? f.natDegree with
      | none => rw [hfac] at h0; simp at h0
      | some pd =>
        obtain ⟨p, d⟩ := pd
        rw [hfac] at h0; dsimp only at h0
        by_cases hd14 : d < 14
        · rw [ite_eq_left hd14] at h0; simp at h0
        · rw [ite_eq_right hd14] at h0
          simp only [Prog.run_bind] at h0
          cases ho8 : (Core.landauLabP f a (f.natDegree ^ 8)).run O with
          | some _ => rw [ho8] at h0; simp at h0
          | none => exact ⟨hn2, p, d, rfl, by omega, rfl⟩
    · rw [dite_eq_right hn2] at h0; simp at h0
  obtain ⟨hn2, p, d, hfac, hd14, ho8⟩ := hex
  refine ⟨hn2, p, d, hfac, hd14, ho8, ?_⟩
  rw [← f3ClB1RecogP_run_eq O f a hn2 hfac hd14 ho8]
  exact hrun

theorem coords?_q2_eval {n a0 : ℕ} (hn : 0 < n) {q : ℕ} (hq2 : (q == 2) = true)
    (out3 : List (List (Finset (Fin n))))
    (o4? : Option (List (List (Fin 4 ↪ Fin n))))
    (o4 : List (List (Fin 4 ↪ Fin n)))
    (ac2 : AffCoords n 2 a0) (hE2 : extractAffGeom2? hn a0 out3 o4 = some ac2) :
    o4? = some o4 →
    (if hq2' : q == 2 then
      match o4? with
      | none => none
      | some o4 =>
        let res2 := extractAffGeom2? hn a0 out3 o4
        res2.map fun c => ⟨cast (by simp_all) c.ops, c.origin,
          cast (by simp_all) c.coord, cast (by simp_all) c.uncoord⟩
    else extractAffGeom3? hn q a0 out3) =
    some ⟨cast (by rw [beq_iff_eq.1 hq2]) ac2.ops, ac2.origin,
          cast (by rw [beq_iff_eq.1 hq2]) ac2.coord, cast (by rw [beq_iff_eq.1 hq2]) ac2.uncoord⟩ := by
  rintro rfl
  rw [dite_eq_left hq2]; dsimp only
  rw [hE2]; rfl

theorem coords?_q2_elim {n a0 : ℕ} (hn : 0 < n) {q : ℕ} (hq2 : (q == 2) = true)
    (out3 : List (List (Finset (Fin n))))
    (o4? : Option (List (List (Fin 4 ↪ Fin n))))
    (o4 : List (List (Fin 4 ↪ Fin n)))
    {ac : AffCoords n q a0} :
    o4? = some o4 →
    (if hq2' : q == 2 then
      match o4? with
      | none => none
      | some o4 =>
        let res2 := extractAffGeom2? hn a0 out3 o4
        res2.map fun c => ⟨cast (by simp_all) c.ops, c.origin,
          cast (by simp_all) c.coord, cast (by simp_all) c.uncoord⟩
    else extractAffGeom3? hn q a0 out3) = some ac →
    ∃ ac2 : AffCoords n 2 a0,
      extractAffGeom2? hn a0 out3 o4 = some ac2 ∧
      ac = ⟨cast (by rw [beq_iff_eq.1 hq2]) ac2.ops, ac2.origin,
            cast (by rw [beq_iff_eq.1 hq2]) ac2.coord, cast (by rw [beq_iff_eq.1 hq2]) ac2.uncoord⟩ := by
  rintro rfl h
  rw [dite_eq_left hq2] at h; dsimp only at h
  cases hE2 : extractAffGeom2? hn a0 out3 o4 with
  | none => rw [hE2] at h; cases h
  | some ac2 =>
    rw [hE2] at h
    exact ⟨ac2, rfl, (Option.some.inj h).symm⟩

/-! ### 2. Group-action and form transport helpers -/

theorem isPreprimitive_tr {Ω₁ Ω₂ : Type*} {G : Subgroup (Perm Ω₁)} (ι : Ω₁ ≃ Ω₂)
    (hp : IsPreprimitive G Ω₁) : IsPreprimitive (Geometry.tr ι G) Ω₂ := by
  let φ : G ≃* Geometry.tr ι G :=
    { toFun := fun g => ⟨ι.permCongr g.1, Geometry.permCongr_mem_tr g.2⟩
      invFun := fun g => ⟨ι.symm.permCongr g.1, by
        obtain ⟨h, hh, hgh⟩ := Geometry.exists_of_mem_tr g.2
        convert hh using 1
        ext x
        change ι.symm (g.1 (ι x)) = h x
        rw [hgh, Equiv.symm_apply_apply]⟩
      left_inv := fun g => Subtype.ext (Equiv.ext fun x => by simp)
      right_inv := fun g => Subtype.ext (Equiv.ext fun x => by simp)
      map_mul' := fun _ _ => Subtype.ext (Equiv.ext fun x => by simp) }
  let f : Ω₁ →ₑ[φ] Ω₂ :=
    { toFun := ι
      map_smul' := fun g x => by
        change ι (g.1 x) = ι.permCongr g.1 (ι x); simp }
  exact (MulAction.isPreprimitive_congr φ.surjective ι.bijective (f := f)).1 hp

theorem card_tr_eq {Ω₁ Ω₂ : Type*} {G : Subgroup (Perm Ω₁)} (ι : Ω₁ ≃ Ω₂) :
    Nat.card (Geometry.tr ι G) = Nat.card G :=
  (Nat.card_congr (Equiv.ofBijective
    (fun g : G => (⟨ι.permCongr g.1, Geometry.permCongr_mem_tr g.2⟩ : Geometry.tr ι G))
    ⟨fun _ _ h => Subtype.ext (ι.permCongr.injective (Subtype.mk.inj h)),
     fun ⟨g', hg'⟩ => by
       obtain ⟨g, hg, hgg'⟩ := Geometry.exists_of_mem_tr hg'
       exact ⟨⟨g, hg⟩, Subtype.ext (Equiv.ext fun y => by
         change ι (g (ι.symm y)) = g' y
         rw [← hgg', Equiv.apply_symm_apply])⟩⟩)).symm

theorem g0_le_GammaL_of_AGammaL {K : Type*} [Field K] {a0 : ℕ}
    {G' : Subgroup (Perm (Fin a0 → K))}
    (hAGL : G' ≤ AGammaL K (Fin a0 → K)) :
    (G' ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)) ≤
      GammaL K (Fin a0 → K) := by
  rintro g ⟨hgG, hg0⟩
  obtain ⟨L, hL, b, hgb⟩ := hAGL hgG
  change g 0 = 0 at hg0
  have hL0 : L 0 = 0 := by obtain ⟨_, _, hsmul⟩ := hL; simpa using hsmul 0 0
  have hb0 : b = 0 := by have := hgb 0; rw [hg0, hL0, zero_add] at this; exact this.symm
  have hgL : g = L := Equiv.ext fun x => by rw [hgb x, hb0, add_zero]
  rw [hgL]; exact hL

theorem card_g0_of_vTrans {K : Type*} [Field K] [Fintype K] {a0 : ℕ}
    {G' : Subgroup (Perm (Fin a0 → K))} (hVT : VTrans K a0 ≤ G') :
    Nat.card G' = Fintype.card K ^ a0 *
      Nat.card ↥(G' ⊓ MulAction.stabilizer (Perm (Fin a0 → K)) (0 : Fin a0 → K)) := by
  let V := Fin a0 → K
  let G₀ := G' ⊓ MulAction.stabilizer (Perm V) (0 : V)
  have htr : MulAction.IsPretransitive G' V := ⟨fun x y =>
    ⟨⟨Equiv.addRight (y - x), hVT ⟨y - x, rfl⟩⟩, by change x + (y - x) = y; abel⟩⟩
  have horb : Nat.card (MulAction.orbit G' (0 : V)) = Fintype.card K ^ a0 := by
    have huniv : MulAction.orbit G' (0 : V) = Set.univ :=
      Set.eq_univ_iff_forall.2 fun v => MulAction.exists_smul_eq G' (0 : V) v
    rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fun,
      Nat.card_eq_fintype_card (α := Fin a0), Fintype.card_fin, Nat.card_eq_fintype_card]
  have hstab : Nat.card (MulAction.stabilizer G' (0 : V)) = Nat.card G₀ :=
    Nat.card_congr (Equiv.ofBijective (fun g : MulAction.stabilizer G' (0 : V) => (⟨g.1.1, g.1.2, g.2⟩ : G₀))
      ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)),
       fun ⟨g, hgG, hg0⟩ => ⟨⟨⟨g, hgG⟩, hg0⟩, rfl⟩⟩)
  have hOS : Nat.card (MulAction.orbit G' (0 : V)) * Nat.card (MulAction.stabilizer G' (0 : V)) =
      Nat.card G' := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G' (0 : V))]
    exact (Subgroup.card_eq_card_quotient_mul_card_subgroup (MulAction.stabilizer G' (0 : V))).symm
  rw [horb, hstab] at hOS; exact hOS.symm

theorem normal_subgroupOf_of_le {G : Type*} [Group G] {N H K : Subgroup G}
    (_hNH : N ≤ H) (hHK : H ≤ K) (hNK : (N.subgroupOf K).Normal) :
    (N.subgroupOf H).Normal := by
  refine ⟨fun ⟨x, hxH⟩ hxN ⟨h, hhH⟩ => ?_⟩
  exact hNK.conj_mem ⟨x, hHK hxH⟩ hxN ⟨h, hHK hhH⟩

theorem shift_AGammaL_to_GammaL {K : Type*} [Field K] {a0 : ℕ} {Ω : Type*}
    {G : Subgroup (Perm Ω)} (ι ι' : Ω ≃ (Fin a0 → K))
    (hVT : VTrans K a0 ≤ Geometry.tr ι G)
    (hψ : ι.symm.trans ι' ∈ AGammaL K (Fin a0 → K)) :
    ∃ ψ₀ : Perm (Fin a0 → K),
      ψ₀ ∈ GammaL K (Fin a0 → K) ∧ ψ₀ 0 = 0 ∧
      Geometry.tr ι' G = (Geometry.tr ι G).map (permCongrHom ψ₀).toMonoidHom := by
  let V := Fin a0 → K
  let ψ : Perm V := ι.symm.trans ι'
  let b₀ : V := ψ⁻¹ 0
  let t : Perm V := Equiv.addRight b₀
  let ψ₀ : Perm V := ψ * t
  have ht_AGL : t ∈ AGammaL K V := ⟨1, (GammaL K V).one_mem, b₀, fun _ => rfl⟩
  have hψ₀_AGL : ψ₀ ∈ AGammaL K V := (AGammaL K V).mul_mem hψ ht_AGL
  have hψ₀0 : ψ₀ 0 = 0 := by
    change ψ (0 + ψ⁻¹ 0) = 0; rw [zero_add, perm_apply_inv_self]
  have hψ₀_GL : ψ₀ ∈ GammaL K V := by
    obtain ⟨L, hL, b, hgb⟩ := hψ₀_AGL
    have hL0 : L 0 = 0 := by obtain ⟨_, _, hsmul⟩ := hL; simpa using hsmul 0 0
    have hb0 : b = 0 := by have := hgb 0; rw [hψ₀0, hL0, zero_add] at this; exact this.symm
    have heq : ψ₀ = L := Equiv.ext fun x => by rw [hgb x, hb0, add_zero]
    rw [heq]; exact hL
  have ht_tr : t ∈ Geometry.tr ι G := hVT ⟨b₀, rfl⟩
  have htr_eq : Geometry.tr ι' G = (Geometry.tr ι G).map (permCongrHom ψ₀).toMonoidHom := by
    ext h
    simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
    constructor
    · intro hh
      obtain ⟨g, hg, hgh⟩ := Geometry.exists_of_mem_tr hh
      refine ⟨t⁻¹ * ι.permCongr g * t,
        (Geometry.tr ι G).mul_mem ((Geometry.tr ι G).mul_mem ((Geometry.tr ι G).inv_mem ht_tr)
          (Geometry.permCongr_mem_tr hg)) ht_tr, ?_⟩
      apply Equiv.ext; intro v
      change ψ (t (t⁻¹ (ι (g (ι.symm (t (t⁻¹ (ψ⁻¹ v)))))))) = h v
      simp only [ψ, Perm.inv_def, Equiv.trans_apply, Equiv.symm_trans_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply, Equiv.symm_apply_apply]
      rw [← hgh, Equiv.apply_symm_apply]
    · rintro ⟨u, hu, rfl⟩
      have hu' : t * u * t⁻¹ ∈ Geometry.tr ι G :=
        (Geometry.tr ι G).mul_mem ((Geometry.tr ι G).mul_mem ht_tr hu) ((Geometry.tr ι G).inv_mem ht_tr)
      obtain ⟨g, hg, hgu⟩ := Geometry.exists_of_mem_tr hu'
      have heq : ψ₀.permCongr u = ι'.permCongr g := by
        apply Equiv.ext; intro v
        have hguv := hgu (ι'.symm v)
        simp only [Perm.mul_apply, Perm.inv_def] at hguv
        have hψv : ψ⁻¹ v = ι (ι'.symm v) := by
          simp only [ψ, Perm.inv_def, Equiv.symm_trans_apply, Equiv.symm_symm]
        change ψ (t (u (t⁻¹ (ψ⁻¹ v)))) = ι' (g (ι'.symm v))
        rw [hψv, Perm.inv_def, hguv]
        simp only [ψ, Equiv.trans_apply, Equiv.symm_apply_apply]
      rw [heq]; exact Geometry.permCongr_mem_tr hg
  exact ⟨ψ₀, hψ₀_GL, hψ₀0, htr_eq⟩

theorem slv_eq_map_permCongr {K : Type*} [Field K] {a0 : ℕ} (ha0 : 2 ≤ a0)
    {ψ₀ : Perm (Fin a0 → K)} (hψ₀ : ψ₀ ∈ GammaL K (Fin a0 → K)) :
    SLV K (Fin a0 → K) = (SLV K (Fin a0 → K)).map (permCongrHom ψ₀).toMonoidHom := by
  let V := Fin a0 → K
  have hnorm := SLV_normal_GammaL (K := K) (d := a0) ha0
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
  constructor
  · intro hg
    have hmem : ψ₀⁻¹ * g * ψ₀ ∈ SLV K V := by
      have h1 := hnorm.conj_mem ⟨g, GLV_le_GammaL K V (SLV_le_GLV K V hg)⟩ hg
        ⟨ψ₀⁻¹, (GammaL K V).inv_mem hψ₀⟩
      simpa [Subgroup.mem_subgroupOf] using h1
    refine ⟨ψ₀⁻¹ * g * ψ₀, hmem, Equiv.ext fun x => ?_⟩
    change ψ₀ (ψ₀⁻¹ (g (ψ₀ (ψ₀⁻¹ x)))) = g x
    simp
  · rintro ⟨h, hh, rfl⟩
    have h1 := hnorm.conj_mem ⟨h, GLV_le_GammaL K V (SLV_le_GLV K V hh)⟩ hh ⟨ψ₀, hψ₀⟩
    have heq : ψ₀.permCongr h = ψ₀ * h * ψ₀⁻¹ := Equiv.ext fun x => rfl
    rw [heq]; simpa [Subgroup.mem_subgroupOf] using h1

theorem conj_quadForm_and_omegaV {K : Type*} [Field K] {a0 : ℕ} (ha0 : 2 ≤ a0)
    (Q : QuadraticForm K (Fin a0 → K)) (hQnd : (QuadraticMap.polarBilin Q).Nondegenerate)
    {ψ₀ : Perm (Fin a0 → K)} (hψ₀ : ψ₀ ∈ GammaL K (Fin a0 → K)) :
    ∃ (Q' : QuadraticForm K (Fin a0 → K)),
      (QuadraticMap.polarBilin Q').Nondegenerate ∧
      (∀ v, Q' (ψ₀ v) = 0 ↔ Q v = 0) ∧
      OmegaV K (Fin a0 → K) Q' = (OmegaV K (Fin a0 → K) Q).map (permCongrHom ψ₀).toMonoidHom ∧
      GammaOV K (Fin a0 → K) Q' = (GammaOV K (Fin a0 → K) Q).map (permCongrHom ψ₀).toMonoidHom := by
  let V := Fin a0 → K
  have ⟨τ, hadd, hsmul⟩ := hψ₀
  have hinv_add : ∀ x y : V, ψ₀⁻¹ (x + y) = ψ₀⁻¹ x + ψ₀⁻¹ y := fun x y =>
    ψ₀.injective (by simp [hadd])
  have hinv_smul : ∀ (a : K) (x : V), ψ₀⁻¹ (a • x) = τ.symm a • ψ₀⁻¹ x := fun a x =>
    ψ₀.injective (by rw [hsmul, τ.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
  have hinv0 : ψ₀⁻¹ 0 = 0 := by simpa using hinv_smul 0 0
  let B' : LinearMap.BilinForm K V :=
    { toFun := fun x =>
        { toFun := fun y => τ (QuadraticMap.polarBilin Q (ψ₀⁻¹ x) (ψ₀⁻¹ y))
          map_add' := fun y z => by rw [hinv_add, map_add, map_add]
          map_smul' := fun a y => by
            rw [hinv_smul, map_smul, smul_eq_mul, map_mul, τ.apply_symm_apply]; rfl }
      map_add' := fun x y => by ext z; simp [hinv_add]
      map_smul' := fun a x => by
        ext z; simp [hinv_smul, smul_eq_mul, map_mul, τ.apply_symm_apply] }
  let Q' : QuadraticForm K V :=
    { toFun := fun v => τ (Q (ψ₀⁻¹ v))
      toFun_smul := fun a v => by
        rw [hinv_smul, QuadraticMap.map_smul, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          τ.apply_symm_apply]
      exists_companion' := ⟨B', fun x y => by
        change τ (Q (ψ₀⁻¹ (x + y))) = τ (Q (ψ₀⁻¹ x)) + τ (Q (ψ₀⁻¹ y)) +
          τ (QuadraticMap.polarBilin Q (ψ₀⁻¹ x) (ψ₀⁻¹ y))
        rw [hinv_add, QuadraticMap.map_add Q, QuadraticMap.polarBilin_apply_apply, map_add, map_add]⟩ }
  have hpolQ' : ∀ x y : V, QuadraticMap.polarBilin Q' x y = τ (QuadraticMap.polarBilin Q (ψ₀⁻¹ x) (ψ₀⁻¹ y)) :=
    fun x y => by
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, Q', QuadraticMap.coe_mk]
      rw [hinv_add, map_sub, map_sub]
  have hQ'nd : (QuadraticMap.polarBilin Q').Nondegenerate := by
    refine ⟨fun x hx => ?_, fun y hy => ?_⟩
    · have h1 : ψ₀⁻¹ x = 0 := hQnd.1 (ψ₀⁻¹ x) fun w => by
        have := hx (ψ₀ w); rw [hpolQ', perm_inv_apply_self, map_eq_zero] at this; exact this
      exact ψ₀⁻¹.injective (h1.trans hinv0.symm)
    · have h1 : ψ₀⁻¹ y = 0 := hQnd.2 (ψ₀⁻¹ y) fun w => by
        have := hy (ψ₀ w); rw [hpolQ', perm_inv_apply_self, map_eq_zero] at this; exact this
      exact ψ₀⁻¹.injective (h1.trans hinv0.symm)
  have hGOV_eq : GOV K V Q' = (GOV K V Q).map (permCongrHom ψ₀).toMonoidHom := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
    constructor
    · rintro ⟨L', rfl, hQL'⟩
      let L : V ≃ₗ[K] V :=
        { toEquiv := ψ₀⁻¹.permCongr L'.toEquiv
          map_add' := fun x y => by
            change ψ₀⁻¹ (L' (ψ₀ (x + y))) = ψ₀⁻¹ (L' (ψ₀ x)) + ψ₀⁻¹ (L' (ψ₀ y))
            rw [hadd, map_add, hinv_add]
          map_smul' := fun a x => by
            change ψ₀⁻¹ (L' (ψ₀ (a • x))) = a • ψ₀⁻¹ (L' (ψ₀ x))
            rw [hsmul, map_smul, hinv_smul, τ.symm_apply_apply] }
      refine ⟨L.toEquiv, ⟨L, rfl, fun x => ?_⟩, Equiv.ext fun x => by simp [L]⟩
      apply τ.injective
      have h := hQL' (ψ₀ x)
      change τ (Q (ψ₀⁻¹ (L' (ψ₀ x)))) = τ (Q (ψ₀⁻¹ (ψ₀ x))) at h
      simpa [L] using h
    · rintro ⟨_, ⟨L, rfl, hQL⟩, rfl⟩
      let L' : V ≃ₗ[K] V :=
        { toEquiv := ψ₀.permCongr L.toEquiv
          map_add' := fun x y => by
            change ψ₀ (L (ψ₀⁻¹ (x + y))) = ψ₀ (L (ψ₀⁻¹ x)) + ψ₀ (L (ψ₀⁻¹ y))
            rw [hinv_add, map_add, hadd]
          map_smul' := fun a x => by
            change ψ₀ (L (ψ₀⁻¹ (a • x))) = a • ψ₀ (L (ψ₀⁻¹ x))
            rw [hinv_smul, map_smul, hsmul, τ.apply_symm_apply] }
      refine ⟨L', rfl, fun x => ?_⟩
      change τ (Q (ψ₀⁻¹ (ψ₀ (L (ψ₀⁻¹ x))))) = τ (Q (ψ₀⁻¹ x))
      rw [perm_inv_apply_self, hQL]
  have hSLV_eq := slv_eq_map_permCongr ha0 hψ₀
  have hSOV_eq : SOV K V Q' = (SOV K V Q).map (permCongrHom ψ₀).toMonoidHom := by
    ext g
    simp only [SOV, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hGOV_eq] at h1; rw [hSLV_eq] at h2
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe] at h1 h2
      obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, hab⟩ := h2
      have := ψ₀.permCongr.injective hab; subst this
      exact ⟨b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hGOV_eq]; exact ⟨a, ha1, rfl⟩
      · rw [hSLV_eq]; exact ⟨a, ha2, rfl⟩
  have hOm_eq : OmegaV K V Q' = (OmegaV K V Q).map (permCongrHom ψ₀).toMonoidHom := by
    apply le_antisymm
    · rw [OmegaV, Subgroup.commutator_le]
      intro a' ha' b' hb'
      rw [hSOV_eq] at ha' hb'
      obtain ⟨a, ha, rfl⟩ := ha'; obtain ⟨b, hb, rfl⟩ := hb'
      refine ⟨⁅a, b⁆, Subgroup.subset_closure ⟨a, ha, b, hb, rfl⟩, ?_⟩
      exact map_commutatorElement (permCongrHom ψ₀) a b
    · rw [Subgroup.map_le_iff_le_comap, OmegaV, Subgroup.commutator_le]
      intro a ha b hb
      change (permCongrHom ψ₀) ⁅a, b⁆ ∈ ⁅SOV K V Q', SOV K V Q'⁆
      rw [map_commutatorElement]
      exact Subgroup.subset_closure ⟨_, hSOV_eq ▸ Subgroup.mem_map_of_mem _ ha,
        _, hSOV_eq ▸ Subgroup.mem_map_of_mem _ hb, rfl⟩
  have hGam_eq : GammaOV K V Q' = (GammaOV K V Q).map (permCongrHom ψ₀).toMonoidHom := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
    constructor
    · rintro ⟨hgGL, σ', c', hc', hsmul', hQg'⟩
      let h : Perm V := ψ₀⁻¹.permCongr g
      have hhGL : h ∈ GammaL K V := by
        have heq : h = ψ₀⁻¹ * g * ψ₀ := Equiv.ext fun x => rfl
        rw [heq]; exact (GammaL K V).mul_mem ((GammaL K V).mul_mem ((GammaL K V).inv_mem hψ₀) hgGL) hψ₀
      refine ⟨h, ⟨hhGL, τ.trans (σ'.trans τ.symm), τ.symm c', by simpa using hc', fun a v => ?_, fun v => ?_⟩,
        Equiv.ext fun x => by simp [h]⟩
      · change ψ₀⁻¹ (g (ψ₀ (a • v))) = τ.symm (σ' (τ a)) • ψ₀⁻¹ (g (ψ₀ v))
        rw [hsmul, hsmul', hinv_smul]
      · apply τ.injective
        have h1 := hQg' (ψ₀ v)
        change τ (Q (ψ₀⁻¹ (g (ψ₀ v)))) = c' * σ' (τ (Q (ψ₀⁻¹ (ψ₀ v)))) at h1
        rw [perm_inv_apply_self] at h1
        change τ (Q (ψ₀⁻¹ (g (ψ₀ v)))) = τ (τ.symm c' * τ.symm (σ' (τ (Q v))))
        rw [map_mul, τ.apply_symm_apply, τ.apply_symm_apply]; exact h1
    · rintro ⟨g, ⟨hgGL, σ, c, hc, hsmul_g, hQg⟩, rfl⟩
      have hg'GL : ψ₀.permCongr g ∈ GammaL K V := by
        have heq : ψ₀.permCongr g = ψ₀ * g * ψ₀⁻¹ := Equiv.ext fun x => rfl
        rw [heq]; exact (GammaL K V).mul_mem ((GammaL K V).mul_mem hψ₀ hgGL) ((GammaL K V).inv_mem hψ₀)
      refine ⟨hg'GL, τ.symm.trans (σ.trans τ), τ c, by simpa using hc, fun a v => ?_, fun v => ?_⟩
      · change ψ₀ (g (ψ₀⁻¹ (a • v))) = τ (σ (τ.symm a)) • ψ₀ (g (ψ₀⁻¹ v))
        rw [hinv_smul, hsmul_g, hsmul]
      · change τ (Q (ψ₀⁻¹ (ψ₀ (g (ψ₀⁻¹ v))))) = τ c * τ (σ (τ.symm (τ (Q (ψ₀⁻¹ v)))))
        rw [perm_inv_apply_self, hQg, map_mul, τ.symm_apply_apply]
  refine ⟨Q', hQ'nd, fun v => ?_, hOm_eq, hGam_eq⟩
  change τ (Q (ψ₀⁻¹ (ψ₀ v))) = 0 ↔ Q v = 0
  rw [perm_inv_apply_self, map_eq_zero]

theorem conj_hermForm_and_suV {K : Type*} [Field K] [Fintype K] {a0 : ℕ} (ha0 : 2 ≤ a0)
    {σ : K ≃+* K} {B : (Fin a0 → K) → (Fin a0 → K) → K} (hB : IsHermitianForm σ B)
    {ψ₀ : Perm (Fin a0 → K)} (hψ₀ : ψ₀ ∈ GammaL K (Fin a0 → K)) :
    ∃ (B' : (Fin a0 → K) → (Fin a0 → K) → K),
      IsHermitianForm σ B' ∧
      (∀ v, B' (ψ₀ v) (ψ₀ v) = 0 ↔ B v v = 0) ∧
      SUV K (Fin a0 → K) B' = (SUV K (Fin a0 → K) B).map (permCongrHom ψ₀).toMonoidHom ∧
      GammaUV K (Fin a0 → K) B' = (GammaUV K (Fin a0 → K) B).map (permCongrHom ψ₀).toMonoidHom := by
  let V := Fin a0 → K
  have ⟨τ, hadd, hsmul⟩ := hψ₀
  have hinv_add : ∀ x y : V, ψ₀⁻¹ (x + y) = ψ₀⁻¹ x + ψ₀⁻¹ y := fun x y =>
    ψ₀.injective (by simp [hadd])
  have hinv_smul : ∀ (a : K) (x : V), ψ₀⁻¹ (a • x) = τ.symm a • ψ₀⁻¹ x := fun a x =>
    ψ₀.injective (by rw [hsmul, τ.apply_symm_apply, perm_apply_inv_self, perm_apply_inv_self])
  have hinv0 : ψ₀⁻¹ 0 = 0 := by simpa using hinv_smul 0 0
  have hcomm : ∀ x : K, τ (σ x) = σ (τ x) := fun x => by
    have h := congrArg (fun f : K ≃+* K => f x) (finite_ringAut_comm K σ τ)
    simpa [RingEquiv.trans_apply] using h
  let B' : V → V → K := fun u v => τ (B (ψ₀⁻¹ u) (ψ₀⁻¹ v))
  have hB' : IsHermitianForm σ B' :=
    ⟨fun x y z => by simp only [B', hinv_add, hB.1, map_add],
     fun a x y => by simp only [B', hinv_smul, hB.2.1, map_mul, τ.apply_symm_apply],
     fun x y => by simp only [B']; rw [hB.2.2.1 (ψ₀⁻¹ x) (ψ₀⁻¹ y), hcomm],
     fun u hu => ψ₀⁻¹.injective (by
       rw [hinv0]
       exact hB.2.2.2 (ψ₀⁻¹ u) fun w => by
         have h := hu (ψ₀ w)
         simp only [B', perm_inv_apply_self, map_eq_zero] at h
         exact h)⟩
  have hGUV_eq : GUV K V B' = (GUV K V B).map (permCongrHom ψ₀).toMonoidHom := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
    constructor
    · rintro ⟨L', rfl, hBL'⟩
      let L : V ≃ₗ[K] V :=
        { toEquiv := ψ₀⁻¹.permCongr L'.toEquiv
          map_add' := fun x y => by
            change ψ₀⁻¹ (L' (ψ₀ (x + y))) = ψ₀⁻¹ (L' (ψ₀ x)) + ψ₀⁻¹ (L' (ψ₀ y))
            rw [hadd, map_add, hinv_add]
          map_smul' := fun a x => by
            change ψ₀⁻¹ (L' (ψ₀ (a • x))) = a • ψ₀⁻¹ (L' (ψ₀ x))
            rw [hsmul, map_smul, hinv_smul, τ.symm_apply_apply] }
      refine ⟨L.toEquiv, ⟨L, rfl, fun x y => ?_⟩, Equiv.ext fun x => by simp [L]⟩
      apply τ.injective
      have h := hBL' (ψ₀ x) (ψ₀ y)
      change τ (B (ψ₀⁻¹ (L' (ψ₀ x))) (ψ₀⁻¹ (L' (ψ₀ y)))) = τ (B (ψ₀⁻¹ (ψ₀ x)) (ψ₀⁻¹ (ψ₀ y))) at h
      simpa [L] using h
    · rintro ⟨_, ⟨L, rfl, hBL⟩, rfl⟩
      let L' : V ≃ₗ[K] V :=
        { toEquiv := ψ₀.permCongr L.toEquiv
          map_add' := fun x y => by
            change ψ₀ (L (ψ₀⁻¹ (x + y))) = ψ₀ (L (ψ₀⁻¹ x)) + ψ₀ (L (ψ₀⁻¹ y))
            rw [hinv_add, map_add, hadd]
          map_smul' := fun a x => by
            change ψ₀ (L (ψ₀⁻¹ (a • x))) = a • ψ₀ (L (ψ₀⁻¹ x))
            rw [hinv_smul, map_smul, hsmul, τ.apply_symm_apply] }
      refine ⟨L', rfl, fun x y => ?_⟩
      change τ (B (ψ₀⁻¹ (ψ₀ (L (ψ₀⁻¹ x)))) (ψ₀⁻¹ (ψ₀ (L (ψ₀⁻¹ y))))) = τ (B (ψ₀⁻¹ x) (ψ₀⁻¹ y))
      rw [perm_inv_apply_self, perm_inv_apply_self, hBL]
  have hSLV_eq := slv_eq_map_permCongr ha0 hψ₀
  have hSU_eq : SUV K V B' = (SUV K V B).map (permCongrHom ψ₀).toMonoidHom := by
    ext g
    simp only [SUV, Subgroup.mem_inf, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
    constructor
    · rintro ⟨h1, h2⟩
      rw [hGUV_eq] at h1; rw [hSLV_eq] at h2
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe] at h1 h2
      obtain ⟨a, ha, rfl⟩ := h1; obtain ⟨b, hb, hab⟩ := h2
      have := ψ₀.permCongr.injective hab; subst this
      exact ⟨b, ⟨ha, hb⟩, rfl⟩
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [hGUV_eq]; exact ⟨a, ha1, rfl⟩
      · rw [hSLV_eq]; exact ⟨a, ha2, rfl⟩
  have hGam_eq : GammaUV K V B' = (GammaUV K V B).map (permCongrHom ψ₀).toMonoidHom := by
    ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, permCongrHom_coe]
    constructor
    · rintro ⟨hgGL, ρ', c', hc', hsmul', hBg'⟩
      let h : Perm V := ψ₀⁻¹.permCongr g
      have hhGL : h ∈ GammaL K V := by
        have heq : h = ψ₀⁻¹ * g * ψ₀ := Equiv.ext fun x => rfl
        rw [heq]; exact (GammaL K V).mul_mem ((GammaL K V).mul_mem ((GammaL K V).inv_mem hψ₀) hgGL) hψ₀
      refine ⟨h, ⟨hhGL, τ.trans (ρ'.trans τ.symm), τ.symm c', by simpa using hc', fun a v => ?_, fun u v => ?_⟩,
        Equiv.ext fun x => by simp [h]⟩
      · change ψ₀⁻¹ (g (ψ₀ (a • v))) = τ.symm (ρ' (τ a)) • ψ₀⁻¹ (g (ψ₀ v))
        rw [hsmul, hsmul', hinv_smul]
      · apply τ.injective
        have h1 := hBg' (ψ₀ u) (ψ₀ v)
        change τ (B (ψ₀⁻¹ (g (ψ₀ u))) (ψ₀⁻¹ (g (ψ₀ v)))) =
          c' * ρ' (τ (B (ψ₀⁻¹ (ψ₀ u)) (ψ₀⁻¹ (ψ₀ v)))) at h1
        rw [perm_inv_apply_self, perm_inv_apply_self] at h1
        change τ (B (ψ₀⁻¹ (g (ψ₀ u))) (ψ₀⁻¹ (g (ψ₀ v)))) = τ (τ.symm c' * τ.symm (ρ' (τ (B u v))))
        rw [map_mul, τ.apply_symm_apply, τ.apply_symm_apply]; exact h1
    · rintro ⟨g, ⟨hgGL, ρ, c, hc, hsmul_g, hBg⟩, rfl⟩
      have hg'GL : ψ₀.permCongr g ∈ GammaL K V := by
        have heq : ψ₀.permCongr g = ψ₀ * g * ψ₀⁻¹ := Equiv.ext fun x => rfl
        rw [heq]; exact (GammaL K V).mul_mem ((GammaL K V).mul_mem hψ₀ hgGL) ((GammaL K V).inv_mem hψ₀)
      refine ⟨hg'GL, τ.symm.trans (ρ.trans τ), τ c, by simpa using hc, fun a v => ?_, fun u v => ?_⟩
      · change ψ₀ (g (ψ₀⁻¹ (a • v))) = τ (ρ (τ.symm a)) • ψ₀ (g (ψ₀⁻¹ v))
        rw [hinv_smul, hsmul_g, hsmul]
      · change τ (B (ψ₀⁻¹ (ψ₀ (g (ψ₀⁻¹ u)))) (ψ₀⁻¹ (ψ₀ (g (ψ₀⁻¹ v))))) =
          τ c * τ (ρ (τ.symm (τ (B (ψ₀⁻¹ u) (ψ₀⁻¹ v)))))
        rw [perm_inv_apply_self, perm_inv_apply_self, hBg, map_mul, τ.symm_apply_apply]
  refine ⟨B', hB', fun v => ?_, hSU_eq, hGam_eq⟩
  change τ (B (ψ₀⁻¹ (ψ₀ v)) (ψ₀⁻¹ (ψ₀ v))) = 0 ↔ B v v = 0
  rw [perm_inv_apply_self, map_eq_zero]

/-! ### 3. Polynomial cost (`f3ClB1RecogP_cost`) -/

private theorem natDegree_le_inSize (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    f.natDegree ≤ inSize f a := by
  have h1 : f.natDegree + 1 ≤ polySize f := by
    unfold polySize
    calc f.natDegree + 1 = ∑ _i ∈ Finset.range (f.natDegree + 1), 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (f.natDegree + 1), bitLen (f.coeff i) :=
          Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
  unfold inSize; omega

theorem f3ClB1RecogP_cost {O : GOracle} (hO : Level0Spec O) (hA : AnsSizeBound O) :
    ∃ K : ℕ, ∀ f a, (f3ClB1RecogP f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₀, hK₀⟩ := hO.cost
  obtain ⟨KL, hKL⟩ := Core.landauLab_cost hO hA
  obtain ⟨K3, hK3⟩ := Core.setOrb_cost hO hA 3
  obtain ⟨K3s, hK3s⟩ := Core.tupleOrb_size hO hA 3
  obtain ⟨K2, hK2⟩ := tupleOrbFastP_cost hO hA 2
  obtain ⟨K2s, hK2s⟩ := tupleOrbFastP_size hO hA 2
  obtain ⟨K4, hK4⟩ := tupleOrbFastP_cost hO hA 4
  obtain ⟨K4s, hK4s⟩ := tupleOrbFastP_size hO hA 4
  let B_L : ℕ → ℕ := fun X => KL * (X ^ 8 + X + 2) ^ KL
  let B_3 : ℕ → ℕ := fun X => K3 * (X ^ 3 + X + 2) ^ K3
  let B_3s : ℕ → ℕ := fun X => K3s * (X ^ 3 + X + 2) ^ K3s
  let B_2 : ℕ → ℕ := fun X => K2 * (X ^ 2 + X + 2) ^ K2
  let B_2s : ℕ → ℕ := fun X => K2s * (X ^ 2 + X + 2) ^ K2s
  let B_4 : ℕ → ℕ := fun X => K4 * (X ^ 4 + X + 2) ^ K4
  let B_4s : ℕ → ℕ := fun X => K4s * (X ^ 4 + X + 2) ^ K4s
  let B_loc : ℕ → ℕ := fun X => ((X + 2) ^ 7 + B_3s X + B_2s X + B_4s X) * (K₀ * 3 ^ K₀)
  let B_tot : ℕ → ℕ := fun X => B_L X + B_3 X + B_2 X + B_4 X + B_loc X
  have hPL : Core.PolyB B_L := Core.polyB_mul (Core.polyB_const KL)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_pow Core.polyB_id 8) Core.polyB_id) (Core.polyB_const 2)) KL)
  have hP3 : Core.PolyB B_3 := Core.polyB_mul (Core.polyB_const K3)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_pow Core.polyB_id 3) Core.polyB_id) (Core.polyB_const 2)) K3)
  have hP3s : Core.PolyB B_3s := Core.polyB_mul (Core.polyB_const K3s)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_pow Core.polyB_id 3) Core.polyB_id) (Core.polyB_const 2)) K3s)
  have hP2 : Core.PolyB B_2 := Core.polyB_mul (Core.polyB_const K2)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_pow Core.polyB_id 2) Core.polyB_id) (Core.polyB_const 2)) K2)
  have hP2s : Core.PolyB B_2s := Core.polyB_mul (Core.polyB_const K2s)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_pow Core.polyB_id 2) Core.polyB_id) (Core.polyB_const 2)) K2s)
  have hP4 : Core.PolyB B_4 := Core.polyB_mul (Core.polyB_const K4)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_pow Core.polyB_id 4) Core.polyB_id) (Core.polyB_const 2)) K4)
  have hP4s : Core.PolyB B_4s := Core.polyB_mul (Core.polyB_const K4s)
    (Core.polyB_pow (Core.polyB_add (Core.polyB_add (Core.polyB_pow Core.polyB_id 4) Core.polyB_id) (Core.polyB_const 2)) K4s)
  have hPloc : Core.PolyB B_loc := Core.polyB_mul
    (Core.polyB_add (Core.polyB_add (Core.polyB_add (Core.polyB_pow (Core.polyB_add Core.polyB_id (Core.polyB_const 2)) 7) hP3s) hP2s) hP4s)
    (Core.polyB_const (K₀ * 3 ^ K₀))
  obtain ⟨K, hK⟩ := Core.polyB_add (Core.polyB_add (Core.polyB_add (Core.polyB_add hPL hP3) hP2) hP4) hPloc
  refine ⟨K, fun f a => (?_ : (f3ClB1RecogP f a).cost O ≤ B_tot (inSize f a)).trans (hK (inSize f a))⟩
  set X := inSize f a
  have hdeg : f.natDegree ≤ X := natDegree_le_inSize f a
  have hL : (Core.landauLabP f a (f.natDegree ^ 8)).cost O ≤ B_L X :=
    (hKL f a (f.natDegree ^ 8)).trans
      (Nat.mul_le_mul_left KL (Nat.pow_le_pow_left (by
        have := Nat.pow_le_pow_left hdeg 8; omega) KL))
  have h3c : (Core.setOrbP f a 3).cost O ≤ B_3 X :=
    (hK3 f a).trans (Nat.mul_le_mul_left K3 (Nat.pow_le_pow_left (by
      have := Nat.pow_le_pow_left hdeg 3; omega) K3))
  have h3s : (((Core.setOrbP f a 3).run O).map List.length).sum ≤ B_3s X := by
    rw [Core.run_setOrbP, List.map_map]
    have hmap : (List.length ∘ fun Bl : List (Fin 3 ↪ Fin f.natDegree) =>
        Bl.map fun x => Finset.univ.map x) = List.length := funext fun Bl => List.length_map _
    rw [hmap]
    exact (hK3s f a).trans (Nat.mul_le_mul_left K3s (Nat.pow_le_pow_left (by
      have := Nat.pow_le_pow_left hdeg 3; omega) K3s))
  have h2c : (tupleOrbFastP f a 2).cost O ≤ B_2 X :=
    (hK2 f a).trans (Nat.mul_le_mul_left K2 (Nat.pow_le_pow_left (by
      have := Nat.pow_le_pow_left hdeg 2; omega) K2))
  have h2s : (((tupleOrbFastP f a 2).run O).map List.length).sum ≤ B_2s X :=
    (hK2s f a).trans (Nat.mul_le_mul_left K2s (Nat.pow_le_pow_left (by
      have := Nat.pow_le_pow_left hdeg 2; omega) K2s))
  have h4c : (tupleOrbFastP f a 4).cost O ≤ B_4 X :=
    (hK4 f a).trans (Nat.mul_le_mul_left K4 (Nat.pow_le_pow_left (by
      have := Nat.pow_le_pow_left hdeg 4; omega) K4))
  have h4s : (((tupleOrbFastP f a 4).run O).map List.length).sum ≤ B_4s X :=
    (hK4s f a).trans (Nat.mul_le_mul_left K4s (Nat.pow_le_pow_left (by
      have := Nat.pow_le_pow_left hdeg 4; omega) K4s))
  unfold f3ClB1RecogP
  dsimp only
  by_cases hn2 : 2 ≤ f.natDegree
  · rw [dite_eq_left hn2]
    cases factorPrimePow? f.natDegree with
    | none => simp
    | some pd =>
      obtain ⟨p, d⟩ := pd
      dsimp only
      by_cases hd14 : d < 14
      · rw [ite_eq_left hd14]; simp
      · rw [ite_eq_right hd14]
        simp only [Prog.cost_bind]
        cases (Core.landauLabP f a (f.natDegree ^ 8)).run O with
        | some _ => simp only [Prog.cost_pure', add_zero]; dsimp only [B_tot]; omega
        | none =>
          simp only [Prog.cost_bind]
          by_cases h2d : (p == 2) = true ∧ 15 ≤ d
          · rw [ite_eq_left h2d]
            simp only [Prog.cost_bind, Prog.cost_pure', Prog.run_pure', add_zero]
            have hloc_le : recogLocalWork f.natDegree
                (((Core.setOrbP f a 3).run O).map List.length).sum
                (((tupleOrbFastP f a 2).run O).map List.length).sum
                (((tupleOrbFastP f a 4).run O).map List.length).sum ≤
                (X + 2) ^ 7 + B_3s X + B_2s X + B_4s X := by
              unfold recogLocalWork
              have h7 : (f.natDegree + 2) ^ 7 ≤ (X + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
              omega
            have hsteps : (stepsLinP (recogLocalWork f.natDegree
                (((Core.setOrbP f a 3).run O).map List.length).sum
                (((tupleOrbFastP f a 2).run O).map List.length).sum
                (((tupleOrbFastP f a 4).run O).map List.length).sum)).cost O ≤ B_loc X :=
              (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ hloc_le)
            dsimp only [B_tot]; omega
          · rw [ite_eq_right h2d]
            simp only [Prog.cost_bind, Prog.cost_pure', Prog.run_pure', add_zero]
            have hloc_le : recogLocalWork f.natDegree
                (((Core.setOrbP f a 3).run O).map List.length).sum
                (((tupleOrbFastP f a 2).run O).map List.length).sum 0 ≤
                (X + 2) ^ 7 + B_3s X + B_2s X + B_4s X := by
              unfold recogLocalWork
              have h7 : (f.natDegree + 2) ^ 7 ≤ (X + 2) ^ 7 := Nat.pow_le_pow_left (by omega) 7
              omega
            have hsteps : (stepsLinP (recogLocalWork f.natDegree
                (((Core.setOrbP f a 3).run O).map List.length).sum
                (((tupleOrbFastP f a 2).run O).map List.length).sum 0)).cost O ≤ B_loc X :=
              (cost_stepsLinP hK₀ _).trans (Nat.mul_le_mul_right _ hloc_le)
            dsimp only [B_tot]; omega
  · rw [dite_eq_right hn2]; simp

end

end GaloisGroups.E2E.Primitive.PhaseC_HA

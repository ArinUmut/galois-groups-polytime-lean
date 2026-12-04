import Mathlib
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.ProjCoord
import GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.Bounds

/-!
# Abstract Ambient Projective-Space Reconstruction (`buildLineRelM`, `PolarAmbientCtx`)
(`GaloisGroups.E2E.Primitive.PhaseD_AS.G4Recog.PolarAmbientCtx`)

Proves:
1. `buildLineRelM_complete_sp`: for a nondegenerate alternating form `B` on `Fin d → K`,
   `buildLineRelM perpS x y z = true ↔ OnLine (φ x) (φ y) (φ z)`.
2. `PolarAmbientCtx` and `PolarAmbientCtx.buildAmbientPG_OU?_complete`: given an abstract polar
   context `(σ, B, isSing, ιS, perpS)` with codim-`≤ 3` singular spanning and anisotropic triple
   generation, `tsClose3` recovers every point's singular perp and `buildAmbientPG_OU?` recovers
   the full ambient projective space `ℙ K (Fin d → K)` and its collinearity relation `OnLine`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv Finset BigOperators GaloisGroups GaloisGroups.E2E Projectivization
open scoped LinearAlgebra.Projectivization

noncomputable section G4PolarAmbientCtx

/-! ## 1. Symplectic Double-Perp Line Completeness -/

/-- For a nondegenerate alternating form `B` on `Fin d → K`, `buildLineRelM perpS` recovers
projective collinearity `OnLine` on `ℙ K (Fin d → K)`. -/
theorem buildLineRelM_complete_sp {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (B : LinearMap.BilinForm K (Fin d → K)) (_hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    {perpS : Fin M → Fin M → Bool} (φ : Fin M ≃ ℙ K (Fin d → K))
    (hperp : ∀ x y : Fin M, perpS x y = true ↔ B (φ x).rep (φ y).rep = 0)
    (x y z : Fin M) :
    buildLineRelM perpS x y z = true ↔ OnLine (φ x) (φ y) (φ z) := by
  classical
  let V := Fin d → K
  unfold buildLineRelM
  by_cases hxy : x = y
  · subst hxy
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    constructor
    · rintro rfl; exact onLine_left _ _
    · intro h
      have hmk := h
      rw [← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ z), onLine_mk_iff] at hmk
      obtain ⟨s, t, hst⟩ := hmk
      have hst' : (s + t) • (φ x).rep = (φ z).rep := by rw [add_smul]; exact hst
      have hnz : s + t ≠ 0 := fun h0 => (φ z).rep_ne_zero (by rw [← hst', h0, zero_smul])
      apply φ.injective
      rw [← Projectivization.mk_rep (φ z), ← Projectivization.mk_rep (φ x)]
      exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 (s + t) hnz, hst'⟩
  · simp only [beq_eq_false_iff_ne.2 hxy, Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
      List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
    constructor
    · intro hall
      have hker : LinearMap.ker (B (φ x).rep) ⊓ LinearMap.ker (B (φ y).rep) ≤
          LinearMap.ker (B (φ z).rep) := by
        intro u ⟨hux, huy⟩
        by_cases hu0 : u = 0
        · rw [hu0]; exact (B (φ z).rep).ker.zero_mem
        · let P : ℙ K V := Projectivization.mk K u hu0
          let uIdx := φ.symm P
          have hmk_eq : Projectivization.mk K (φ uIdx).rep (φ uIdx).rep_ne_zero =
              Projectivization.mk K u hu0 :=
            (Projectivization.mk_rep (φ uIdx)).trans (φ.apply_symm_apply P)
          obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).1 hmk_eq
          have hpx : perpS x uIdx = true := (hperp x uIdx).2 (by
            rw [← hc, Units.smul_def, map_smul, smul_eq_mul, show B (φ x).rep u = 0 from hux, mul_zero])
          have hpy : perpS y uIdx = true := (hperp y uIdx).2 (by
            rw [← hc, Units.smul_def, map_smul, smul_eq_mul, show B (φ y).rep u = 0 from huy, mul_zero])
          have hpz : perpS z uIdx = true := by
            rcases hall uIdx with (hf | hf) | ht
            · exact absurd hpx (by simp [hf])
            · exact absurd hpy (by simp [hf])
            · exact ht
          have hbz := (hperp z uIdx).1 hpz
          rw [← hc, Units.smul_def, map_smul, smul_eq_mul] at hbz
          exact (mul_eq_zero.1 hbz).resolve_left c.ne_zero
      let ev : V →ₗ[K] (K × K) := LinearMap.prod (B (φ x).rep) (B (φ y).rep)
      have hker_ev : LinearMap.ker ev ≤ LinearMap.ker (B (φ z).rep) := fun u hu => by
        have hpair : (B (φ x).rep u, B (φ y).rep u) = (0, 0) := hu
        exact hker ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
      have hex_ab : ∃ s t : K, B (φ z).rep = s • B (φ x).rep + t • B (φ y).rep := by
        obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ev)
        let proj : (K × K) →ₗ[K] LinearMap.range ev := Submodule.projectionOnto _ _ hW
        let gRange : LinearMap.range ev →ₗ[K] K :=
          { toFun := fun p => B (φ z).rep p.2.choose
            map_add' := fun p q => by
              have hdiff : (p + q).2.choose - (p.2.choose + q.2.choose) ∈ LinearMap.ker ev := by
                change ev _ = 0
                rw [map_sub, map_add, (p + q).2.choose_spec, p.2.choose_spec, q.2.choose_spec,
                  Submodule.coe_add, sub_self]
              have h0 := hker_ev hdiff
              change B (φ z).rep ((p + q).2.choose - (p.2.choose + q.2.choose)) = 0 at h0
              rw [map_sub, map_add, sub_eq_zero] at h0; exact h0
            map_smul' := fun c p => by
              have hdiff : (c • p).2.choose - c • p.2.choose ∈ LinearMap.ker ev := by
                change ev _ = 0
                rw [map_sub, map_smul, (c • p).2.choose_spec, p.2.choose_spec,
                  Submodule.coe_smul, sub_self]
              have h0 := hker_ev hdiff
              change B (φ z).rep ((c • p).2.choose - c • p.2.choose) = 0 at h0
              rw [map_sub, map_smul, sub_eq_zero] at h0; exact h0 }
        let ψ : (K × K) →ₗ[K] K := gRange.comp proj
        refine ⟨ψ (1, 0), ψ (0, 1), LinearMap.ext fun u => ?_⟩
        have heq : ψ (ev u) = B (φ z).rep u := by
          have hmem : ev u ∈ LinearMap.range ev := ⟨u, rfl⟩
          have hp : proj (ev u) = ⟨ev u, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨ev u, hmem⟩
          change gRange (proj (ev u)) = B (φ z).rep u
          rw [hp]
          have hdiff : (⟨ev u, hmem⟩ : LinearMap.range ev).2.choose - u ∈ LinearMap.ker ev := by
            change ev _ = 0; rw [map_sub, hmem.choose_spec, sub_self]
          have h0 := hker_ev hdiff
          change B (φ z).rep _ = 0 at h0; rw [map_sub, sub_eq_zero] at h0; exact h0
        have hsplit : ev u = (B (φ x).rep u) • (1, 0) + (B (φ y).rep u) • (0, 1) := by
          ext <;> simp [ev]
        rw [← heq, hsplit, map_add, map_smul, map_smul]; simp [mul_comm]
      obtain ⟨s, t, hst⟩ := hex_ab
      have hvec : (φ z).rep = s • (φ x).rep + t • (φ y).rep := by
        apply sub_eq_zero.1; apply hNd.1 _; intro u
        have h1 := LinearMap.congr_fun hst u
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h1
        rw [map_sub, map_add, map_smul, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, h1, sub_self]
      rw [← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ y), ← Projectivization.mk_rep (φ z)]
      exact (onLine_mk_iff _ _ _).2 ⟨s, t, hvec.symm⟩
    · intro hon u
      by_cases hx : perpS x u = false
      · exact Or.inl (Or.inl hx)
      · by_cases hy : perpS y u = false
        · exact Or.inl (Or.inr hy)
        · right
          have hbx := (hperp x u).1 (Bool.eq_true_of_not_eq_false hx)
          have hby := (hperp y u).1 (Bool.eq_true_of_not_eq_false hy)
          rw [← Projectivization.mk_rep (φ x), ← Projectivization.mk_rep (φ y),
            ← Projectivization.mk_rep (φ z), onLine_mk_iff] at hon
          obtain ⟨s, t, hst⟩ := hon
          exact (hperp z u).2 (by
            rw [← hst, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
              LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, hbx, hby, mul_zero, mul_zero, add_zero])

/-! ## 2. Abstract Polar-Space `tsClose3` & Ambient `PG` Reconstruction -/

/-- Abstract polar context unifying orthogonal (`O`) and unitary (`U`) ambient PG reconstruction. -/
structure PolarAmbientCtx (K : Type*) [Field K] [Fintype K] (d M : ℕ) where
  σ : K ≃+* K
  B : (Fin d → K) → (Fin d → K) → K
  isSing : (Fin d → K) → Prop
  ιS : Fin M ≃ {P : ℙ K (Fin d → K) // isSing P.rep}
  perpS : Fin M → Fin M → Bool
  B_add_right : ∀ x y z, B x (y + z) = B x y + B x z
  B_smul_right : ∀ (c : K) x y, B x (c • y) = c * B x y
  B_add_left : ∀ x y z, B (x + y) z = B x z + B y z
  B_smul_left : ∀ (c : K) x y, B (c • x) y = σ c * B x y
  B_symm_zero : ∀ x y, B x y = 0 ↔ B y x = 0
  B_nondeg : ∀ x, (∀ y, B x y = 0) → x = 0
  sing_smul : ∀ (c : K) x, isSing x → isSing (c • x)
  sing_add_of_orth : ∀ x y, isSing x → isSing y → B x y = 0 → isSing (x + y)
  sing_sub_of_orth : ∀ x y, isSing x → isSing y → B x y = 0 → isSing (x - y)
  sing_self_orth : ∀ x, isSing x → B x x = 0
  perpS_iff : ∀ x y : Fin M, perpS x y = true ↔ B (ιS x).1.rep (ιS y).1.rep = 0
  span_sing_codim_le3 : ∀ W : Submodule K (Fin d → K), d - 3 ≤ Module.finrank K W →
    Submodule.span K {v : Fin d → K | v ∈ W ∧ isSing v} = W
  exists_triple_of_aniso : ∀ u : Fin d → K, u ≠ 0 → ¬ isSing u →
    ∃ x z w : Fin d → K, x ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ isSing x ∧ isSing z ∧ isSing w ∧
      B x z ≠ 0 ∧ B x w ≠ 0 ∧ B z w ≠ 0 ∧ B u w = 0 ∧
      ∃ a b : K, a • x + b • z = u

private def PolarAmbientCtx.perpSub {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (u : Fin d → K) : Submodule K (Fin d → K) where
  carrier := {v | C.B u v = 0}
  add_mem' hx hy := by change C.B u (_ + _) = 0; rw [C.B_add_right, hx, hy, add_zero]
  zero_mem' := by change C.B u 0 = 0; simpa using C.B_smul_right 0 u 0
  smul_mem' c _ hx := by change C.B u (c • _) = 0; rw [C.B_smul_right, hx, mul_zero]

private theorem PolarAmbientCtx.B_zero_right {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (u : Fin d → K) : C.B u 0 = 0 := by
  simpa using C.B_smul_right 0 u 0

private theorem PolarAmbientCtx.B_sub_right {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (u x y : Fin d → K) : C.B u (x - y) = C.B u x - C.B u y := by
  rw [sub_eq_add_neg, C.B_add_right, ← neg_one_smul K y, C.B_smul_right]; ring

private theorem PolarAmbientCtx.B_sub_left {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (x y u : Fin d → K) : C.B (x - y) u = C.B x u - C.B y u := by
  rw [sub_eq_add_neg, C.B_add_left, ← neg_one_smul K y, C.B_smul_left, map_neg, map_one]; ring

private theorem PolarAmbientCtx.idxOfSing {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) {v : Fin d → K} (hv0 : v ≠ 0) (hvs : C.isSing v) :
    ∃ (idx : Fin M) (c : Kˣ), (C.ιS idx).1.rep = (c : K) • v := by
  let P : ℙ K (Fin d → K) := Projectivization.mk K v hv0
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K P.rep v P.rep_ne_zero hv0).1 (Projectivization.mk_rep P)
  have hPrep : P.rep = (c : K) • v := by rw [← hc, Units.smul_def]
  have hPs : C.isSing P.rep := hPrep ▸ C.sing_smul (c : K) v hvs
  let idx := C.ιS.symm ⟨P, hPs⟩
  have heq : (C.ιS idx).1 = P := congrArg Subtype.val (C.ιS.apply_symm_apply ⟨P, hPs⟩)
  exact ⟨idx, c, heq ▸ hPrep⟩

private theorem PolarAmbientCtx.finrank_perpSub_ge {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (u : Fin d → K) :
    d - 1 ≤ Module.finrank K (C.perpSub u) := by
  let φ : (Fin d → K) →ₗ[K] K :=
    { toFun := C.B u, map_add' := C.B_add_right u, map_smul' := fun c x => C.B_smul_right c u x }
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrg : Module.finrank K (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ); simpa [Module.finrank_self] using this
  rw [Module.finrank_fin_fun] at hrk; change d - 1 ≤ Module.finrank K (LinearMap.ker φ); omega

private theorem PolarAmbientCtx.finrank_inter_perpSub_ge {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (W : Submodule K (Fin d → K)) (u : Fin d → K) :
    Module.finrank K W - 1 ≤ Module.finrank K (W ⊓ C.perpSub u : Submodule K (Fin d → K)) := by
  let φ : W →ₗ[K] K :=
    { toFun := fun w => C.B u w.1, map_add' := fun a b => C.B_add_right u a.1 b.1,
      map_smul' := fun c a => C.B_smul_right c u a.1 }
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrg : Module.finrank K (LinearMap.range φ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range φ); simpa [Module.finrank_self] using this
  have hker : Module.finrank K (LinearMap.ker φ) =
      Module.finrank K (W ⊓ C.perpSub u : Submodule K (Fin d → K)) :=
    LinearEquiv.finrank_eq
      { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  omega

private theorem PolarAmbientCtx.collin_of_perp_le {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) {u v : Fin d → K} (hu0 : u ≠ 0) (hv0 : v ≠ 0)
    (hle : C.perpSub u ≤ C.perpSub v) : ∃ c : Kˣ, v = (c : K) • u := by
  have hex : ∃ z, C.B u z ≠ 0 := by by_contra h; push Not at h; exact hu0 (C.B_nondeg u h)
  obtain ⟨z, hz⟩ := hex
  let a : K := C.B v z / C.B u z
  have hdiff : ∀ y, C.B (v - C.σ.symm a • u) y = 0 := fun y => by
    let t := C.B u y / C.B u z
    have hy0 : y - t • z ∈ C.perpSub u := by
      change C.B u (y - t • z) = 0; rw [C.B_sub_right, C.B_smul_right, div_mul_cancel₀ _ hz, sub_self]
    have hv0' : C.B v (y - t • z) = 0 := hle hy0
    rw [C.B_sub_right, C.B_smul_right, sub_eq_zero] at hv0'
    rw [C.B_sub_left, C.B_smul_left, RingEquiv.apply_symm_apply, hv0']
    simp only [a, t]; field_simp [hz]; ring
  have heq : v = C.σ.symm a • u := sub_eq_zero.1 (C.B_nondeg _ hdiff)
  have ha0 : C.σ.symm a ≠ 0 := fun h0 => hv0 (by rw [heq, h0, zero_smul])
  exact ⟨Units.mk0 _ ha0, heq⟩

private theorem PolarAmbientCtx.mem_span_pair_of_perp_inter_le {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) {u v w : Fin d → K}
    (hle : C.perpSub u ⊓ C.perpSub v ≤ C.perpSub w) :
    ∃ a b : K, w = a • u + b • v := by
  let ev : (Fin d → K) →ₗ[K] (K × K) :=
    LinearMap.prod
      { toFun := C.B u, map_add' := C.B_add_right u, map_smul' := fun c x => C.B_smul_right c u x }
      { toFun := C.B v, map_add' := C.B_add_right v, map_smul' := fun c x => C.B_smul_right c v x }
  let fw : (Fin d → K) →ₗ[K] K :=
    { toFun := C.B w, map_add' := C.B_add_right w, map_smul' := fun c x => C.B_smul_right c w x }
  have hker_ev : LinearMap.ker ev ≤ LinearMap.ker fw := fun y hy =>
    hle ⟨congrArg Prod.fst hy, congrArg Prod.snd hy⟩
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range ev)
  let proj := Submodule.projectionOnto _ _ hW
  let gRange : LinearMap.range ev →ₗ[K] K :=
    { toFun := fun p => fw p.2.choose
      map_add' := fun p q => by
        have hdiff : (p + q).2.choose - (p.2.choose + q.2.choose) ∈ LinearMap.ker ev := by
          change ev _ = 0
          rw [map_sub, map_add, (p + q).2.choose_spec, p.2.choose_spec, q.2.choose_spec,
            Submodule.coe_add, sub_self]
        have h0 : fw ((p + q).2.choose - (p.2.choose + q.2.choose)) = 0 := hker_ev hdiff
        rw [map_sub, map_add, sub_eq_zero] at h0; exact h0
      map_smul' := fun c p => by
        have hdiff : (c • p).2.choose - c • p.2.choose ∈ LinearMap.ker ev := by
          change ev _ = 0
          rw [map_sub, map_smul, (c • p).2.choose_spec, p.2.choose_spec,
            Submodule.coe_smul, sub_self]
        have h0 : fw ((c • p).2.choose - c • p.2.choose) = 0 := hker_ev hdiff
        rw [map_sub, map_smul, sub_eq_zero] at h0; exact h0 }
  let ψ := gRange.comp proj
  refine ⟨C.σ.symm (ψ (1, 0)), C.σ.symm (ψ (0, 1)), sub_eq_zero.1 (C.B_nondeg _ fun y => ?_)⟩
  have heq : ψ (ev y) = C.B w y := by
    have hmem : ev y ∈ LinearMap.range ev := ⟨y, rfl⟩
    have hp : proj (ev y) = ⟨ev y, hmem⟩ := Submodule.projectionOnto_apply_left hW ⟨ev y, hmem⟩
    change gRange (proj (ev y)) = fw y; rw [hp]
    have hdiff : (⟨ev y, hmem⟩ : LinearMap.range ev).2.choose - y ∈ LinearMap.ker ev := by
      change ev _ = 0; rw [map_sub, hmem.choose_spec, sub_self]
    have h0 : fw _ = 0 := hker_ev hdiff
    rw [map_sub, sub_eq_zero] at h0; exact h0
  have hsplit : ev y = C.B u y • (1, 0) + C.B v y • (0, 1) := by ext <;> simp [ev]
  rw [C.B_sub_left, C.B_add_left, C.B_smul_left, C.B_smul_left, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, ← heq, hsplit, map_add, map_smul, map_smul]
  simp only [smul_eq_mul]; ring

private theorem PolarAmbientCtx.tsLineB_iff {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (x y s : Fin M) :
    tsLineB C.perpS x y s = true ↔
      x ≠ y ∧ C.perpS x y = true ∧ OnLine (C.ιS x).1 (C.ιS y).1 (C.ιS s).1 := by
  simp only [tsLineB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff]
  rw [and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro hall
    let W : Submodule K (Fin d → K) := C.perpSub (C.ιS x).1.rep ⊓ C.perpSub (C.ιS y).1.rep
    have hdimW : d - 3 ≤ Module.finrank K W := by
      have h1 := C.finrank_perpSub_ge (C.ιS x).1.rep
      have h2 := C.finrank_inter_perpSub_ge (C.perpSub (C.ιS x).1.rep) (C.ιS y).1.rep
      change d - 3 ≤ Module.finrank K (C.perpSub (C.ιS x).1.rep ⊓ C.perpSub (C.ιS y).1.rep : Submodule K (Fin d → K))
      omega
    have hle : W ≤ C.perpSub (C.ιS s).1.rep := by
      rw [← C.span_sing_codim_le3 W hdimW, Submodule.span_le]
      rintro v ⟨⟨hvx, hvy⟩, hvs⟩
      by_cases hv0 : v = 0
      · rw [hv0]; exact (C.perpSub _).zero_mem
      · obtain ⟨idx, c, hc⟩ := C.idxOfSing hv0 hvs
        have hpx : C.perpS x idx = true := (C.perpS_iff x idx).2 (by
          rw [hc, C.B_smul_right, show C.B (C.ιS x).1.rep v = 0 from hvx, mul_zero])
        have hpy : C.perpS y idx = true := (C.perpS_iff y idx).2 (by
          rw [hc, C.B_smul_right, show C.B (C.ιS y).1.rep v = 0 from hvy, mul_zero])
        have hps : C.perpS s idx = true := by
          rcases hall idx with (hf | hf) | ht
          · exact absurd hpx (by simp [hf])
          · exact absurd hpy (by simp [hf])
          · exact ht
        have hbs := (C.perpS_iff s idx).1 hps
        rw [hc, C.B_smul_right] at hbs
        exact (mul_eq_zero.1 hbs).resolve_left c.ne_zero
    obtain ⟨a, b, hab⟩ := C.mem_span_pair_of_perp_inter_le hle
    rw [← Projectivization.mk_rep (C.ιS x).1, ← Projectivization.mk_rep (C.ιS y).1,
      ← Projectivization.mk_rep (C.ιS s).1, onLine_mk_iff]
    exact ⟨a, b, hab.symm⟩
  · intro hon u
    by_cases hxu : C.perpS x u = false
    · exact Or.inl (Or.inl hxu)
    · by_cases hyu : C.perpS y u = false
      · exact Or.inl (Or.inr hyu)
      · right
        have hbx := (C.perpS_iff x u).1 (Bool.eq_true_of_not_eq_false hxu)
        have hby := (C.perpS_iff y u).1 (Bool.eq_true_of_not_eq_false hyu)
        rw [← Projectivization.mk_rep (C.ιS x).1, ← Projectivization.mk_rep (C.ιS y).1,
          ← Projectivization.mk_rep (C.ιS s).1, onLine_mk_iff] at hon
        obtain ⟨a, b, hab⟩ := hon
        exact (C.perpS_iff s u).2 (by
          rw [← hab, C.B_add_left, C.B_smul_left, C.B_smul_left, hbx, hby, mul_zero, mul_zero, add_zero])

private theorem PolarAmbientCtx.tsClose3_eq_perp {K : Type*} [Field K] [Fintype K] {d M : ℕ}
    (C : PolarAmbientCtx K d M) (hd9 : 9 ≤ d) {x z w : Fin M}
    (_hxz : C.perpS x z = false) (hxw : C.perpS x w = false) (hzw : C.perpS z w = false)
    {u : Fin d → K} (hu0 : u ≠ 0) (huw : C.B u (C.ιS w).1.rep = 0)
    (huH : ∃ a b : K, a • (C.ιS x).1.rep + b • (C.ιS z).1.rep = u) :
    let init : Fin M → Bool := fun s => (C.perpS x s && C.perpS z s) || (s == w)
    ∀ s : Fin M, tsClose3 C.perpS init s = true ↔ C.B u (C.ιS s).1.rep = 0 := by
  intro init
  set vx := (C.ιS x).1.rep
  set vz := (C.ιS z).1.rep
  set vw := (C.ιS w).1.rep
  have hBxw : C.B vx vw ≠ 0 := fun h => by rw [(C.perpS_iff x w).2 h] at hxw; cases hxw
  have hBzw : C.B vz vw ≠ 0 := fun h => by rw [(C.perpS_iff z w).2 h] at hzw; cases hzw
  have hstep_sound : ∀ A : Fin M → Bool, (∀ s, A s = true → C.B u (C.ιS s).1.rep = 0) →
      ∀ s, tsCloseStep C.perpS A s = true → C.B u (C.ιS s).1.rep = 0 := by
    intro A hA s hs
    simp only [tsCloseStep, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, ne_eq] at hs
    rcases hs with hAs | ⟨a, hAa, b, ⟨⟨⟨-, hAb⟩, -⟩, hts⟩⟩
    · exact hA s hAs
    · have hon := ((C.tsLineB_iff a b s).1 hts).2.2
      rw [← Projectivization.mk_rep (C.ιS a).1, ← Projectivization.mk_rep (C.ιS b).1,
        ← Projectivization.mk_rep (C.ιS s).1, onLine_mk_iff] at hon
      obtain ⟨c₁, c₂, hcomb⟩ := hon
      rw [← hcomb, C.B_add_right, C.B_smul_right, C.B_smul_right, hA a hAa, hA b hAb,
        mul_zero, mul_zero, add_zero]
  have hinit_sound : ∀ s, init s = true → C.B u (C.ιS s).1.rep = 0 := by
    intro s hs
    simp only [init, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
    rcases hs with ⟨hsx, hsz⟩ | rfl
    · obtain ⟨a, b, rfl⟩ := huH
      rw [C.B_add_left, C.B_smul_left, C.B_smul_left, (C.perpS_iff x s).1 hsx,
        (C.perpS_iff z s).1 hsz, mul_zero, mul_zero, add_zero]
    · exact huw
  have hstep_mono : ∀ (A : Fin M → Bool) s, A s = true → tsCloseStep C.perpS A s = true := fun A s hs => by
    simp [tsCloseStep, hs]
  have hstep_line : ∀ (A : Fin M → Bool) (a b s : Fin M),
      A a = true → A b = true → a ≠ b → C.perpS a b = true →
      OnLine (C.ιS a).1 (C.ιS b).1 (C.ιS s).1 → tsCloseStep C.perpS A s = true := by
    intro A a b s ha hb hab hp hon
    simp only [tsCloseStep, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, bne_iff_ne, ne_eq]
    right; exact ⟨a, ha, b, ⟨⟨⟨hab, hb⟩, hp⟩, (C.tsLineB_iff a b s).2 ⟨hab, hp, hon⟩⟩⟩
  set A1 := tsCloseStep C.perpS init
  set A2 := tsCloseStep C.perpS A1
  set Hperp : Submodule K (Fin d → K) := C.perpSub vx ⊓ C.perpSub vz
  have hdimH : d - 2 ≤ Module.finrank K Hperp := by
    have h1 := C.finrank_perpSub_ge vx
    have h2 := C.finrank_inter_perpSub_ge (C.perpSub vx) vz
    change d - 2 ≤ Module.finrank K (C.perpSub vx ⊓ C.perpSub vz : Submodule K (Fin d → K))
    omega
  have hsplit_u : ∀ v : Fin d → K, C.B u v = 0 → ∃ (h : Fin d → K) (c : K),
      h ∈ Hperp ∧ v = h + c • vw := by
    intro v hv
    let c := C.B vx v / C.B vx vw
    have hcx : C.B vx (v - c • vw) = 0 := by
      rw [C.B_sub_right, C.B_smul_right, div_mul_cancel₀ _ hBxw, sub_self]
    obtain ⟨a, b, hab⟩ := huH
    have hb0 : b ≠ 0 := fun h0 => by
      rw [h0, zero_smul, add_zero] at hab
      have ha0 : a ≠ 0 := fun ha0 => hu0 (by rw [← hab, ha0, zero_smul])
      rw [← hab, C.B_smul_left] at huw
      exact hBxw ((mul_eq_zero.1 huw).resolve_left (fun h => ha0 (C.σ.injective (h.trans (map_zero C.σ).symm))))
    have hcz : C.B vz (v - c • vw) = 0 := by
      have h0 : C.B u (v - c • vw) = 0 := by rw [C.B_sub_right, C.B_smul_right, hv, huw, mul_zero, sub_zero]
      rw [← hab, C.B_add_left, C.B_smul_left, C.B_smul_left, hcx, mul_zero, zero_add] at h0
      exact (mul_eq_zero.1 h0).resolve_left (fun h => hb0 (C.σ.injective (h.trans (map_zero C.σ).symm)))
    exact ⟨v - c • vw, c, ⟨hcx, hcz⟩, by abel⟩
  have hH_init : ∀ s : Fin M, (C.ιS s).1.rep ∈ Hperp → init s = true := fun s ⟨hsx, hsz⟩ => by
    simp only [init, Bool.or_eq_true, Bool.and_eq_true]; left
    exact ⟨(C.perpS_iff x s).2 hsx, (C.perpS_iff z s).2 hsz⟩
  -- Step 1: every `s ∈ u^⊥ ∩ S` with `s ⊥ w` lies in `A1`.
  have hStep1 : ∀ s : Fin M, C.B u (C.ιS s).1.rep = 0 → C.B vw (C.ιS s).1.rep = 0 → A1 s = true := by
    intro s hus hws
    obtain ⟨h, c, ⟨hhx, hhz⟩, hseq⟩ := hsplit_u (C.ιS s).1.rep hus
    have hhx' : C.B vx h = 0 := hhx
    have hhz' : C.B vz h = 0 := hhz
    by_cases hc0 : c = 0
    · rw [hc0, zero_smul, add_zero] at hseq
      exact hstep_mono init s (hH_init s (hseq ▸ ⟨hhx, hhz⟩))
    · by_cases hh0 : h = 0
      · apply hstep_mono; simp only [init, Bool.or_eq_true, beq_iff_eq]; right
        rw [hh0, zero_add] at hseq
        apply C.ιS.injective; apply Subtype.ext
        rw [← Projectivization.mk_rep (C.ιS s).1, ← Projectivization.mk_rep (C.ιS w).1]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 c hc0, hseq.symm⟩
      · have hBwh : C.B vw h = 0 := by
          have := hws; rw [hseq, C.B_add_right, C.B_smul_right, C.sing_self_orth vw (C.ιS w).2, mul_zero, add_zero] at this
          exact this
        have hhs : C.isSing h := by
          have heq : h = (C.ιS s).1.rep - c • vw := by rw [hseq]; abel
          rw [heq]; exact C.sing_sub_of_orth _ _ (C.ιS s).2 (C.sing_smul c vw (C.ιS w).2)
            (by rw [C.B_smul_right, (C.B_symm_zero _ vw).2 hws, mul_zero])
        obtain ⟨sh, ch, hch⟩ := C.idxOfSing hh0 hhs
        have hsh_init : init sh = true := hH_init sh
          ⟨show C.B vx (C.ιS sh).1.rep = 0 by rw [hch, C.B_smul_right, hhx', mul_zero],
           show C.B vz (C.ιS sh).1.rep = 0 by rw [hch, C.B_smul_right, hhz', mul_zero]⟩
        have hne : sh ≠ w := fun heq => hBxw (by
          have h1 := (C.perpS_iff x sh).2 (by rw [hch, C.B_smul_right, hhx', mul_zero])
          rw [heq] at h1; exact (C.perpS_iff x w).1 h1)
        have hpw : C.perpS sh w = true := (C.perpS_iff sh w).2 (by
          rw [hch, C.B_smul_left, (C.B_symm_zero h vw).2 hBwh, mul_zero])
        have hon : OnLine (C.ιS sh).1 (C.ιS w).1 (C.ιS s).1 := by
          rw [← Projectivization.mk_rep (C.ιS sh).1, ← Projectivization.mk_rep (C.ιS w).1,
            ← Projectivization.mk_rep (C.ιS s).1, onLine_mk_iff]
          exact ⟨(ch⁻¹ : Kˣ), c, by rw [hch, smul_smul]; simp [hseq, vw]⟩
        exact hstep_line init sh w s hsh_init (by simp [init]) hne hpw hon
  -- Step 2: every `s ∈ u^⊥ ∩ S` with `s ∉ Hperp`, `s ⊥̸ w`, `Hperp ∩ s^⊥ ≠ Hperp ∩ w^⊥` lies in `A2`.
  have hStep2 : ∀ s : Fin M, C.B u (C.ιS s).1.rep = 0 → (C.ιS s).1.rep ∉ Hperp →
      C.B vw (C.ιS s).1.rep ≠ 0 →
      (Hperp ⊓ C.perpSub (C.ιS s).1.rep : Submodule K (Fin d → K)) ≠ Hperp ⊓ C.perpSub vw →
      A2 s = true := by
    intro s hus hsH hws hne_hyp
    set Ws : Submodule K (Fin d → K) := Hperp ⊓ C.perpSub (C.ιS s).1.rep
    set Ww : Submodule K (Fin d → K) := Hperp ⊓ C.perpSub vw
    have hdimWs : d - 3 ≤ Module.finrank K Ws := by
      have h2 := C.finrank_inter_perpSub_ge Hperp (C.ιS s).1.rep
      change d - 3 ≤ Module.finrank K (Hperp ⊓ C.perpSub (C.ιS s).1.rep : Submodule K (Fin d → K))
      omega
    have hnot_le : ¬ Ws ≤ Ww := by
      intro hle
      have hdimWw : Module.finrank K Ww = Module.finrank K Hperp - 1 := by
        let φ : Hperp →ₗ[K] K :=
          { toFun := fun a => C.B vw a.1, map_add' := fun a b => C.B_add_right vw a.1 b.1,
            map_smul' := fun c a => C.B_smul_right c vw a.1 }
        obtain ⟨h, c, hh, hseq⟩ := hsplit_u (C.ιS s).1.rep hus
        have ha0 : C.B vw h ≠ 0 := fun h0 => hws (by
          rw [hseq, C.B_add_right, C.B_smul_right, h0, C.sing_self_orth vw (C.ιS w).2, mul_zero, add_zero])
        have hsurj : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun t =>
          ⟨(t / C.B vw h) • ⟨h, hh⟩, by change C.B vw ((t / C.B vw h) • h) = t; rw [C.B_smul_right, div_mul_cancel₀ _ ha0]⟩
        have hrk := LinearMap.finrank_range_add_finrank_ker φ
        have hker : Module.finrank K (LinearMap.ker φ) = Module.finrank K Ww :=
          LinearEquiv.finrank_eq
            { toFun := fun y => ⟨y.1.1, y.1.2, y.2⟩, invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2⟩,
              map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
        rw [hsurj, finrank_top, Module.finrank_self, hker] at hrk; omega
      have hdimWs_ge : Module.finrank K Hperp - 1 ≤ Module.finrank K Ws :=
        C.finrank_inter_perpSub_ge Hperp (C.ιS s).1.rep
      exact hne_hyp (Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) (by omega)))
    have hex_a : ∃ a : Fin d → K, a ∈ Ws ∧ C.isSing a ∧ C.B vw a ≠ 0 := by
      by_contra hall; push Not at hall
      apply hnot_le
      rw [← C.span_sing_codim_le3 Ws hdimWs, Submodule.span_le]
      rintro a ⟨haW, has⟩; exact ⟨haW.1, hall a haW has⟩
    obtain ⟨a, ⟨⟨hax, haz⟩, hsa_orth⟩, hasing, hwa⟩ := hex_a
    have hax' : C.B vx a = 0 := hax
    have haz' : C.B vz a = 0 := haz
    have hsa_orth' : C.B (C.ιS s).1.rep a = 0 := hsa_orth
    have ha0 : a ≠ 0 := fun h0 => hwa (by rw [h0, C.B_zero_right])
    obtain ⟨sa, ca, hca⟩ := C.idxOfSing ha0 hasing
    have hsa_A1 : A1 sa = true := hstep_mono init sa (hH_init sa
      ⟨show C.B vx (C.ιS sa).1.rep = 0 by rw [hca, C.B_smul_right, hax', mul_zero],
       show C.B vz (C.ιS sa).1.rep = 0 by rw [hca, C.B_smul_right, haz', mul_zero]⟩)
    let vb : Fin d → K := C.B vw a • (C.ιS s).1.rep - C.B vw (C.ιS s).1.rep • a
    have hvb_w : C.B vw vb = 0 := by simp only [vb, C.B_sub_right, C.B_smul_right]; ring
    have hvb0 : vb ≠ 0 := fun h0 => hsH <| by
      have h1 : C.B vw a • (C.ιS s).1.rep = C.B vw (C.ιS s).1.rep • a := sub_eq_zero.1 h0
      have hseq : (C.ιS s).1.rep = (C.B vw (C.ιS s).1.rep / C.B vw a) • a := by
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hwa, one_smul]
      rw [hseq]; exact Hperp.smul_mem _ ⟨hax, haz⟩
    have hvb_sing : C.isSing vb :=
      C.sing_sub_of_orth _ _ (C.sing_smul _ _ (C.ιS s).2) (C.sing_smul _ _ hasing)
        (by rw [C.B_smul_left, C.B_smul_right, hsa_orth', mul_zero, mul_zero])
    have hvb_u : C.B u vb = 0 := by
      have hua : C.B u a = 0 := by
        obtain ⟨α, β, rfl⟩ := huH
        rw [C.B_add_left, C.B_smul_left, C.B_smul_left, hax', haz', mul_zero, mul_zero, add_zero]
      rw [C.B_sub_right, C.B_smul_right, C.B_smul_right, hus, hua, mul_zero, mul_zero, sub_self]
    obtain ⟨sb, cb, hcb⟩ := C.idxOfSing hvb0 hvb_sing
    have hsb_A1 : A1 sb = true := hStep1 sb
      (by rw [hcb, C.B_smul_right, hvb_u, mul_zero])
      (by rw [hcb, C.B_smul_right, hvb_w, mul_zero])
    have hne : sa ≠ sb := fun heq => hwa <| by
      have h1 : C.B vw (C.ιS sb).1.rep = 0 := by rw [hcb, C.B_smul_right, hvb_w, mul_zero]
      rw [← heq, hca, C.B_smul_right] at h1
      exact (mul_eq_zero.1 h1).resolve_left ca.ne_zero
    have hpab : C.perpS sa sb = true := (C.perpS_iff sa sb).2 (by
      rw [hca, hcb, C.B_smul_left, C.B_smul_right]
      have hab : C.B a vb = 0 := by
        simp only [vb, C.B_sub_right, C.B_smul_right, C.sing_self_orth a hasing,
          (C.B_symm_zero a _).2 hsa_orth', mul_zero, sub_self]
      rw [hab, mul_zero, mul_zero])
    have hon : OnLine (C.ιS sa).1 (C.ιS sb).1 (C.ιS s).1 := by
      rw [← Projectivization.mk_rep (C.ιS sa).1, ← Projectivization.mk_rep (C.ιS sb).1,
        ← Projectivization.mk_rep (C.ιS s).1, onLine_mk_iff]
      refine ⟨(C.B vw (C.ιS s).1.rep / C.B vw a) * (ca⁻¹ : Kˣ), (C.B vw a)⁻¹ * (cb⁻¹ : Kˣ), ?_⟩
      rw [hca, hcb, smul_smul, smul_smul]
      have h1 : (C.B vw (C.ιS s).1.rep / C.B vw a * (ca⁻¹ : Kˣ)) * (ca : K) = C.B vw (C.ιS s).1.rep / C.B vw a := by
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      have h2 : ((C.B vw a)⁻¹ * (cb⁻¹ : Kˣ)) * (cb : K) = (C.B vw a)⁻¹ := by
        rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
      rw [h1, h2]
      simp only [vb, smul_sub, smul_smul, inv_mul_cancel₀ hwa, one_smul, div_eq_inv_mul, mul_comm (C.B vw a)⁻¹]
      abel
    exact hstep_line A1 sa sb s hsa_A1 hsb_A1 hne hpab hon
  -- Complete proof of `tsClose3 C.perpS init s = true ↔ C.B u (C.ιS s).1.rep = 0`.
  intro s
  constructor
  · exact hstep_sound _ (hstep_sound _ (hstep_sound _ hinit_sound)) s
  · intro hus
    by_cases hsH : (C.ιS s).1.rep ∈ Hperp
    · exact hstep_mono A2 s (hstep_mono A1 s (hstep_mono init s (hH_init s hsH)))
    · by_cases hws : C.B vw (C.ιS s).1.rep = 0
      · exact hstep_mono A2 s (hstep_mono A1 s (hStep1 s hus hws))
      · by_cases hne_hyp : (Hperp ⊓ C.perpSub (C.ιS s).1.rep : Submodule K (Fin d → K)) ≠ Hperp ⊓ C.perpSub vw
        · exact hstep_mono A2 s (hStep2 s hus hsH hws hne_hyp)
        · -- Step 3: `Hperp ∩ s^⊥ = Ww := Hperp ∩ w^⊥`.
          push Not at hne_hyp
          set Ww : Submodule K (Fin d → K) := Hperp ⊓ C.perpSub vw
          have hdimWw : d - 3 ≤ Module.finrank K Ww := by
            have h2 := C.finrank_inter_perpSub_ge Hperp vw
            change d - 3 ≤ Module.finrank K (Hperp ⊓ C.perpSub vw : Submodule K (Fin d → K))
            omega
          have hex_y : ∃ y : Fin d → K, y ∈ Ww ∧ C.isSing y ∧ ∃ v : Fin d → K, v ∈ Ww ∧ C.B y v ≠ 0 := by
            by_contra hall; push Not at hall
            have htot : ∀ y ∈ Ww, ∀ v ∈ Ww, C.B y v = 0 := by
              intro y hy v hv
              have hy_sp : y ∈ Submodule.span K {a | a ∈ Ww ∧ C.isSing a} := by
                rw [C.span_sing_codim_le3 Ww hdimWw]; exact hy
              refine Submodule.span_induction (fun a ⟨haW, has⟩ => hall a haW has v hv)
                (by rw [← C.B_symm_zero]; exact C.B_zero_right v)
                (fun a b _ _ ha hb => by rw [C.B_add_left, ha, hb, add_zero])
                (fun c a _ ha => by rw [C.B_smul_left, ha, mul_zero]) hy_sp
            let b := Module.finBasis K Ww
            let m := Module.finrank K Ww
            let ev : (Fin d → K) →ₗ[K] (Fin m → K) :=
              { toFun := fun x i => C.B (b i).1 x
                map_add' := fun x y => funext fun i => C.B_add_right (b i).1 x y
                map_smul' := fun c x => funext fun i => C.B_smul_right c (b i).1 x }
            have hle_ker : Ww ≤ LinearMap.ker ev := fun y hy => funext fun i => htot (b i).1 (b i).2 y hy
            have hrk := LinearMap.finrank_range_add_finrank_ker ev
            have hsurj_or : Module.finrank K (LinearMap.ker ev) ≤ d - m := by
              have hli : LinearIndependent K (fun i : Fin m =>
                  ({ toFun := C.B (b i).1, map_add' := C.B_add_right _, map_smul' := fun c x => C.B_smul_right c _ x } : (Fin d → K) →ₗ[K] K)) := by
                rw [Fintype.linearIndependent_iff]
                intro c hc i
                have hzero : ∀ x, C.B (∑ j : Fin m, C.σ.symm (c j) • (b j).1) x = 0 := fun x => by
                  have hx := LinearMap.congr_fun hc x
                  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hx
                  have hsum : ∀ s : Finset (Fin m),
                      C.B (∑ j ∈ s, C.σ.symm (c j) • (b j).1) x = ∑ j ∈ s, c j * C.B (b j).1 x := fun s => by
                    induction s using Finset.induction_on with
                    | empty => simp [(C.B_symm_zero 0 x).2 (C.B_zero_right x)]
                    | insert a s ha ih =>
                      rw [Finset.sum_insert ha, Finset.sum_insert ha, C.B_add_left, C.B_smul_left,
                        RingEquiv.apply_symm_apply, ih]
                  rw [hsum Finset.univ]; exact hx
                have hv0 : ∑ j : Fin m, C.σ.symm (c j) • b j = 0 :=
                  Subtype.ext (by simpa using C.B_nondeg _ hzero)
                have hci := (Fintype.linearIndependent_iff.1 b.linearIndependent) _ hv0 i
                exact C.σ.symm.injective (hci.trans (map_zero C.σ.symm).symm)
              have hev_surj : LinearMap.range ev = ⊤ := by
                by_contra hne_top
                have hlt : Module.finrank K (LinearMap.range ev) < m := by
                  have := Submodule.finrank_lt hne_top
                  simpa [Module.finrank_fin_fun] using this
                obtain ⟨Rcompl, hRc⟩ := Submodule.exists_isCompl (LinearMap.range ev)
                have hRc_pos : 0 < Module.finrank K Rcompl := by
                  have hsum := Submodule.finrank_add_eq_of_isCompl hRc
                  rw [Module.finrank_fin_fun] at hsum; omega
                have : Nontrivial Rcompl := Module.nontrivial_of_finrank_pos (R := K) hRc_pos
                obtain ⟨r0, hr0⟩ := exists_ne (0 : Rcompl)
                let bR := Module.finBasis K Rcompl
                have hbR0 : ∃ j0 : Fin (Module.finrank K Rcompl), bR.repr r0 j0 ≠ 0 := by
                  by_contra h; push Not at h; exact hr0 (bR.repr.injective (by ext j; simp [h j]))
                obtain ⟨j0, hj0⟩ := hbR0
                let projR : (Fin m → K) →ₗ[K] Rcompl := Submodule.projectionOnto Rcompl (LinearMap.range ev) hRc.symm
                let ψ : (Fin m → K) →ₗ[K] K := (Finsupp.lapply j0).comp (bR.repr.toLinearMap.comp projR)
                let coeff : Fin m → K := fun i => ψ (Pi.single i 1)
                have hψ_ne : ∃ i, coeff i ≠ 0 := by
                  by_contra h; push Not at h
                  have hψ0 : ψ = 0 := LinearMap.ext fun v => by
                    have hv : v = ∑ i : Fin m, v i • Pi.single i (1 : K) := by
                      funext j; simp [Finset.sum_apply, Pi.single_apply]
                    rw [hv, map_sum]; exact Finset.sum_eq_zero fun i _ => by
                      rw [map_smul]; change v i • coeff i = 0; rw [h i, smul_zero]
                  have hr0_val : ψ r0.1 = bR.repr r0 j0 := by
                    change (bR.repr (projR r0.1)) j0 = bR.repr r0 j0
                    rw [Submodule.projectionOnto_apply_left hRc.symm r0]
                  rw [hψ0] at hr0_val; exact hj0 hr0_val.symm
                have hlin : ∑ i : Fin m, coeff i •
                    ({ toFun := C.B (b i).1, map_add' := C.B_add_right _, map_smul' := fun c x => C.B_smul_right c _ x } : (Fin d → K) →ₗ[K] K) = 0 := by
                  apply LinearMap.ext; intro x
                  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
                  have hevx : ev x = ∑ i : Fin m, C.B (b i).1 x • Pi.single i (1 : K) := by
                    funext j; simp [ev, Finset.sum_apply, Pi.single_apply]
                  have h0 : ψ (ev x) = 0 := by
                    change (bR.repr (projR (ev x))) j0 = 0
                    have : projR (ev x) = 0 := Submodule.projectionOnto_apply_right hRc.symm ⟨ev x, ⟨x, rfl⟩⟩
                    rw [this, map_zero, Finsupp.zero_apply]
                  rw [hevx, map_sum] at h0
                  have h0' : ∑ i : Fin m, coeff i * C.B (b i).1 x = 0 := by
                    rw [← h0]; refine Finset.sum_congr rfl fun i _ => ?_
                    rw [map_smul, smul_eq_mul, mul_comm]
                  exact h0'
                obtain ⟨i, hi⟩ := hψ_ne
                exact hi ((Fintype.linearIndependent_iff.1 hli) coeff hlin i)
              rw [hev_surj, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrk; omega
            have hle_dim : m ≤ Module.finrank K (LinearMap.ker ev) := Submodule.finrank_mono hle_ker
            omega
          obtain ⟨y, hyW, hysing, v, hvW, hByv⟩ := hex_y
          have hyx' : C.B vx y = 0 := hyW.1.1
          have hyz' : C.B vz y = 0 := hyW.1.2
          have hyw' : C.B vw y = 0 := hyW.2
          have hy0 : y ≠ 0 := fun h0 => hByv (by rw [h0, (C.B_symm_zero 0 v).2 (C.B_zero_right v)])
          have hys_orth : C.B (C.ιS s).1.rep y = 0 := by
            have hyWs : y ∈ Hperp ⊓ C.perpSub (C.ιS s).1.rep := hne_hyp.symm ▸ hyW
            exact hyWs.2
          let vp : Fin d → K := y + (C.ιS s).1.rep
          have hvpH : vp ∉ Hperp := fun hpH => hsH (by
            have : (C.ιS s).1.rep = vp - y := by simp [vp]
            rw [this]; exact Hperp.sub_mem hpH hyW.1)
          have hvp0 : vp ≠ 0 := fun h0 => hvpH (h0 ▸ Hperp.zero_mem)
          have hvp_sing : C.isSing vp := C.sing_add_of_orth y _ hysing (C.ιS s).2 ((C.B_symm_zero y _).2 hys_orth)
          have hvp_u : C.B u vp = 0 := by
            have huy : C.B u y = 0 := by
              obtain ⟨α, β, rfl⟩ := huH
              rw [C.B_add_left, C.B_smul_left, C.B_smul_left, hyx', hyz', mul_zero, mul_zero, add_zero]
            rw [C.B_add_right, huy, hus, add_zero]
          have hvp_w : C.B vw vp ≠ 0 := by
            rw [C.B_add_right, hyw', zero_add]; exact hws
          obtain ⟨sy, cy, hcy⟩ := C.idxOfSing hy0 hysing
          obtain ⟨sp, cp, hcp⟩ := C.idxOfSing hvp0 hvp_sing
          have hsp_ne_hyp : (Hperp ⊓ C.perpSub (C.ιS sp).1.rep : Submodule K (Fin d → K)) ≠ Ww := by
            intro heq
            have hv_sp : C.B (C.ιS sp).1.rep v = 0 := (heq.symm ▸ hvW).2
            rw [hcp, C.B_smul_left] at hv_sp
            have hvpv : C.B vp v = 0 := (mul_eq_zero.1 hv_sp).resolve_left
              (fun h => cp.ne_zero (C.σ.injective (h.trans (map_zero C.σ).symm)))
            have hsv : C.B (C.ιS s).1.rep v = 0 := (hne_hyp.symm ▸ hvW).2
            rw [C.B_add_left, hsv, add_zero] at hvpv
            exact hByv hvpv
          have hsp_A2 : A2 sp = true := hStep2 sp
            (by rw [hcp, C.B_smul_right, hvp_u, mul_zero])
            (fun hH => hvpH (by
              have : vp = (cp⁻¹ : Kˣ) • (C.ιS sp).1.rep := by rw [hcp, Units.smul_def, smul_smul]; simp
              rw [this]; exact Hperp.smul_mem _ hH))
            (by rw [hcp, C.B_smul_right]; exact mul_ne_zero cp.ne_zero hvp_w)
            hsp_ne_hyp
          have hsy_A2 : A2 sy = true := hstep_mono A1 sy (hstep_mono init sy (hH_init sy
            ⟨show C.B vx (C.ιS sy).1.rep = 0 by rw [hcy, C.B_smul_right, hyx', mul_zero],
             show C.B vz (C.ιS sy).1.rep = 0 by rw [hcy, C.B_smul_right, hyz', mul_zero]⟩))
          have hne_yp : sy ≠ sp := fun heq => hvpH (by
            have h1 : (C.ιS sp).1.rep ∈ Hperp := by
              rw [← heq, hcy]; exact Hperp.smul_mem _ hyW.1
            have : vp = (cp⁻¹ : Kˣ) • (C.ιS sp).1.rep := by rw [hcp, Units.smul_def, smul_smul]; simp
            rw [this]; exact Hperp.smul_mem _ h1)
          have hp_yp : C.perpS sy sp = true := (C.perpS_iff sy sp).2 (by
            rw [hcy, hcp, C.B_smul_left, C.B_smul_right, C.B_add_right, C.sing_self_orth y hysing,
              (C.B_symm_zero y _).2 hys_orth, add_zero, mul_zero, mul_zero])
          have hon : OnLine (C.ιS sy).1 (C.ιS sp).1 (C.ιS s).1 := by
            rw [← Projectivization.mk_rep (C.ιS sy).1, ← Projectivization.mk_rep (C.ιS sp).1,
              ← Projectivization.mk_rep (C.ιS s).1, onLine_mk_iff]
            refine ⟨-((cy⁻¹ : Kˣ) : K), (cp⁻¹ : Kˣ), ?_⟩
            rw [hcy, hcp, neg_smul, smul_smul, smul_smul]
            simp [vp]
          exact hstep_line A2 sy sp s hsy_A2 hsp_A2 hne_yp hp_yp hon

/-- Abstract completeness theorem for `buildAmbientPG_OU?` from `PolarAmbientCtx`. -/
theorem PolarAmbientCtx.buildAmbientPG_OU?_complete {K : Type*} [Field K] [Fintype K]
    {d M : ℕ} (C : PolarAmbientCtx K d M) (hd9 : 9 ≤ d) (hM4 : 4 ≤ M)
    (hPG_le : Nat.card (ℙ K (Fin d → K)) ≤ M * M) :
    ∃ (N_pg : ℕ) (allPerps : Fin N_pg → List (Fin M)) (linePG : Fin N_pg → Fin N_pg → Fin N_pg → Bool)
      (hMle : M ≤ N_pg) (ιPG : Fin N_pg ≃ ℙ K (Fin d → K)),
      buildAmbientPG_OU? M C.perpS = some ⟨N_pg, allPerps, linePG⟩ ∧
      (∀ x : Fin M, ιPG ⟨x.1, Nat.lt_of_lt_of_le x.2 hMle⟩ = (C.ιS x).1) ∧
      (∀ P : Fin N_pg, ∀ s : Fin M, s ∈ allPerps P ↔ C.B (ιPG P).rep (C.ιS s).1.rep = 0) ∧
      (∀ P P' R : Fin N_pg, linePG P P' R = true ↔ OnLine (ιPG P) (ιPG P') (ιPG R)) := by
  classical
  let LOf : ℙ K (Fin d → K) → List (Fin M) := fun P =>
    (List.finRange M).filter fun s => decide (C.B P.rep (C.ιS s).1.rep = 0)
  have hLOf_inj : Function.Injective LOf := fun P₁ P₂ h => by
    have hmem : ∀ s : Fin M, C.B P₁.rep (C.ιS s).1.rep = 0 ↔ C.B P₂.rep (C.ιS s).1.rep = 0 := fun s => by
      have := iff_of_eq (congrArg (s ∈ ·) h)
      simpa [LOf] using this
    have hdim1 : d - 3 ≤ Module.finrank K (C.perpSub P₁.rep) := by
      have := C.finrank_perpSub_ge P₁.rep; omega
    have hle : C.perpSub P₁.rep ≤ C.perpSub P₂.rep := by
      rw [← C.span_sing_codim_le3 (C.perpSub P₁.rep) hdim1, Submodule.span_le]
      rintro v ⟨hv1, hvs⟩
      by_cases hv0 : v = 0
      · rw [hv0]; exact (C.perpSub _).zero_mem
      · obtain ⟨idx, c, hc⟩ := C.idxOfSing hv0 hvs
        have h1 : C.B P₁.rep (C.ιS idx).1.rep = 0 := by
          rw [hc, C.B_smul_right, show C.B P₁.rep v = 0 from hv1, mul_zero]
        have h2 := (hmem idx).1 h1
        rw [hc, C.B_smul_right] at h2
        exact (mul_eq_zero.1 h2).resolve_left c.ne_zero
    obtain ⟨c, hc⟩ := C.collin_of_perp_le P₁.rep_ne_zero P₂.rep_ne_zero hle
    rw [← Projectivization.mk_rep P₂, ← Projectivization.mk_rep P₁]
    exact ((Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨c, hc.symm⟩).symm
  set sPerps : List (List (Fin M)) := (List.finRange M).map fun x => (List.finRange M).filter (C.perpS x)
  have hsPerps_eq : ∀ x : Fin M, (List.finRange M).filter (C.perpS x) = LOf (C.ιS x).1 := fun x => by
    congr 1; funext s; exact Bool.eq_iff_iff.2 (by simp [C.perpS_iff])
  have hsnd : sPerps.Nodup := by
    rw [List.nodup_map_iff_inj_on (List.nodup_finRange M)]
    intro x _ y _ hxy
    rw [hsPerps_eq, hsPerps_eq] at hxy
    exact C.ιS.injective (Subtype.ext (hLOf_inj hxy))
  set extraRaw : List (List (Fin M)) :=
    (List.finRange M).flatMap fun x =>
      ((List.finRange M).filter fun z => !C.perpS x z).flatMap fun z =>
        ((List.finRange M).filter fun w => !C.perpS x w && !C.perpS z w).map fun w =>
          let init : Fin M → Bool := fun s => (C.perpS x s && C.perpS z s) || (s == w)
          (List.finRange M).filter (tsClose3 C.perpS init)
  set extraPerps := (extraRaw.filter fun L => !(L ∈ sPerps)).eraseDups
  set allList := sPerps ++ extraPerps
  have hall_mem_iff : ∀ L : List (Fin M), L ∈ allList ↔ ∃ P : ℙ K (Fin d → K), L = LOf P := by
    intro L
    simp only [allList, List.mem_append, extraPerps, List.mem_eraseDups, List.mem_filter,
      Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro (hS | ⟨hraw, -⟩)
      · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hS
        exact ⟨(C.ιS x).1, hsPerps_eq x⟩
      · simp only [extraRaw, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          Bool.not_eq_true', Bool.and_eq_true, List.mem_map] at hraw
        obtain ⟨x, z, hxz, w, ⟨hxw, hzw⟩, rfl⟩ := hraw
        set vx := (C.ιS x).1.rep; set vz := (C.ιS z).1.rep; set vw := (C.ιS w).1.rep
        have hBxz : C.B vx vz ≠ 0 := fun h => by rw [(C.perpS_iff x z).2 h] at hxz; cases hxz
        have hBxw : C.B vx vw ≠ 0 := fun h => by rw [(C.perpS_iff x w).2 h] at hxw; cases hxw
        have hBzw : C.B vz vw ≠ 0 := fun h => by rw [(C.perpS_iff z w).2 h] at hzw; cases hzw
        let a : K := C.σ.symm (C.B vz vw)
        let b : K := -C.σ.symm (C.B vx vw)
        let u : Fin d → K := a • vx + b • vz
        have huw : C.B u vw = 0 := by
          simp only [u, a, b, C.B_add_left, C.B_smul_left, map_neg, RingEquiv.apply_symm_apply]; ring
        have hu0 : u ≠ 0 := fun h0 => by
          have hb0 : C.σ.symm (C.B vx vw) ≠ 0 := fun h => hBxw (C.σ.symm.injective (h.trans (map_zero C.σ.symm).symm))
          have h1 : C.B vx u = 0 := by rw [h0, C.B_zero_right]
          rw [C.B_add_right, C.B_smul_right, C.B_smul_right, C.sing_self_orth vx (C.ιS x).2, mul_zero, zero_add] at h1
          exact hb0 (neg_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right hBxz))
        let P : ℙ K (Fin d → K) := Projectivization.mk K u hu0
        obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K P.rep u P.rep_ne_zero hu0).1 (Projectivization.mk_rep P)
        refine ⟨P, ?_⟩
        congr 1; funext s
        apply Bool.eq_iff_iff.2
        rw [C.tsClose3_eq_perp hd9 hxz hxw hzw hu0 huw ⟨a, b, rfl⟩ s, decide_eq_true_eq]
        have hc' : P.rep = (c : K) • u := by rw [← hc, Units.smul_def]
        rw [hc', C.B_smul_left, mul_eq_zero, or_iff_right
          (fun h => c.ne_zero (C.σ.injective (h.trans (map_zero C.σ).symm)))]
    · rintro ⟨P, rfl⟩
      by_cases hP : C.isSing P.rep
      · left
        let x := C.ιS.symm ⟨P, hP⟩
        have hx : (C.ιS x).1 = P := congrArg Subtype.val (C.ιS.apply_symm_apply ⟨P, hP⟩)
        exact List.mem_map.2 ⟨x, List.mem_finRange x, by rw [hsPerps_eq, hx]⟩
      · right
        have hnotS : LOf P ∉ sPerps := by
          intro hmem; obtain ⟨x, -, hx⟩ := List.mem_map.1 hmem
          rw [hsPerps_eq] at hx
          have hPx : (C.ιS x).1 = P := hLOf_inj hx
          exact hP (hPx ▸ (C.ιS x).2)
        refine ⟨?_, hnotS⟩
        obtain ⟨vx, vz, vw, hvx0, hvz0, hvw0, hxs, hzs, hws, hBxz, hBxw, hBzw, hPuw, a, b, hab⟩ :=
          C.exists_triple_of_aniso P.rep P.rep_ne_zero hP
        obtain ⟨x, cx, hcx⟩ := C.idxOfSing hvx0 hxs
        obtain ⟨z, cz, hcz⟩ := C.idxOfSing hvz0 hzs
        obtain ⟨w, cw, hcw⟩ := C.idxOfSing hvw0 hws
        have hxz : C.perpS x z = false := Bool.eq_false_iff.2 fun h => by
          have h1 := (C.perpS_iff x z).1 h; rw [hcx, hcz, C.B_smul_left, C.B_smul_right] at h1
          exact hBxz ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left
            (fun h0 => cx.ne_zero (C.σ.injective (h0.trans (map_zero C.σ).symm))))).resolve_left cz.ne_zero)
        have hxw : C.perpS x w = false := Bool.eq_false_iff.2 fun h => by
          have h1 := (C.perpS_iff x w).1 h; rw [hcx, hcw, C.B_smul_left, C.B_smul_right] at h1
          exact hBxw ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left
            (fun h0 => cx.ne_zero (C.σ.injective (h0.trans (map_zero C.σ).symm))))).resolve_left cw.ne_zero)
        have hzw : C.perpS z w = false := Bool.eq_false_iff.2 fun h => by
          have h1 := (C.perpS_iff z w).1 h; rw [hcz, hcw, C.B_smul_left, C.B_smul_right] at h1
          exact hBzw ((mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left
            (fun h0 => cz.ne_zero (C.σ.injective (h0.trans (map_zero C.σ).symm))))).resolve_left cw.ne_zero)
        have huw : C.B P.rep (C.ιS w).1.rep = 0 := by rw [hcw, C.B_smul_right, hPuw, mul_zero]
        have huH : ∃ a' b' : K, a' • (C.ιS x).1.rep + b' • (C.ιS z).1.rep = P.rep :=
          ⟨a * (cx⁻¹ : Kˣ), b * (cz⁻¹ : Kˣ), by
            rw [hcx, hcz, smul_smul, smul_smul]
            have h1 : (a * (cx⁻¹ : Kˣ)) * (cx : K) = a := by
              rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
            have h2 : (b * (cz⁻¹ : Kˣ)) * (cz : K) = b := by
              rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
            rw [h1, h2]; exact hab⟩
        simp only [extraRaw, List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and,
          Bool.not_eq_true', Bool.and_eq_true, List.mem_map]
        refine ⟨x, z, hxz, w, ⟨hxw, hzw⟩, ?_⟩
        congr 1; funext s
        exact Bool.eq_iff_iff.2 (by rw [C.tsClose3_eq_perp hd9 hxz hxw hzw P.rep_ne_zero huw huH s, decide_eq_true_eq])
  have hall_nd : allList.Nodup := by
    rw [List.nodup_append]
    refine ⟨hsnd, nodup_eraseDups_g5 _, fun L hL1 L' hL2 heq => ?_⟩
    subst heq
    have h2 := (List.mem_filter.1 (List.mem_eraseDups.1 hL2)).2
    simp [hL1] at h2
  let _ : Fintype (ℙ K (Fin d → K)) := Fintype.ofFinite _
  have hall_len : allList.length = Nat.card (ℙ K (Fin d → K)) := by
    have hbij : Fin allList.length ≃ ℙ K (Fin d → K) :=
      Equiv.ofBijective (fun i => ((hall_mem_iff (allList.get i)).1 (List.get_mem _ i)).choose)
        ⟨fun i j hij => by
          dsimp only at hij
          have hi := ((hall_mem_iff (allList.get i)).1 (List.get_mem _ i)).choose_spec
          have hj := ((hall_mem_iff (allList.get j)).1 (List.get_mem _ j)).choose_spec
          rw [hij] at hi
          exact (List.nodup_iff_injective_get.1 hall_nd) (hi.trans hj.symm),
         fun P => by
          obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hall_mem_iff (LOf P)).2 ⟨P, rfl⟩)
          refine ⟨⟨i, hi⟩, hLOf_inj ?_⟩
          have hspec := ((hall_mem_iff (allList.get ⟨i, hi⟩)).1 (List.get_mem _ _)).choose_spec
          exact hspec.symm.trans hget⟩
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr hbij, Fintype.card_fin]
  have hMle : M ≤ allList.length := by
    calc M = sPerps.length := by simp [sPerps]
      _ ≤ sPerps.length + extraPerps.length := Nat.le_add_right _ _
      _ = allList.length := (List.length_append ..).symm
  have hNle : allList.length ≤ M * M := hall_len ▸ hPG_le
  have hamb : buildAmbientPG_OU? M C.perpS = some ⟨allList.length, fun P => allList[P.1]'P.2,
      fun P P' R => if P == P' then R == P else
        (List.finRange M).all fun s => !(decide (s ∈ allList[P.1]'P.2) && decide (s ∈ allList[P'.1]'P'.2)) || decide (s ∈ allList[R.1]'R.2)⟩ := by
    change (if M < 4 then none else if !decide sPerps.Nodup then none else
      if !(decide (M ≤ allList.length) && decide (allList.length ≤ M * M) && decide allList.Nodup) then none else
      some (⟨allList.length, (fun P => allList[P.1]'P.2,
        fun P P' R => if P == P' then R == P else
          (List.finRange M).all fun s => !(decide (s ∈ allList[P.1]'P.2) && decide (s ∈ allList[P'.1]'P'.2)) || decide (s ∈ allList[R.1]'R.2))⟩ :
        Σ N_pg : ℕ, (Fin N_pg → List (Fin M)) × (Fin N_pg → Fin N_pg → Fin N_pg → Bool))) = _
    simp only [show ¬ M < 4 by omega, hsnd, hMle, hNle, hall_nd, decide_true, Bool.not_true,
      Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  let ιPG : Fin allList.length ≃ ℙ K (Fin d → K) :=
    Equiv.ofBijective (fun i => ((hall_mem_iff (allList.get i)).1 (List.get_mem _ i)).choose)
      ⟨fun i j hij => by
        dsimp only at hij
        have hi := ((hall_mem_iff (allList.get i)).1 (List.get_mem _ i)).choose_spec
        have hj := ((hall_mem_iff (allList.get j)).1 (List.get_mem _ j)).choose_spec
        rw [hij] at hi; exact (List.nodup_iff_injective_get.1 hall_nd) (hi.trans hj.symm),
       fun P => by
        obtain ⟨i, hi, hget⟩ := List.getElem_of_mem ((hall_mem_iff (LOf P)).2 ⟨P, rfl⟩)
        refine ⟨⟨i, hi⟩, hLOf_inj ?_⟩
        have hspec := ((hall_mem_iff (allList.get ⟨i, hi⟩)).1 (List.get_mem _ _)).choose_spec
        exact hspec.symm.trans hget⟩
  have hιPG_L : ∀ i : Fin allList.length, allList[i.1]'i.2 = LOf (ιPG i) := fun i =>
    ((hall_mem_iff (allList.get i)).1 (List.get_mem _ i)).choose_spec
  refine ⟨allList.length, fun P => allList[P.1]'P.2, _, hMle, ιPG, hamb, ?_, ?_, ?_⟩
  · intro x
    apply hLOf_inj; rw [← hιPG_L]
    have hxlt : x.1 < sPerps.length := by simp [sPerps]
    change (sPerps ++ extraPerps)[x.1] = LOf (C.ιS x).1
    rw [List.getElem_append_left hxlt]; simp [sPerps, hsPerps_eq]
  · intro P s
    dsimp only; rw [hιPG_L P]; simp [LOf]
  · intro P P' R
    by_cases hPP' : P = P'
    · subst hPP'
      simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      constructor
      · rintro rfl; exact onLine_left _ _
      · intro h
        rw [← Projectivization.mk_rep (ιPG P), ← Projectivization.mk_rep (ιPG R), onLine_mk_iff] at h
        obtain ⟨a, b, hab⟩ := h
        have hab' : (a + b) • (ιPG P).rep = (ιPG R).rep := by rw [add_smul]; exact hab
        have hnz : a + b ≠ 0 := fun h0 => (ιPG R).rep_ne_zero (by rw [← hab', h0, zero_smul])
        apply ιPG.injective
        rw [← Projectivization.mk_rep (ιPG R), ← Projectivization.mk_rep (ιPG P)]
        exact (Projectivization.mk_eq_mk_iff K _ _ _ _).2 ⟨Units.mk0 (a + b) hnz, hab'⟩
    · simp only [beq_eq_false_iff_ne.2 hPP', Bool.false_eq_true, ↓reduceIte, List.all_eq_true,
        List.mem_finRange, true_implies, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not, decide_eq_true_eq, hιPG_L]
      simp only [LOf, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
      constructor
      · intro hall
        let W := C.perpSub (ιPG P).rep ⊓ C.perpSub (ιPG P').rep
        have hdimW : d - 3 ≤ Module.finrank K W := by
          have h1 := C.finrank_perpSub_ge (ιPG P).rep
          have h2 := C.finrank_inter_perpSub_ge (C.perpSub (ιPG P).rep) (ιPG P').rep
          change d - 3 ≤ Module.finrank K (C.perpSub (ιPG P).rep ⊓ C.perpSub (ιPG P').rep : Submodule K (Fin d → K))
          omega
        have hle : W ≤ C.perpSub (ιPG R).rep := by
          rw [← C.span_sing_codim_le3 W hdimW, Submodule.span_le]
          rintro v ⟨⟨hv1, hv2⟩, hvs⟩
          by_cases hv0 : v = 0
          · rw [hv0]; exact (C.perpSub _).zero_mem
          · obtain ⟨idx, c, hc⟩ := C.idxOfSing hv0 hvs
            have h1 : C.B (ιPG P).rep (C.ιS idx).1.rep = 0 := by
              rw [hc, C.B_smul_right, show C.B (ιPG P).rep v = 0 from hv1, mul_zero]
            have h2 : C.B (ιPG P').rep (C.ιS idx).1.rep = 0 := by
              rw [hc, C.B_smul_right, show C.B (ιPG P').rep v = 0 from hv2, mul_zero]
            have h3 : C.B (ιPG R).rep (C.ιS idx).1.rep = 0 := by
              rcases hall idx with (hn | hn) | ht
              · exact absurd h1 hn
              · exact absurd h2 hn
              · exact ht
            rw [hc, C.B_smul_right] at h3
            exact (mul_eq_zero.1 h3).resolve_left c.ne_zero
        obtain ⟨a, b, hab⟩ := C.mem_span_pair_of_perp_inter_le hle
        rw [← Projectivization.mk_rep (ιPG P), ← Projectivization.mk_rep (ιPG P'),
          ← Projectivization.mk_rep (ιPG R), onLine_mk_iff]
        exact ⟨a, b, hab.symm⟩
      · intro hon s
        by_cases h1 : C.B (ιPG P).rep (C.ιS s).1.rep = 0
        · by_cases h2 : C.B (ιPG P').rep (C.ιS s).1.rep = 0
          · right
            rw [← Projectivization.mk_rep (ιPG P), ← Projectivization.mk_rep (ιPG P'),
              ← Projectivization.mk_rep (ιPG R), onLine_mk_iff] at hon
            obtain ⟨a, b, hab⟩ := hon
            rw [← hab, C.B_add_left, C.B_smul_left, C.B_smul_left, h1, h2, mul_zero, mul_zero, add_zero]
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)

end G4PolarAmbientCtx

end GaloisGroups.E2E.Primitive

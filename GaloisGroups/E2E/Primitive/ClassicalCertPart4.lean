import Mathlib
import GaloisGroups.E2E.Primitive.ClassicalCert

/-!
# Constructive Lean proofs of `AschbacherClassical1984` Part 4 (`PSL`, `PSp`, `PSU`, `PΩ`)

Proves `psl_cert_of_aschbacher`, `psp_cert_of_aschbacher`, `psu_cert_of_aschbacher`,
`pomega_cert_of_aschbacher`, and `aschbacherClassical_proved` from `PrimitiveLiterature`
and the helper lemmas in `GaloisGroups.E2E.Primitive.ClassicalCert`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction GaloisGroups GaloisGroups.E2E

open scoped LinearAlgebra.Projectivization commutatorElement TensorProduct Pointwise

section PolarAndProjCert

/-! ### Part 4: Projective (`PSL`) and polar (`PSp`, `PSU`, `PΩ`) certification -/

private lemma rep_mk_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (v : V) (hv : v ≠ 0) :
    ∃ c : Kˣ, (Projectivization.mk K v hv).rep = (c : K) • v := by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K (Projectivization.mk K v hv).rep v
    (Projectivization.rep_ne_zero _) hv).1 (Projectivization.mk_rep _)
  exact ⟨c, hc.symm⟩

private lemma projPerm_rep_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (g : GammaL K V) (P : ℙ K V) :
    ∃ c : Kˣ, (projHom K V g P).rep = (c : K) • g.1 P.rep := by
  have hrep_ne : g.1 P.rep ≠ 0 := GammaL_apply_ne_zero g P.rep_ne_zero
  have hmk : Projectivization.mk K (g.1 P.rep) hrep_ne = projHom K V g P := by
    conv_rhs => rw [← Projectivization.mk_rep P]
    exact (projPerm_mk g P.rep P.rep_ne_zero hrep_ne).symm
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K _ _ (Projectivization.rep_ne_zero _) hrep_ne).1
    ((Projectivization.mk_rep _).trans hmk.symm)
  exact ⟨c, hc.symm⟩

private lemma scalarHom_mem_GammaSp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : LinearMap.BilinForm K V) (c : Kˣ) :
    ((scalarHom K V c : GammaL K V) : Perm V) ∈ GammaSp K V B := by
  refine ⟨RingEquiv.refl K, (c : K) * (c : K), mul_ne_zero c.ne_zero c.ne_zero,
    fun x y => smul_add (c : K) x y, fun a x => smul_comm (c : K) a x, fun x y => ?_⟩
  change B ((c : K) • x) ((c : K) • y) = ((c : K) * (c : K)) * B x y
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

private lemma scalarHom_mem_GammaUV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B) (c : Kˣ) :
    ((scalarHom K V c : GammaL K V) : Perm V) ∈ GammaUV K V B := by
  refine ⟨(scalarHom K V c).2, RingEquiv.refl K, σ (c : K) * (c : K),
    mul_ne_zero (by rw [ne_eq, map_eq_zero]; exact c.ne_zero) c.ne_zero,
    fun a x => smul_comm (c : K) a x, fun x y => ?_⟩
  change B ((c : K) • x) ((c : K) • y) = (σ (c : K) * (c : K)) * B x y
  rw [hermitian_smul_left hB, hB.2.1]
  ring

private lemma scalarHom_mem_GammaOV {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (c : Kˣ) :
    ((scalarHom K V c : GammaL K V) : Perm V) ∈ GammaOV K V Q := by
  refine ⟨(scalarHom K V c).2, RingEquiv.refl K, (c : K) * (c : K), mul_ne_zero c.ne_zero c.ne_zero,
    fun a x => smul_comm (c : K) a x, fun x => ?_⟩
  change Q ((c : K) • x) = ((c : K) * (c : K)) * Q x
  rw [QuadraticMap.map_smul, smul_eq_mul]

private lemma lift_le_of_proj_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] (hd2 : 2 ≤ Module.finrank K V)
    {M : Subgroup (Perm V)} (hM : M ≤ GammaL K V)
    (hSc : (scalarHom K V).range.map (GammaL K V).subtype ≤ M)
    {H : Subgroup (Perm (ℙ K V))}
    (hH : H ≤ projImage K V M fun _ hg => GammaL_map_zero K V (hM hg)) :
    (H.comap (projHom K V)).map (GammaL K V).subtype ≤ M := by
  rintro g ⟨⟨g, hg⟩, hgH, rfl⟩
  have hg_img : projHom K V ⟨g, hg⟩ ∈ projImage K V M fun _ hg => GammaL_map_zero K V (hM hg) :=
    hH hgH
  rw [projImage_eq_map M hM] at hg_img
  obtain ⟨⟨g', hg'⟩, hg'M, heq⟩ := hg_img
  let g'_gam : GammaL K V := ⟨g', hg'⟩
  have hker : g'_gam⁻¹ * ⟨g, hg⟩ ∈ (projHom K V).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
  rw [gammaL_ker_projHom_eq_scalars hd2] at hker
  obtain ⟨c, hc⟩ := hker
  have hmul : (g'⁻¹ * g : Perm V) = ((scalarHom K V c : GammaL K V) : Perm V) := by
    have h1 := congrArg (fun z : GammaL K V => (z : Perm V)) hc
    simpa [g'_gam, Subgroup.coe_mul, Subgroup.coe_inv] using h1.symm
  have hg_eq : g = g' * ((scalarHom K V c : GammaL K V) : Perm V) := by
    rw [← hmul]
    group
  change g ∈ M
  rw [hg_eq]
  exact M.mul_mem hg'M (hSc ⟨scalarHom K V c, ⟨c, rfl⟩, rfl⟩)

private lemma mem_projImage_map {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] {M : Subgroup (Perm V)} (hM : M ≤ GammaL K V) {π : Perm (ℙ K V)}
    (hπ : π ∈ projImage K V M fun _ hg => GammaL_map_zero K V (hM hg)) :
    ∃ g : GammaL K V, g.1 ∈ M ∧ projHom K V g = π := by
  rw [projImage_eq_map M hM] at hπ
  obtain ⟨g, hgM, rfl⟩ := hπ
  exact ⟨g, hgM, rfl⟩

private lemma not_isPreprimitive_of_preserves_subset {Ω : Type*} {H : Subgroup (Perm Ω)}
    (S : Set Ω) (hne : S.Nonempty) (hprop : ∃ y : Ω, y ∉ S)
    (hinv : ∀ π ∈ H, ∀ x ∈ S, π x ∈ S) :
    ¬ IsPreprimitive H Ω := by
  intro hprim
  haveI := hprim.toIsPretransitive
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hprop
  obtain ⟨π, hπ⟩ := MulAction.exists_smul_eq H x y
  exact hy (hπ ▸ hinv π.1 π.2 x hx)

private lemma not_isPreprimitive_of_preserves_S_pts {Ω₀ : Type*} {P : Ω₀ → Prop}
    {H : Subgroup (Perm Ω₀)} (hH_inv : ∀ π ∈ H, ∀ x : {z // P z}, P (π x.1))
    {H_S : Subgroup (Perm {z // P z})}
    (hHS_to_H : ∀ πs ∈ H_S, ∃ π ∈ H, ∀ x : {z // P z}, (πs x).1 = π x.1)
    (S : Set {z // P z}) (hne : S.Nonempty) (hprop : ∃ y : {z // P z}, y ∉ S)
    (hinv : ∀ π (hπ : π ∈ H), ∀ x : {z // P z}, x ∈ S → ⟨π x.1, hH_inv π hπ x⟩ ∈ S) :
    ¬ IsPreprimitive H_S {z // P z} := by
  intro hprim
  haveI := hprim.toIsPretransitive
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := hprop
  obtain ⟨πs, hπs⟩ := MulAction.exists_smul_eq H_S x y
  obtain ⟨π, hπH, hagree⟩ := hHS_to_H πs.1 πs.2
  have hmem : ⟨π x.1, hH_inv π hπH x⟩ ∈ S := hinv π hπH x hx
  have heq : (πs • x : {z // P z}) = ⟨π x.1, hH_inv π hπH x⟩ :=
    Subtype.ext (hagree x)
  rw [← heq, hπs] at hmem
  exact hy hmem

private lemma not_isPreprimitive_of_block_S_pts {Ω₀ : Type*} {P : Ω₀ → Prop}
    {H : Subgroup (Perm Ω₀)} {H_S : Subgroup (Perm {z // P z})}
    (hHS_to_H : ∀ πs ∈ H_S, ∃ π ∈ H, ∀ x : {z // P z}, (πs x).1 = π x.1)
    (R : {z // P z} → {z // P z} → Prop)
    (hR_refl : ∀ x, R x x) (hR_symm : ∀ {x y}, R x y → R y x)
    (hR_trans : ∀ {x y z}, R x y → R y z → R x z)
    (hR_inv : ∀ π ∈ H, ∀ x y, R x y ↔ ∃ hx : P (π x.1), ∃ hy : P (π y.1),
      R ⟨π x.1, hx⟩ ⟨π y.1, hy⟩)
    {x₁ x₂ x₃ : {z // P z}} (hne : x₁ ≠ x₂) (h12 : R x₁ x₂) (h13 : ¬ R x₁ x₃) :
    ¬ IsPreprimitive H_S {z // P z} := by
  intro hprim
  let B : Set {z // P z} := {y | R x₁ y}
  have hR_HS : ∀ πs ∈ H_S, ∀ x y, R x y ↔ R (πs x) (πs y) := fun πs hπs x y => by
    obtain ⟨π, hπH, hagree⟩ := hHS_to_H πs hπs
    constructor
    · intro hxy
      obtain ⟨hx, hy, hxy'⟩ := (hR_inv π hπH x y).1 hxy
      have ex : πs x = ⟨π x.1, hx⟩ := Subtype.ext (hagree x)
      have ey : πs y = ⟨π y.1, hy⟩ := Subtype.ext (hagree y)
      rwa [ex, ey]
    · intro hxy
      have hx : P (π x.1) := (hagree x) ▸ (πs x).2
      have hy : P (π y.1) := (hagree y) ▸ (πs y).2
      refine (hR_inv π hπH x y).2 ⟨hx, hy, ?_⟩
      have ex : (⟨π x.1, hx⟩ : {z // P z}) = πs x := Subtype.ext (hagree x).symm
      have ey : (⟨π y.1, hy⟩ : {z // P z}) = πs y := Subtype.ext (hagree y).symm
      rwa [ex, ey]
  have hB_block : MulAction.IsBlock H_S B := by
    rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
    rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ ⟨z, hz₁, hz₂⟩
    rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
    have hR₁ : R (π₁ x₁) z := by
      have h := (hR_HS π₁ hπ₁ x₁ (π₁⁻¹ z)).1 hz₁
      rwa [perm_apply_inv_self] at h
    have hR₂ : R (π₂ x₁) z := by
      have h := (hR_HS π₂ hπ₂ x₁ (π₂⁻¹ z)).1 hz₂
      rwa [perm_apply_inv_self] at h
    have hR₁₂ : R (π₁ x₁) (π₂ x₁) := hR_trans hR₁ (hR_symm hR₂)
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
    change R x₁ (π₁⁻¹ w) ↔ R x₁ (π₂⁻¹ w)
    constructor
    · intro hw
      have hw' : R (π₁ x₁) w := by
        have h := (hR_HS π₁ hπ₁ x₁ (π₁⁻¹ w)).1 hw
        rwa [perm_apply_inv_self] at h
      have hw'' : R (π₂ x₁) w := hR_trans (hR_symm hR₁₂) hw'
      have h := (hR_HS π₂ hπ₂ x₁ (π₂⁻¹ w)).2
      rw [perm_apply_inv_self] at h
      exact h hw''
    · intro hw
      have hw' : R (π₂ x₁) w := by
        have h := (hR_HS π₂ hπ₂ x₁ (π₂⁻¹ w)).1 hw
        rwa [perm_apply_inv_self] at h
      have hw'' : R (π₁ x₁) w := hR_trans hR₁₂ hw'
      have h := (hR_HS π₁ hπ₁ x₁ (π₁⁻¹ w)).2
      rw [perm_apply_inv_self] at h
      exact h hw''
  rcases hprim.isTrivialBlock_of_isBlock hB_block with hsub | huniv
  · exact hne (hsub (hR_refl x₁) h12)
  · exact h13 (show x₃ ∈ B by rw [huniv]; trivial)

private lemma projHom_perm_invariant_submodule {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Nontrivial V] {G : Subgroup (Perm V)} (hG : G ≤ GammaL K V)
    {H : Subgroup (Perm (ℙ K V))}
    (hH_proj : (G.subgroupOf (GammaL K V)).map (projHom K V) = H)
    (W : Submodule K V) (hW : ∀ g ∈ G, g '' (W : Set V) = (W : Set V)) :
    ∀ π ∈ H, ∀ P : ℙ K V, P.rep ∈ W → (π P).rep ∈ W := by
  intro π hπ P hP
  haveI : Nontrivial V := ⟨⟨P.rep, 0, P.rep_ne_zero⟩⟩
  rw [← hH_proj] at hπ
  obtain ⟨⟨g, hg⟩, hgG, rfl⟩ := hπ
  have hmem : g P.rep ∈ W := (Set.ext_iff.1 (hW g hgG) (g P.rep)).1 ⟨P.rep, hP, rfl⟩
  obtain ⟨c, hc⟩ := projPerm_rep_smul ⟨g, hg⟩ P
  rw [hc]
  exact W.smul_mem c hmem

private lemma span_isotropic_hermitian_eq_top {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) (h2 : 2 ≤ Module.finrank K V) :
    Submodule.span K {v : V | B v v = 0} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨e, f, _, hee, hff, hef⟩ := exists_hyperbolic_pair_hermitian hσ hne hB h2
  have hfe : B f e = 1 := by rw [hB.2.2.1, hef, map_one]
  let y : V := x - B f x • e - B e x • f
  have hBey : B e y = 0 := by
    simp only [y, hermitian_sub_right hB, hB.2.1, hee, hef, mul_zero, mul_one, sub_zero, sub_self]
  have hBfy : B f y = 0 := by
    simp only [y, hermitian_sub_right hB, hB.2.1, hfe, hff, mul_one, mul_zero, sub_zero, sub_self]
  have hBye : B y e = 0 := by rw [hB.2.2.1, hBey, map_zero]
  have hByf : B y f = 0 := by rw [hB.2.2.1, hBfy, map_zero]
  have hfix : σ (-B y y) = -B y y := by
    rw [map_neg, hermitian_self_fixed hB y]
  obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 _ hfix
  let z : V := e + c • f + y
  have hBz : B z z = 0 := by
    simp only [z, hB.1, hermitian_add_left hB, hB.2.1, hermitian_smul_left hB, hee, hff, hef,
      hfe, hBey, hBfy, hBye, hByf, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    calc σ c + c + B y y = (c + σ c) + B y y := by ring
      _ = -B y y + B y y := by rw [hc]
      _ = 0 := neg_add_cancel _
  have hx_eq : x = z + (B f x - 1) • e + (B e x - c) • f := by
    simp only [z, y, sub_smul, one_smul]
    abel
  rw [hx_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.subset_span hBz) (Submodule.smul_mem _ _ (Submodule.subset_span hee)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hff))

private lemma span_singular_quadratic_eq_top {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (h3 : 3 ≤ Module.finrank K V) :
    Submodule.span K {v : V | Q v = 0} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨e, f, _, hee, hff, hef⟩ := exists_hyperbolic_pair_quadratic Q hQ h3
  let B := QuadraticMap.polarBilin Q
  have hfe : B f e = 1 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]; exact hef
  have he_self : B e e = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hee, smul_zero]
  have hf_self : B f f = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hff, smul_zero]
  let y : V := x - B f x • e - B e x • f
  have hBey : B e y = 0 := by
    simp only [y, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [he_self, hef]
    ring
  have hBfy : B f y = 0 := by
    simp only [y, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hfe, hf_self]
    ring
  let z : V := e + (-Q y) • f + y
  have hQcf : Q (e + (-Q y) • f) = -Q y := by
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q (-Q y) f, hee, hff, smul_zero, zero_add,
      zero_add, ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul, hef, mul_one]
  have hBcfy : B (e + (-Q y) • f) y = 0 := by
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hBey, hBfy, mul_zero, add_zero]
  have hQz : Q z = 0 := by
    have hadd : Q ((e + (-Q y) • f) + y) =
        Q (e + (-Q y) • f) + Q y + B (e + (-Q y) • f) y := by
      rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply]
    change Q ((e + (-Q y) • f) + y) = 0
    rw [hadd, hQcf, hBcfy, add_zero, neg_add_cancel]
  have hx_eq : x = z + (B f x - 1) • e + (B e x + Q y) • f := by
    simp only [z, y, sub_smul, add_smul, neg_smul, one_smul]
    abel
  rw [hx_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.subset_span hQz) (Submodule.smul_mem _ _ (Submodule.subset_span hee)))
    (Submodule.smul_mem _ _ (Submodule.subset_span hff))

private lemma exists_ne_zero_quadratic_mem_sub {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (W : Submodule K V) (h3 : 3 ≤ Module.finrank K W) :
    ∃ v ∈ W, v ≠ 0 ∧ Q v = 0 := by
  let Q_W : QuadraticForm K W := Q.comp W.subtype
  obtain ⟨w, hw0, hwQ⟩ := exists_ne_zero_quadratic_eq_zero Q_W h3
  exact ⟨w.1, w.2, fun h => hw0 (Subtype.ext h), hwQ⟩

private lemma exists_ne_zero_hermitian_mem_sub {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B)
    (W : Submodule K V) (h2 : 2 ≤ Module.finrank K W) :
    ∃ v ∈ W, v ≠ 0 ∧ B v v = 0 := by
  by_cases hnd : ∀ w : W, (∀ w' : W, B w.1 w'.1 = 0) → w = 0
  · let B_W : W → W → K := fun w₁ w₂ => B w₁.1 w₂.1
    have hBW : IsHermitianForm σ B_W :=
      ⟨fun x y z => hB.1 x.1 y.1 z.1, fun c x y => hB.2.1 c x.1 y.1,
        fun x y => hB.2.2.1 x.1 y.1, hnd⟩
    obtain ⟨w, hw0, hww⟩ := exists_ne_zero_hermitian_eq_zero hσ hne hBW h2
    exact ⟨w.1, w.2, fun h => hw0 (Subtype.ext h), hww⟩
  · push Not at hnd
    obtain ⟨w, hw_rad, hw0⟩ := hnd
    exact ⟨w.1, w.2, fun h => hw0 (Subtype.ext h), hw_rad w⟩

private lemma hermitian_orth_complement_inv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B)
    {G : Subgroup (Perm V)} (hG : G ≤ GammaUV K V B)
    (W : Submodule K V) (hW : ∀ g ∈ G, g '' (W : Set V) = (W : Set V)) :
    let Wp : Submodule K V :=
      { carrier := {u | ∀ w ∈ W, B w u = 0}
        zero_mem' := fun w _ => hermitian_zero_right hB w
        add_mem' := fun hu hv w hw => by rw [hB.1, hu w hw, hv w hw, add_zero]
        smul_mem' := fun c u hu w hw => by rw [hB.2.1, hu w hw, mul_zero] }
    ∀ g ∈ G, g '' (Wp : Set V) = (Wp : Set V) := by
  intro Wp g hg
  have hsub : ∀ g' ∈ G, ∀ u ∈ Wp, g' u ∈ Wp := by
    intro g' hg' u hu w hw
    obtain ⟨_, τ, c, _, _, hB'⟩ := hG hg'
    have hg'_inv_W : g'⁻¹ w ∈ W := by
      have hmem : w ∈ g' '' (W : Set V) := (hW g' hg').symm ▸ hw
      obtain ⟨w₀, hw₀, hw₀eq⟩ := hmem
      change g'.symm w ∈ W
      rwa [← hw₀eq, g'.symm_apply_apply]
    have h1 := hB' (g'⁻¹ w) u
    rw [perm_apply_inv_self, hu (g'⁻¹ w) hg'_inv_W, map_zero, mul_zero] at h1
    exact h1
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hsub g hg u hu
  · intro hx
    refine ⟨g⁻¹ x, hsub g⁻¹ (G.inv_mem hg) x hx, g.apply_symm_apply x⟩

private lemma quadratic_orth_complement_inv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V)
    {G : Subgroup (Perm V)} (hG : G ≤ GammaOV K V Q)
    (W : Submodule K V) (hW : ∀ g ∈ G, g '' (W : Set V) = (W : Set V)) :
    let B := QuadraticMap.polarBilin Q
    let Wp : Submodule K V :=
      { carrier := {u | ∀ w ∈ W, B w u = 0}
        zero_mem' := fun w _ => map_zero _
        add_mem' := fun hu hv w hw => by rw [map_add, hu w hw, hv w hw, add_zero]
        smul_mem' := fun c u hu w hw => by rw [map_smul, smul_eq_mul, hu w hw, mul_zero] }
    ∀ g ∈ G, g '' (Wp : Set V) = (Wp : Set V) := by
  intro B Wp g hg
  have hsub : ∀ g' ∈ G, ∀ u ∈ Wp, g' u ∈ Wp := by
    intro g' hg' u hu w hw
    obtain ⟨hg'_gam, τ, c, _, hs', hQ'⟩ := hG hg'
    obtain ⟨_, ha', _⟩ := hg'_gam
    have hg'_inv_W : g'⁻¹ w ∈ W := by
      have hmem : w ∈ g' '' (W : Set V) := (hW g' hg').symm ▸ hw
      obtain ⟨w₀, hw₀, hw₀eq⟩ := hmem
      change g'.symm w ∈ W
      rwa [← hw₀eq, g'.symm_apply_apply]
    have hpol : B (g' (g'⁻¹ w)) (g' u) = c * τ (B (g'⁻¹ w) u) := by
      simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
      rw [← ha' (g'⁻¹ w) u, hQ', hQ', hQ', map_sub, map_sub, mul_sub, mul_sub]
    rw [perm_apply_inv_self, hu (g'⁻¹ w) hg'_inv_W, map_zero, mul_zero] at hpol
    exact hpol
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩; exact hsub g hg u hu
  · intro hx
    refine ⟨g⁻¹ x, hsub g⁻¹ (G.inv_mem hg) x hx, g.apply_symm_apply x⟩

private lemma not_isPreprimitive_of_C1_PG {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V]
    {G : Subgroup (Perm V)} (hG : G ≤ GammaL K V)
    {H : Subgroup (Perm (ℙ K V))}
    (hH_proj : (G.subgroupOf (GammaL K V)).map (projHom K V) = H)
    (hC1 : IsAschbacherC1 (K := K) G) :
    ¬ IsPreprimitive H (ℙ K V) := by
  obtain ⟨W, hWbot, hWtop, hW⟩ := hC1
  have hne : ({P : ℙ K V | P.rep ∈ W} : Set (ℙ K V)).Nonempty := by
    rw [Submodule.ne_bot_iff] at hWbot
    obtain ⟨v, hvW, hv0⟩ := hWbot
    let P := Projectivization.mk K v hv0
    refine ⟨P, ?_⟩
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v hv0
    change (Projectivization.mk K v hv0).rep ∈ W
    rw [hc]
    exact W.smul_mem c hvW
  have hprop : ∃ y : ℙ K V, y ∉ ({P : ℙ K V | P.rep ∈ W} : Set (ℙ K V)) := by
    have hex : ∃ v : V, v ∉ W := by
      by_contra h
      push Not at h
      exact hWtop (eq_top_iff.2 fun v _ => h v)
    obtain ⟨v, hvW⟩ := hex
    have hv0 : v ≠ 0 := fun h0 => hvW (h0 ▸ W.zero_mem)
    let P := Projectivization.mk K v hv0
    refine ⟨P, fun hmem => hvW ?_⟩
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v hv0
    have hv_eq : v = (c⁻¹ : Kˣ).1 • P.rep := by
      rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rw [hv_eq]
    exact W.smul_mem _ hmem
  exact not_isPreprimitive_of_preserves_subset {P : ℙ K V | P.rep ∈ W} hne hprop
    (projHom_perm_invariant_submodule hG hH_proj W hW)

private lemma hermitian_orth_finrank_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {σ : K ≃+* K} {B : V → V → K} (hB : IsHermitianForm σ B)
    (W : Submodule K V) :
    let Wp : Submodule K V :=
      { carrier := {u | ∀ w ∈ W, B w u = 0}
        zero_mem' := fun w _ => hermitian_zero_right hB w
        add_mem' := fun hu hv w hw => by rw [hB.1, hu w hw, hv w hw, add_zero]
        smul_mem' := fun c u hu w hw => by rw [hB.2.1, hu w hw, mul_zero] }
    Module.finrank K V ≤ Module.finrank K W + Module.finrank K Wp := by
  intro Wp
  let bW := Module.finBasis K W
  let φ : V →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun v i => B (bW i : V) v
      map_add' := fun u v => funext fun i => hB.1 _ u v
      map_smul' := fun c v => funext fun i => hB.2.1 c _ v }
  have hker : LinearMap.ker φ = Wp := by
    ext v
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
    constructor
    · intro hv w hw
      have hspan_w : ∀ z : W, z ∈ Submodule.span K (Set.range bW) → B z.1 v = 0 := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hv i
        | zero => exact hermitian_zero_left hB v
        | add x y _ _ hx hy =>
          change B (x.1 + y.1) v = 0
          rw [hermitian_add_left hB, hx, hy, add_zero]
        | smul a x _ hx =>
          change B (a • x.1) v = 0
          rw [hermitian_smul_left hB, hx, mul_zero]
      exact hspan_w ⟨w, hw⟩ (by rw [bW.span_eq]; trivial)
    · intro hv i
      exact hv (bW i : V) (bW i).2
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K W := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_fin_fun] at hle
  rw [hker] at hrk
  omega

private lemma quadratic_orth_finrank_add {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (Q : QuadraticForm K V) (W : Submodule K V) :
    let B := QuadraticMap.polarBilin Q
    let Wp : Submodule K V :=
      { carrier := {u | ∀ w ∈ W, B w u = 0}
        zero_mem' := fun w _ => map_zero _
        add_mem' := fun hu hv w hw => by rw [map_add, hu w hw, hv w hw, add_zero]
        smul_mem' := fun c u hu w hw => by rw [map_smul, smul_eq_mul, hu w hw, mul_zero] }
    Module.finrank K V ≤ Module.finrank K W + Module.finrank K Wp := by
  intro B Wp
  let bW := Module.finBasis K W
  let φ : V →ₗ[K] (Fin (Module.finrank K W) → K) :=
    { toFun := fun v i => B (bW i : V) v
      map_add' := fun u v => funext fun i => map_add _ u v
      map_smul' := fun c v => funext fun i => by simp [smul_eq_mul] }
  have hker : LinearMap.ker φ = Wp := by
    ext v
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff, Pi.zero_apply]
    constructor
    · intro hv w hw
      have hspan_w : ∀ z : W, z ∈ Submodule.span K (Set.range bW) → B z.1 v = 0 := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hv i
        | zero => exact LinearMap.map_zero₂ B v
        | add x y _ _ hx hy =>
          change B (x.1 + y.1) v = 0
          rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
        | smul a x _ hx =>
          change B (a • x.1) v = 0
          rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hx, mul_zero]
      exact hspan_w ⟨w, hw⟩ (by rw [bW.span_eq]; trivial)
    · intro hv i
      exact hv (bW i : V) (bW i).2
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : Module.finrank K (LinearMap.range φ) ≤ Module.finrank K W := by
    have hle := Submodule.finrank_le (LinearMap.range φ)
    rwa [Module.finrank_fin_fun] at hle
  rw [hker] at hrk
  omega

private lemma not_isPreprimitive_of_C1_hermitian {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) (hd9 : 9 ≤ Module.finrank K V)
    {G : Subgroup (Perm V)} (hG : G ≤ GammaUV K V B)
    {H : Subgroup (Perm (ℙ K V))}
    (hH_proj : (G.subgroupOf (GammaL K V)).map (projHom K V) = H)
    (hH_inv : ∀ π ∈ H, ∀ P : {P : ℙ K V // B P.rep P.rep = 0}, B (π P.1).rep (π P.1).rep = 0)
    {H_S : Subgroup (Perm {P : ℙ K V // B P.rep P.rep = 0})}
    (hHS_to_H : ∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1)
    (hC1 : IsAschbacherC1 (K := K) G) :
    ¬ IsPreprimitive H_S {P : ℙ K V // B P.rep P.rep = 0} := by
  let S_pts := {P : ℙ K V // B P.rep P.rep = 0}
  obtain ⟨W, hWbot, hWtop, hW⟩ := hC1
  have hG_gam : G ≤ GammaL K V := fun g hg => (hG hg).1
  have hspan : Submodule.span K {v : V | B v v = 0} = ⊤ :=
    span_isotropic_hermitian_eq_top hσ hne hB (by omega)
  have hkills : ∀ (U : Submodule K V), U ≠ ⊤ →
      (∀ g ∈ G, g '' (U : Set V) = (U : Set V)) →
      (∃ v ∈ U, v ≠ 0 ∧ B v v = 0) → False → False := fun _ _ _ _ h => h
  have hfrom : ∀ (U : Submodule K V), U ≠ ⊤ →
      (∀ g ∈ G, g '' (U : Set V) = (U : Set V)) →
      (∃ v ∈ U, v ≠ 0 ∧ B v v = 0) →
      ¬ IsPreprimitive H_S S_pts := by
    intro U hUtop hUinv ⟨v, hvU, hv0, hBv⟩
    let P₀ : S_pts := ⟨Projectivization.mk K v hv0, by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v hv0
      rw [hc, hermitian_smul_left hB, hB.2.1, hBv, mul_zero, mul_zero]⟩
    have hP₀ : P₀.1.rep ∈ U := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v hv0
      rw [show P₀.1 = Projectivization.mk K v hv0 from rfl, hc]
      exact U.smul_mem c hvU
    have hprop : ∃ y : S_pts, y.1.rep ∉ U := by
      by_contra h
      push Not at h
      have hsub : {v : V | B v v = 0} ⊆ (U : Set V) := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0]; exact U.zero_mem
        · let Px : S_pts := ⟨Projectivization.mk K x hx0, by
            obtain ⟨c, hc⟩ := rep_mk_smul (K := K) x hx0
            rw [hc, hermitian_smul_left hB, hB.2.1, hx, mul_zero, mul_zero]⟩
          have hx_mem : Px.1.rep ∈ U := h Px
          obtain ⟨c, hc⟩ := rep_mk_smul (K := K) x hx0
          have hx_eq : x = (c⁻¹ : Kˣ).1 • Px.1.rep := by
            change x = (c⁻¹ : Kˣ).1 • (Projectivization.mk K x hx0).rep
            rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          rw [hx_eq]; exact U.smul_mem _ hx_mem
      have htop : Submodule.span K {v : V | B v v = 0} ≤ U := Submodule.span_le.2 hsub
      rw [hspan] at htop
      exact hUtop (top_le_iff.1 htop)
    obtain ⟨y, hy⟩ := hprop
    exact not_isPreprimitive_of_preserves_S_pts hH_inv hHS_to_H {P : S_pts | P.1.rep ∈ U}
      ⟨P₀, hP₀⟩ ⟨y, hy⟩ fun π hπ x hx => projHom_perm_invariant_submodule hG_gam hH_proj U hUinv π hπ x.1 hx
  by_cases hex : ∃ v ∈ W, v ≠ 0 ∧ B v v = 0
  · exact hfrom W hWtop hW hex
  · have hdimW : Module.finrank K W ≤ 1 := by
      by_contra h2
      have h2' : 2 ≤ Module.finrank K W := by omega
      exact hex (exists_ne_zero_hermitian_mem_sub hσ hne hB W h2')
    let Wp : Submodule K V :=
      { carrier := {u | ∀ w ∈ W, B w u = 0}
        zero_mem' := fun w _ => hermitian_zero_right hB w
        add_mem' := fun hu hv w hw => by rw [hB.1, hu w hw, hv w hw, add_zero]
        smul_mem' := fun c u hu w hw => by rw [hB.2.1, hu w hw, mul_zero] }
    have hWp_inv : ∀ g ∈ G, g '' (Wp : Set V) = (Wp : Set V) :=
      hermitian_orth_complement_inv hB hG W hW
    have hWp_top : Wp ≠ ⊤ := by
      intro htop
      rw [Submodule.ne_bot_iff] at hWbot
      obtain ⟨w, hwW, hw0⟩ := hWbot
      exact hw0 (hB.2.2.2 w fun v => by
        have hv : v ∈ Wp := htop ▸ Submodule.mem_top
        exact hv w hwW)
    have hdimWp : 2 ≤ Module.finrank K Wp := by
      have hle := hermitian_orth_finrank_add hB W
      change Module.finrank K V ≤ Module.finrank K W + Module.finrank K Wp at hle
      omega
    exact hfrom Wp hWp_top hWp_inv (exists_ne_zero_hermitian_mem_sub hσ hne hB Wp hdimWp)

private lemma not_isPreprimitive_of_C1_quadratic {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (hd9 : 9 ≤ Module.finrank K V)
    {G : Subgroup (Perm V)} (hG : G ≤ GammaOV K V Q)
    {H : Subgroup (Perm (ℙ K V))}
    (hH_proj : (G.subgroupOf (GammaL K V)).map (projHom K V) = H)
    (hH_inv : ∀ π ∈ H, ∀ P : {P : ℙ K V // Q P.rep = 0}, Q (π P.1).rep = 0)
    {H_S : Subgroup (Perm {P : ℙ K V // Q P.rep = 0})}
    (hHS_to_H : ∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1)
    (hC1 : IsAschbacherC1 (K := K) G) :
    ¬ IsPreprimitive H_S {P : ℙ K V // Q P.rep = 0} := by
  let S_pts := {P : ℙ K V // Q P.rep = 0}
  obtain ⟨W, hWbot, hWtop, hW⟩ := hC1
  have hG_gam : G ≤ GammaL K V := fun g hg => (hG hg).1
  have hspan : Submodule.span K {v : V | Q v = 0} = ⊤ :=
    span_singular_quadratic_eq_top Q hQ (by omega)
  have hfrom : ∀ (U : Submodule K V), U ≠ ⊤ →
      (∀ g ∈ G, g '' (U : Set V) = (U : Set V)) →
      (∃ v ∈ U, v ≠ 0 ∧ Q v = 0) →
      ¬ IsPreprimitive H_S S_pts := by
    intro U hUtop hUinv ⟨v, hvU, hv0, hQv⟩
    let P₀ : S_pts := ⟨Projectivization.mk K v hv0, by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v hv0
      rw [hc, QuadraticMap.map_smul, hQv, smul_zero]⟩
    have hP₀ : P₀.1.rep ∈ U := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v hv0
      rw [show P₀.1 = Projectivization.mk K v hv0 from rfl, hc]
      exact U.smul_mem c hvU
    have hprop : ∃ y : S_pts, y.1.rep ∉ U := by
      by_contra h
      push Not at h
      have hsub : {v : V | Q v = 0} ⊆ (U : Set V) := by
        intro x hx
        by_cases hx0 : x = 0
        · rw [hx0]; exact U.zero_mem
        · let Px : S_pts := ⟨Projectivization.mk K x hx0, by
            obtain ⟨c, hc⟩ := rep_mk_smul (K := K) x hx0
            rw [hc, QuadraticMap.map_smul, hx, smul_zero]⟩
          have hx_mem : Px.1.rep ∈ U := h Px
          obtain ⟨c, hc⟩ := rep_mk_smul (K := K) x hx0
          have hx_eq : x = (c⁻¹ : Kˣ).1 • Px.1.rep := by
            change x = (c⁻¹ : Kˣ).1 • (Projectivization.mk K x hx0).rep
            rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          rw [hx_eq]; exact U.smul_mem _ hx_mem
      have htop : Submodule.span K {v : V | Q v = 0} ≤ U := Submodule.span_le.2 hsub
      rw [hspan] at htop
      exact hUtop (top_le_iff.1 htop)
    obtain ⟨y, hy⟩ := hprop
    exact not_isPreprimitive_of_preserves_S_pts hH_inv hHS_to_H {P : S_pts | P.1.rep ∈ U}
      ⟨P₀, hP₀⟩ ⟨y, hy⟩ fun π hπ x hx => projHom_perm_invariant_submodule hG_gam hH_proj U hUinv π hπ x.1 hx
  by_cases hex : ∃ v ∈ W, v ≠ 0 ∧ Q v = 0
  · exact hfrom W hWtop hW hex
  · have hdimW : Module.finrank K W ≤ 2 := by
      by_contra h3
      have h3' : 3 ≤ Module.finrank K W := by omega
      exact hex (exists_ne_zero_quadratic_mem_sub Q W h3')
    let B := QuadraticMap.polarBilin Q
    let Wp : Submodule K V :=
      { carrier := {u | ∀ w ∈ W, B w u = 0}
        zero_mem' := fun w _ => map_zero _
        add_mem' := fun hu hv w hw => by rw [map_add, hu w hw, hv w hw, add_zero]
        smul_mem' := fun c u hu w hw => by rw [map_smul, smul_eq_mul, hu w hw, mul_zero] }
    have hWp_inv : ∀ g ∈ G, g '' (Wp : Set V) = (Wp : Set V) :=
      quadratic_orth_complement_inv Q hG W hW
    have hWp_top : Wp ≠ ⊤ := by
      intro htop
      rw [Submodule.ne_bot_iff] at hWbot
      obtain ⟨w, hwW, hw0⟩ := hWbot
      exact hw0 (hQ.1 w fun v => by
        have hv : v ∈ Wp := htop ▸ Submodule.mem_top
        exact hv w hwW)
    have hdimWp : 3 ≤ Module.finrank K Wp := by
      have hle := quadratic_orth_finrank_add Q W
      change Module.finrank K V ≤ Module.finrank K W + Module.finrank K Wp at hle
      omega
    exact hfrom Wp hWp_top hWp_inv (exists_ne_zero_quadratic_mem_sub Q Wp hdimWp)

private lemma not_isPreprimitive_of_C2_PG {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Nontrivial V]
    {G : Subgroup (Perm V)} (hG : G ≤ GammaL K V)
    {H : Subgroup (Perm (ℙ K V))}
    (hH_proj : (G.subgroupOf (GammaL K V)).map (projHom K V) = H)
    (l : ℕ) (W : Fin l → Submodule K V) (hl : 2 ≤ l) (hWne : ∀ i, W i ≠ ⊥)
    (hdim : ∀ i j, Module.finrank K (W i) = Module.finrank K (W j))
    (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j))
    (hperm : ∀ g ∈ G, ∃ τ : Perm (Fin l), ∀ i, g '' ((W i : Submodule K V) : Set V) = (W (τ i) : Set V)) :
    ¬ IsPreprimitive H (ℙ K V) := by
  let i₀ : Fin l := ⟨0, by omega⟩
  let i₁ : Fin l := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hne₁ : ∃ v₁ ∈ W i₁, v₁ ≠ 0 := (Submodule.ne_bot_iff _).1 (hWne i₁)
  obtain ⟨v₁, hv₁W, hv₁0⟩ := hne₁
  by_cases hdim2 : 2 ≤ Module.finrank K (W i₀)
  · intro hprim
    let b0 := Module.finBasis K (W i₀)
    let u₀ : V := b0 ⟨0, by omega⟩
    let u₁ : V := b0 ⟨1, by omega⟩
    have hu₀0 : u₀ ≠ 0 := fun h => b0.ne_zero ⟨0, by omega⟩ (Subtype.ext h)
    have hu₁0 : u₁ ≠ 0 := fun h => b0.ne_zero ⟨1, by omega⟩ (Subtype.ext h)
    let P₀ : ℙ K V := Projectivization.mk K u₀ hu₀0
    let P₁ : ℙ K V := Projectivization.mk K u₁ hu₁0
    let P_out : ℙ K V := Projectivization.mk K v₁ hv₁0
    have hP₀₁ : P₀ ≠ P₁ := by
      intro h
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff K u₀ u₁ hu₀0 hu₁0).1 h
      have hc' : c • (b0 ⟨1, by omega⟩) = b0 ⟨0, by omega⟩ := Subtype.ext hc
      have hr := congrArg (fun z => b0.repr z ⟨0, by omega⟩) hc'
      rw [Units.smul_def, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hr
      simp only [b0.repr_self, Finsupp.single_apply, Fin.ext_iff] at hr
      simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero] at hr
      exact zero_ne_one hr
    let R : ℙ K V → ℙ K V → Prop := fun x y =>
      ∃ i : Fin l, x.rep ∈ W i ∧ y.rep ∈ W i
    have hR_trans : ∀ {x y z : ℙ K V}, R x y → R y z → R x z := by
      rintro x y z ⟨i, hxi, hyi⟩ ⟨j, hyj, hzj⟩
      have hij : i = j := by
        by_contra hne
        have hy_le : W j ≤ ⨆ k ≠ i, W k := le_iSup_of_le j (le_iSup_of_le (Ne.symm hne) le_rfl)
        have hbot := (hdisj i).le_bot ⟨hyi, hy_le hyj⟩
        exact y.rep_ne_zero hbot
      subst hij
      exact ⟨i, hxi, hzj⟩
    let B : Set (ℙ K V) := {P | P.rep ∈ W i₀}
    have hP₀_mem : P₀ ∈ B := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) u₀ hu₀0
      change P₀.rep ∈ W i₀
      dsimp only [P₀]
      rw [hc]
      exact (W i₀).smul_mem c (b0 ⟨0, by omega⟩).2
    have hP₁_mem : P₁ ∈ B := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) u₁ hu₁0
      change P₁.rep ∈ W i₀
      dsimp only [P₁]
      rw [hc]
      exact (W i₀).smul_mem c (b0 ⟨1, by omega⟩).2
    have hPout_not : P_out ∉ B := by
      intro hmem
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v₁ hv₁0
      have hv_in0 : v₁ ∈ W i₀ := by
        have hv_eq : v₁ = (c⁻¹ : Kˣ).1 • P_out.rep := by
          change v₁ = (c⁻¹ : Kˣ).1 • (Projectivization.mk K v₁ hv₁0).rep
          rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        rw [hv_eq]; exact (W i₀).smul_mem _ hmem
      have hle : W i₁ ≤ ⨆ j ≠ i₀, W j := le_iSup_of_le i₁ (le_iSup_of_le hi₀₁.symm le_rfl)
      exact hv₁0 ((hdisj i₀).le_bot ⟨hv_in0, hle hv₁W⟩)
    have hB_block : MulAction.IsBlock H B := by
      rw [MulAction.isBlock_iff_smul_eq_smul_of_nonempty]
      rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ ⟨z, hz₁, hz₂⟩
      rw [Set.mem_smul_set_iff_inv_smul_mem] at hz₁ hz₂
      have lift_img : ∀ (π : Perm (ℙ K V)), π ∈ H → ∃ τ : Perm (Fin l),
          ∀ P : ℙ K V, ∀ i, P.rep ∈ W i ↔ (π P).rep ∈ W (τ i) := by
        intro π hπ
        haveI : Nontrivial V := ⟨⟨v₁, 0, hv₁0⟩⟩
        rw [← hH_proj] at hπ
        obtain ⟨⟨g, hg⟩, hgG, rfl⟩ := hπ
        obtain ⟨τ, hτ⟩ := hperm g hgG
        refine ⟨τ, fun P i => ?_⟩
        obtain ⟨c₁, hc₁⟩ := projPerm_rep_smul ⟨g, hg⟩ P
        have hc₂ : g P.rep = (c₁⁻¹ : Kˣ).1 • ((projHom K V ⟨g, hg⟩) P).rep := by
          rw [hc₁, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        constructor
        · intro hP
          have hmem : g P.rep ∈ W (τ i) := (Set.ext_iff.1 (hτ i) (g P.rep)).1 ⟨P.rep, hP, rfl⟩
          rw [hc₁]; exact (W (τ i)).smul_mem c₁ hmem
        · intro hπP
          have hmem : g P.rep ∈ W (τ i) := by rw [hc₂]; exact (W (τ i)).smul_mem _ hπP
          obtain ⟨u, hu, hu_eq⟩ := (Set.ext_iff.1 (hτ i) (g P.rep)).2 hmem
          rwa [← g.injective hu_eq]
      obtain ⟨τ₁, hτ₁⟩ := lift_img π₁ hπ₁
      obtain ⟨τ₂, hτ₂⟩ := lift_img π₂ hπ₂
      have hz1' : z.rep ∈ W (τ₁ i₀) := by
        have := (hτ₁ (π₁⁻¹ z) i₀).1 hz₁
        simpa using this
      have hz2' : z.rep ∈ W (τ₂ i₀) := by
        have := (hτ₂ (π₂⁻¹ z) i₀).1 hz₂
        simpa using this
      have hτeq : τ₁ i₀ = τ₂ i₀ := by
        by_contra hne
        have hle : W (τ₂ i₀) ≤ ⨆ k ≠ τ₁ i₀, W k := le_iSup_of_le (τ₂ i₀) (le_iSup_of_le (Ne.symm hne) le_rfl)
        exact z.rep_ne_zero ((hdisj (τ₁ i₀)).le_bot ⟨hz1', hle hz2'⟩)
      ext w
      rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_smul_set_iff_inv_smul_mem]
      have w1 := hτ₁ (π₁⁻¹ w) i₀
      have w2 := hτ₂ (π₂⁻¹ w) i₀
      simp only [perm_apply_inv_self] at w1 w2
      change (π₁⁻¹ w).rep ∈ W i₀ ↔ (π₂⁻¹ w).rep ∈ W i₀
      rw [w1, w2, hτeq]
    rcases hprim.isTrivialBlock_of_isBlock hB_block with hsub | huniv
    · exact hP₀₁ (hsub hP₀_mem hP₁_mem)
    · exact hPout_not (huniv ▸ Set.mem_univ P_out)
  · let S_1 : Set (ℙ K V) := {P | ∃ i : Fin l, P.rep ∈ W i}
    obtain ⟨v₀, hv₀W, hv₀0⟩ := (Submodule.ne_bot_iff _).1 (hWne i₀)
    have hne : S_1.Nonempty := ⟨Projectivization.mk K v₀ hv₀0, i₀, by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v₀ hv₀0
      rw [hc]; exact (W i₀).smul_mem c hv₀W⟩
    have hv01_ne : v₀ + v₁ ≠ 0 := by
      intro h0
      have heq : v₀ = -v₁ := eq_neg_of_add_eq_zero_left h0
      have hmem1 : v₀ ∈ W i₁ := by rw [heq]; exact (W i₁).neg_mem hv₁W
      have hle : W i₁ ≤ ⨆ j ≠ i₀, W j := le_iSup_of_le i₁ (le_iSup_of_le hi₀₁.symm le_rfl)
      exact hv₀0 ((hdisj i₀).le_bot ⟨hv₀W, hle hmem1⟩)
    have hprop : ∃ y : ℙ K V, y ∉ S_1 := by
      refine ⟨Projectivization.mk K (v₀ + v₁) hv01_ne, fun ⟨i, hi⟩ => ?_⟩
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) (v₀ + v₁) hv01_ne
      have hv_sum : v₀ + v₁ ∈ W i := by
        have hv_eq : v₀ + v₁ = (c⁻¹ : Kˣ).1 • (Projectivization.mk K (v₀ + v₁) hv01_ne).rep := by
          rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
        rw [hv_eq]; exact (W i).smul_mem _ hi
      by_cases hi0 : i = i₀
      · subst hi0
        have hv1_in : v₁ ∈ W i₀ := by
          have := (W i₀).sub_mem hv_sum hv₀W
          simpa using this
        have hle : W i₁ ≤ ⨆ j ≠ i₀, W j := le_iSup_of_le i₁ (le_iSup_of_le hi₀₁.symm le_rfl)
        exact hv₁0 ((hdisj i₀).le_bot ⟨hv1_in, hle hv₁W⟩)
      · have hv0_in : v₀ ∈ W i := by
          by_cases hi1 : i = i₁
          · subst hi1
            have := (W i₁).sub_mem hv_sum hv₁W
            simpa using this
          · exfalso
            have hv_disj : v₀ + v₁ ∈ ⨆ j ≠ i, W j :=
              Submodule.add_mem _ (Submodule.mem_iSup_of_mem i₀ (Submodule.mem_iSup_of_mem (Ne.symm hi0) hv₀W))
                (Submodule.mem_iSup_of_mem i₁ (Submodule.mem_iSup_of_mem (Ne.symm hi1) hv₁W))
            exact hv01_ne ((hdisj i).le_bot ⟨hv_sum, hv_disj⟩)
        have hle : W i ≤ ⨆ j ≠ i₀, W j := le_iSup_of_le i (le_iSup_of_le hi0 le_rfl)
        exact hv₀0 ((hdisj i₀).le_bot ⟨hv₀W, hle hv0_in⟩)
    have hinv : ∀ π ∈ H, ∀ P ∈ S_1, π P ∈ S_1 := by
      rintro π hπ P ⟨i, hPi⟩
      haveI : Nontrivial V := ⟨⟨v₀, 0, hv₀0⟩⟩
      rw [← hH_proj] at hπ
      obtain ⟨⟨g, hg⟩, hgG, rfl⟩ := hπ
      obtain ⟨τ, hτ⟩ := hperm g hgG
      refine ⟨τ i, ?_⟩
      obtain ⟨c, hc⟩ := projPerm_rep_smul ⟨g, hg⟩ P
      have hmem : g P.rep ∈ W (τ i) := (Set.ext_iff.1 (hτ i) (g P.rep)).1 ⟨P.rep, hPi, rfl⟩
      rw [hc]; exact (W (τ i)).smul_mem c hmem
    exact not_isPreprimitive_of_preserves_subset S_1 hne hprop hinv

private lemma directSum_unique {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j))
    (c d : Fin l → V) (hc : ∀ i, c i ∈ W i) (hd : ∀ i, d i ∈ W i)
    (heq : ∑ i : Fin l, c i = ∑ i : Fin l, d i) :
    ∀ i, c i = d i := by
  intro i
  have hsub : c i - d i = ∑ j ∈ Finset.univ.erase i, (d j - c j) := by
    have h1 := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
    have h2 := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    rw [← h1, ← h2] at heq
    have h3 : (c i - d i) + ∑ x ∈ Finset.univ.erase i, (c x - d x) = 0 := by
      rw [Finset.sum_sub_distrib]
      calc (c i - d i) + (∑ x ∈ Finset.univ.erase i, c x - ∑ x ∈ Finset.univ.erase i, d x)
          = (c i + ∑ x ∈ Finset.univ.erase i, c x) - (d i + ∑ x ∈ Finset.univ.erase i, d x) := by abel
        _ = 0 := sub_eq_zero.2 heq
    rw [eq_neg_of_add_eq_zero_left h3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    abel
  have hmem_l : c i - d i ∈ W i := (W i).sub_mem (hc i) (hd i)
  have hmem_r : c i - d i ∈ ⨆ j ≠ i, W j := by
    rw [hsub]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji ((W j).sub_mem (hd j) (hc j)))
  exact sub_eq_zero.1 ((hdisj i).le_bot ⟨hmem_l, hmem_r⟩)

private lemma directSum_exists {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤) (v : V) :
    ∃ c : Fin l → V, (∀ i, c i ∈ W i) ∧ ∑ i : Fin l, c i = v := by
  have hv : v ∈ iSup W := hsup ▸ Submodule.mem_top
  rw [Submodule.mem_iSup_iff_exists_finsupp] at hv
  obtain ⟨f, hfW, hfv⟩ := hv
  refine ⟨fun i => f i, hfW, ?_⟩
  rw [← hfv]
  change ∑ i : Fin l, f i = f.sum fun _ x => x
  rw [Finsupp.sum_of_support_subset f (Finset.subset_univ _)]
  simp

private noncomputable def directSumCoord {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤) (v : V) : Fin l → V :=
  Classical.choose (directSum_exists W hsup v)

private lemma directSumCoord_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤) (v : V) (i : Fin l) :
    directSumCoord W hsup v i ∈ W i :=
  (Classical.choose_spec (directSum_exists W hsup v)).1 i

private lemma directSumCoord_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤) (v : V) :
    ∑ i : Fin l, directSumCoord W hsup v i = v :=
  (Classical.choose_spec (directSum_exists W hsup v)).2

private lemma directSumCoord_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤)
    (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j)) (a : K) (v : V) (i : Fin l) :
    directSumCoord W hsup (a • v) i = a • directSumCoord W hsup v i :=
  directSum_unique W hdisj _ _ (directSumCoord_mem W hsup (a • v))
    (fun j => (W j).smul_mem a (directSumCoord_mem W hsup v j))
    (by rw [directSumCoord_sum, ← Finset.smul_sum, directSumCoord_sum]) i

private lemma directSum_finrank_eq {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤)
    (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j))
    (hdim : ∀ i j, Module.finrank K (W i) = Module.finrank K (W j)) (hl : 1 ≤ l) :
    Module.finrank K V = l * Module.finrank K (W ⟨0, hl⟩) := by
  let e : (∀ i : Fin l, W i) ≃ₗ[K] V :=
    { toFun := fun f => ∑ i : Fin l, (f i : V)
      invFun := fun v i => ⟨directSumCoord W hsup v i, directSumCoord_mem W hsup v i⟩
      map_add' := fun f g => by simp [Finset.sum_add_distrib]
      map_smul' := fun a f => by simp [Finset.smul_sum]
      left_inv := fun f => funext fun i => Subtype.ext (directSum_unique W hdisj _ _
        (directSumCoord_mem W hsup _) (fun j => (f j).2) (directSumCoord_sum W hsup _) i)
      right_inv := fun v => directSumCoord_sum W hsup v }
  rw [← e.finrank_eq, Module.finrank_pi_fintype]
  simp_rw [hdim _ ⟨0, hl⟩, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private noncomputable def directSumSuppCount {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤) (v : V) : ℕ :=
  letI := Classical.decPred fun i : Fin l => directSumCoord W hsup v i ≠ 0
  (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v i ≠ 0).card

private lemma directSumSuppCount_eq_card {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤) (v : V)
    [DecidablePred fun i : Fin l => directSumCoord W hsup v i ≠ 0] :
    directSumSuppCount W hsup v =
      (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v i ≠ 0).card := by
  unfold directSumSuppCount
  congr 1
  ext i
  simp [Finset.mem_filter]

private lemma directSumSuppCount_smul {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤)
    (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j)) {a : K} (ha : a ≠ 0) (v : V) :
    directSumSuppCount W hsup (a • v) = directSumSuppCount W hsup v := by
  classical
  rw [directSumSuppCount_eq_card, directSumSuppCount_eq_card]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, directSumCoord_smul W hsup hdisj]
  exact ⟨fun h h0 => h (by rw [h0, smul_zero]), fun h => smul_ne_zero ha h⟩

private lemma directSumSuppCount_gammaL_perm {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤)
    (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j))
    {g : Perm V} (hg : g ∈ GammaL K V) {τ : Perm (Fin l)}
    (hτ : ∀ i, g '' ((W i : Submodule K V) : Set V) = (W (τ i) : Set V)) (v : V) :
    directSumSuppCount W hsup (g v) = directSumSuppCount W hsup v := by
  classical
  have ⟨_, hg_add, _⟩ := hg
  have hg_sum : ∀ (S : Finset (Fin l)) (f : Fin l → V), g (∑ i ∈ S, f i) = ∑ i ∈ S, g (f i) :=
    fun S f => by
      induction S using Finset.induction_on with
      | empty => exact GammaL_map_zero K V hg
      | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hg_add, ih]
  have hsum_g : ∑ j : Fin l, g (directSumCoord W hsup v (τ.symm j)) = g v := by
    rw [Equiv.sum_comp τ.symm (fun i => g (directSumCoord W hsup v i)), ← hg_sum,
      directSumCoord_sum W hsup v]
  have hcoord : ∀ j : Fin l, directSumCoord W hsup (g v) j =
      g (directSumCoord W hsup v (τ.symm j)) :=
    directSum_unique W hdisj _ _ (directSumCoord_mem W hsup (g v))
      (fun j => by
        have hmem : g (directSumCoord W hsup v (τ.symm j)) ∈ W (τ (τ.symm j)) :=
          (Set.ext_iff.1 (hτ (τ.symm j)) _).1 ⟨_, directSumCoord_mem W hsup v (τ.symm j), rfl⟩
        rwa [τ.apply_symm_apply] at hmem)
      (by rw [directSumCoord_sum, hsum_g])
  rw [directSumSuppCount_eq_card, directSumSuppCount_eq_card]
  conv_rhs => rw [← Finset.card_map τ.toEmbedding]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Equiv.coe_toEmbedding]
  constructor
  · intro hj
    refine ⟨τ.symm j, ?_, τ.apply_symm_apply j⟩
    rw [hcoord j] at hj
    exact fun h0 => hj (by rw [h0, GammaL_map_zero K V hg])
  · rintro ⟨i, hi, rfl⟩
    rw [hcoord (τ i), τ.symm_apply_apply]
    exact fun h0 => hi (g.injective (h0.trans (GammaL_map_zero K V hg).symm))

private lemma directSumSuppCount_proj_inv {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Nontrivial V] {l : ℕ} (W : Fin l → Submodule K V) (hsup : iSup W = ⊤)
    (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j))
    {G : Subgroup (Perm V)} (hG : G ≤ GammaL K V)
    {H : Subgroup (Perm (ℙ K V))} (hH_proj : (G.subgroupOf (GammaL K V)).map (projHom K V) = H)
    (hperm : ∀ g ∈ G, ∃ τ : Perm (Fin l), ∀ i, g '' ((W i : Submodule K V) : Set V) = (W (τ i) : Set V))
    (π : Perm (ℙ K V)) (hπ : π ∈ H) (P : ℙ K V) :
    directSumSuppCount W hsup (π P).rep = directSumSuppCount W hsup P.rep := by
  rw [← hH_proj] at hπ
  obtain ⟨⟨g, hg⟩, hgG, rfl⟩ := hπ
  obtain ⟨τ, hτ⟩ := hperm g hgG
  obtain ⟨c, hc⟩ := projPerm_rep_smul ⟨g, hg⟩ P
  rw [hc, directSumSuppCount_smul W hsup hdisj c.ne_zero, directSumSuppCount_gammaL_perm W hsup hdisj hg hτ]

private lemma directSum_finrank_iSup_three {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {l : ℕ} (W : Fin l → Submodule K V) (hdisj : ∀ i, Disjoint (W i) (⨆ j ≠ i, W j))
    (S : Finset (Fin l)) :
    Module.finrank K (↥(⨆ i ∈ S, W i)) = ∑ i ∈ S, Module.finrank K (W i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.iSup_insert]
    have hdisj_a : Disjoint (W a) (⨆ i ∈ S, W i) := by
      refine Disjoint.mono_right ?_ (hdisj a)
      refine iSup₂_le fun i hi => ?_
      exact le_iSup_of_le i (le_iSup_of_le (fun h => ha (h ▸ hi)) le_rfl)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ S, W i)
    rw [hdisj_a.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ih]

private lemma not_isPreprimitive_of_C2Form_hermitian {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B) (hd9 : 9 ≤ Module.finrank K V)
    {G : Subgroup (Perm V)} (hG : G ≤ GammaL K V)
    {H : Subgroup (Perm (ℙ K V))}
    (hH_proj : (G.subgroupOf (GammaL K V)).map (projHom K V) = H)
    (hH_inv : ∀ π ∈ H, ∀ P : {P : ℙ K V // B P.rep P.rep = 0}, B (π P.1).rep (π P.1).rep = 0)
    {H_S : Subgroup (Perm {P : ℙ K V // B P.rep P.rep = 0})}
    (hHS_to_H : ∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1)
    (hC2 : IsAschbacherC2Form (K := K) B G) :
    ¬ IsPreprimitive H_S {P : ℙ K V // B P.rep P.rep = 0} := by
  let S_pts := {P : ℙ K V // B P.rep P.rep = 0}
  obtain ⟨l, W, hl, hWne, hdim, hsup, hdisj, hform, hperm⟩ := hC2
  have hdim_eq := directSum_finrank_eq W hsup hdisj hdim (by omega : 1 ≤ l)
  have h_step : ∀ (u₁ u₂ : V), u₁ ≠ 0 → u₂ ≠ 0 → B u₁ u₁ = 0 → B u₂ u₂ = 0 →
      directSumSuppCount W hsup u₁ ≠ directSumSuppCount W hsup u₂ →
      ¬ IsPreprimitive H_S S_pts := by
    intro u₁ u₂ hu₁0 hu₂0 hBu₁ hBu₂ hneq
    let k := directSumSuppCount W hsup u₁
    let P₁ : S_pts := ⟨Projectivization.mk K u₁ hu₁0, by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) u₁ hu₁0
      rw [hc, hermitian_smul_left hB, hB.2.1, hBu₁, mul_zero, mul_zero]⟩
    let P₂ : S_pts := ⟨Projectivization.mk K u₂ hu₂0, by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) u₂ hu₂0
      rw [hc, hermitian_smul_left hB, hB.2.1, hBu₂, mul_zero, mul_zero]⟩
    have hk₁ : directSumSuppCount W hsup P₁.1.rep = k := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) u₁ hu₁0
      rw [show P₁.1 = Projectivization.mk K u₁ hu₁0 from rfl, hc,
        directSumSuppCount_smul W hsup hdisj c.ne_zero]
    have hk₂ : directSumSuppCount W hsup P₂.1.rep ≠ k := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) u₂ hu₂0
      rw [show P₂.1 = Projectivization.mk K u₂ hu₂0 from rfl, hc,
        directSumSuppCount_smul W hsup hdisj c.ne_zero]
      exact hneq.symm
    haveI : Nontrivial V := ⟨⟨u₁, 0, hu₁0⟩⟩
    exact not_isPreprimitive_of_preserves_S_pts hH_inv hHS_to_H
      {P : S_pts | directSumSuppCount W hsup P.1.rep = k} ⟨P₁, hk₁⟩ ⟨P₂, hk₂⟩
      fun π hπ x hx => by
        change directSumSuppCount W hsup (π x.1).rep = k
        rw [directSumSuppCount_proj_inv W hsup hdisj hG hH_proj hperm π hπ x.1]
        exact hx
  rcases hform with horth | ⟨hl2, hiso⟩
  · by_cases hex1 : ∃ i₀ : Fin l, ∃ u₀ ∈ W i₀, u₀ ≠ 0 ∧ B u₀ u₀ = 0
    · obtain ⟨i₀, u₀, hu₀W, hu₀0, hBu₀⟩ := hex1
      obtain ⟨y, hy⟩ : ∃ y : V, B u₀ y ≠ 0 := by
        by_contra h; push Not at h; exact hu₀0 (hB.2.2.2 u₀ h)
      let y₀ : V := (B u₀ y)⁻¹ • directSumCoord W hsup y i₀
      have hBy : B u₀ (directSumCoord W hsup y i₀) = B u₀ y := by
        have hsum_y : ∑ j : Fin l, B u₀ (directSumCoord W hsup y j) = B u₀ y := by
          have hlin : ∀ (S : Finset (Fin l)) (f : Fin l → V),
              B u₀ (∑ j ∈ S, f j) = ∑ j ∈ S, B u₀ (f j) := fun S f => by
            induction S using Finset.induction_on with
            | empty => exact hermitian_zero_right hB u₀
            | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]
          rw [← hlin, directSumCoord_sum]
        rw [← hsum_y, Finset.sum_eq_single i₀]
        · intro j _ hji
          exact horth i₀ j hji.symm u₀ hu₀W _ (directSumCoord_mem W hsup y j)
        · intro hi; exact absurd (Finset.mem_univ i₀) hi
      have hy₀_mem : y₀ ∈ W i₀ := (W i₀).smul_mem _ (directSumCoord_mem W hsup y i₀)
      have hBu₀y₀ : B u₀ y₀ = 1 := by
        rw [hB.2.1, hBy, inv_mul_cancel₀ hy]
      have hy₀u₀ : B y₀ u₀ = 1 := by rw [hB.2.2.1, hBu₀y₀, map_one]
      let i₁ : Fin l := if i₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by
        dsimp only [i₁]; split_ifs with h <;> simp [Fin.ext_iff, h]
      obtain ⟨v₁, hv₁W, hv₁0⟩ := (Submodule.ne_bot_iff _).1 (hWne i₁)
      have hfix : σ (-B y₀ y₀ - B v₁ v₁) = -B y₀ y₀ - B v₁ v₁ := by
        rw [map_sub, map_neg, hermitian_self_fixed hB y₀, hermitian_self_fixed hB v₁]
      obtain ⟨c, hc⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 _ hfix
      let w₀ : V := c • u₀ + y₀
      have hw₀W : w₀ ∈ W i₀ := (W i₀).add_mem ((W i₀).smul_mem c hu₀W) hy₀_mem
      have hw₀0 : w₀ ≠ 0 := fun h0 => by
        have h := congrArg (fun z => B u₀ z) h0
        rw [hermitian_zero_right hB, hB.1, hB.2.1, hBu₀, mul_zero, zero_add, hBu₀y₀] at h
        exact one_ne_zero h
      have hBw₀v₁ : B w₀ v₁ = 0 := horth i₀ i₁ hi₀₁ w₀ hw₀W v₁ hv₁W
      have hBv₁w₀ : B v₁ w₀ = 0 := horth i₁ i₀ hi₀₁.symm v₁ hv₁W w₀ hw₀W
      have hBw₀_self : B w₀ w₀ = -B v₁ v₁ := by
        simp only [w₀, hB.1, hermitian_add_left hB, hB.2.1, hermitian_smul_left hB, hBu₀,
          hBu₀y₀, hy₀u₀, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add]
        calc c + (σ c + B y₀ y₀) = (c + σ c) + B y₀ y₀ := by ring
          _ = (-B y₀ y₀ - B v₁ v₁) + B y₀ y₀ := by rw [hc]
          _ = -B v₁ v₁ := by ring
      have hB_sum : B (w₀ + v₁) (w₀ + v₁) = 0 := by
        have h1 := hB.1 (w₀ + v₁) w₀ v₁
        have h2 := hermitian_add_left hB w₀ v₁ w₀
        have h3 := hermitian_add_left hB w₀ v₁ v₁
        rw [h1, h2, h3, hBw₀v₁, hBv₁w₀, hBw₀_self, add_zero, zero_add, neg_add_cancel]
      have hwv_ne : w₀ + v₁ ≠ 0 := fun h0 => by
        have heq := directSum_unique W hdisj (fun i => if i = i₀ then w₀ else if i = i₁ then v₁ else 0)
          (fun _ => 0) (fun i => by split_ifs <;> simp [*]) (fun _ => Submodule.zero_mem _)
          (by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
              Finset.sum_eq_single i₁]
            · simp [hi₀₁, hi₀₁.symm, h0]
            · intro j hj1 hj_ne
              have hj₀ : j ≠ i₀ := Finset.ne_of_mem_erase hj1
              simp [hj₀, hj_ne]
            · intro hi1; exact absurd (Finset.mem_erase.2 ⟨hi₀₁.symm, Finset.mem_univ _⟩) hi1) i₀
        simp at heq
        exact hw₀0 heq
      have hsupp1 : directSumSuppCount W hsup u₀ = 1 := by
        have hcoord : ∀ j, directSumCoord W hsup u₀ j = if j = i₀ then u₀ else 0 :=
          directSum_unique W hdisj _ _ (directSumCoord_mem W hsup u₀)
            (fun j => by split_ifs with hj <;> simp [hj, hu₀W])
            (by rw [directSumCoord_sum]; simp)
        classical
        have hfilt : (Finset.univ.filter fun j : Fin l => directSumCoord W hsup u₀ j ≠ 0) = {i₀} := by
          ext j; simp [hcoord j, hu₀0]
        rw [directSumSuppCount_eq_card, hfilt, Finset.card_singleton]
      have hsupp2 : directSumSuppCount W hsup (w₀ + v₁) = 2 := by
        have hcoord : ∀ j, directSumCoord W hsup (w₀ + v₁) j =
            if j = i₀ then w₀ else if j = i₁ then v₁ else 0 :=
          directSum_unique W hdisj _ _ (directSumCoord_mem W hsup (w₀ + v₁))
            (fun j => by
              by_cases h0 : j = i₀
              · simp [h0, hw₀W]
              · by_cases h1 : j = i₁ <;> simp [h0, h1, hi₀₁.symm, hv₁W])
            (by
              rw [directSumCoord_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
                Finset.sum_eq_single i₁]
              · simp [hi₀₁, hi₀₁.symm]
              · intro j hj1 hj_ne
                have hj₀ : j ≠ i₀ := Finset.ne_of_mem_erase hj1
                simp [hj₀, hj_ne]
              · intro hi1; exact absurd (Finset.mem_erase.2 ⟨hi₀₁.symm, Finset.mem_univ _⟩) hi1)
        classical
        have hfilt : (Finset.univ.filter fun j : Fin l =>
            directSumCoord W hsup (w₀ + v₁) j ≠ 0) = {i₀, i₁} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hcoord j]
          constructor
          · intro hne
            by_cases h0 : j = i₀
            · exact Or.inl h0
            · by_cases h1 : j = i₁
              · exact Or.inr h1
              · simp [h0, h1] at hne
          · rintro (rfl | rfl)
            · simp [hw₀0]
            · simp [hi₀₁.symm, hv₁0]
        rw [directSumSuppCount_eq_card, hfilt, Finset.card_pair hi₀₁]
      exact h_step u₀ (w₀ + v₁) hu₀0 hwv_ne hBu₀ hB_sum (by omega)
    · have hdimW0 : Module.finrank K (W ⟨0, by omega⟩) ≤ 1 := by
        by_contra h2
        exact hex1 ⟨⟨0, by omega⟩, exists_ne_zero_hermitian_mem_sub hσ hne hB (W ⟨0, by omega⟩) (by omega)⟩
      have hl6 : 6 ≤ l := by
        have hle1 : Module.finrank K V ≤ l := by
          rw [hdim_eq]
          calc l * Module.finrank K (W ⟨0, by omega⟩) ≤ l * 1 := Nat.mul_le_mul_left l hdimW0
            _ = l := mul_one l
        omega
      let S_a : Finset (Fin l) := {⟨0, by omega⟩, ⟨1, by omega⟩}
      let S_b : Finset (Fin l) := {⟨2, by omega⟩, ⟨3, by omega⟩}
      have ha_card : S_a.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
      have hb_card : S_b.card = 2 := Finset.card_pair (by simp [Fin.ext_iff])
      let U_a : Submodule K V := ⨆ i ∈ S_a, W i
      let U_b : Submodule K V := ⨆ i ∈ S_b, W i
      have hdim_a : 2 ≤ Module.finrank K U_a := by
        rw [directSum_finrank_iSup_three W hdisj S_a]
        have hne1 : ∀ i, 1 ≤ Module.finrank K (W i) := fun i =>
          Submodule.one_le_finrank_iff.2 (hWne i)
        calc 2 = ∑ _ ∈ S_a, 1 := by rw [Finset.sum_const, ha_card]; simp
          _ ≤ ∑ i ∈ S_a, Module.finrank K (W i) := Finset.sum_le_sum fun i _ => hne1 i
      have hdim_b : 2 ≤ Module.finrank K U_b := by
        rw [directSum_finrank_iSup_three W hdisj S_b]
        have hne1 : ∀ i, 1 ≤ Module.finrank K (W i) := fun i =>
          Submodule.one_le_finrank_iff.2 (hWne i)
        calc 2 = ∑ _ ∈ S_b, 1 := by rw [Finset.sum_const, hb_card]; simp
          _ ≤ ∑ i ∈ S_b, Module.finrank K (W i) := Finset.sum_le_sum fun i _ => hne1 i
      obtain ⟨u, huU, hu0, hBu⟩ := exists_ne_zero_hermitian_mem_sub hσ hne hB U_a hdim_a
      obtain ⟨v, hvU, hv0, hBv⟩ := exists_ne_zero_hermitian_mem_sub hσ hne hB U_b hdim_b
      have hdisj_ab : Disjoint S_a S_b := by
        rw [Finset.disjoint_left]; intro x hxa hxb
        simp only [S_a, S_b, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hxa hxb
        omega
      have hcoord_zero_of_not : ∀ (x : V) (S : Finset (Fin l)),
          x ∈ (⨆ i ∈ S, W i) → ∀ i ∉ S, directSumCoord W hsup x i = 0 := by
        intro x S hxS
        rw [Submodule.mem_iSup_iff_exists_finsupp] at hxS
        obtain ⟨f, hfW, hfx⟩ := hxS
        have hcW : ∀ i, f i ∈ W i := fun i => by
          by_cases hi : i ∈ S
          · have h := hfW i
            simpa [hi] using h
          · have h := hfW i
            have hbot : (⨆ _ : i ∈ S, W i) = ⊥ := by simp [hi]
            rw [hbot] at h
            rw [h]; exact (W i).zero_mem
        have hcsum : ∑ i : Fin l, f i = x := by
          rw [← hfx]
          change ∑ i : Fin l, f i = f.sum fun _ z => z
          rw [Finsupp.sum_of_support_subset f (Finset.subset_univ _)]
          simp
        intro i hi
        rw [directSum_unique W hdisj (directSumCoord W hsup x) (fun j => f j)
          (directSumCoord_mem W hsup x) hcW (by rw [directSumCoord_sum, hcsum]) i]
        have h := hfW i
        have hbot : (⨆ _ : i ∈ S, W i) = ⊥ := by simp [hi]
        rwa [hbot] at h
      have hcoord_add : ∀ x y i, directSumCoord W hsup (x + y) i =
          directSumCoord W hsup x i + directSumCoord W hsup y i := fun x y i =>
        directSum_unique W hdisj _ _ (directSumCoord_mem W hsup _)
          (fun j => (W j).add_mem (directSumCoord_mem W hsup x j) (directSumCoord_mem W hsup y j))
          (by rw [directSumCoord_sum, Finset.sum_add_distrib, directSumCoord_sum, directSumCoord_sum]) i
      have hsupp_uv : directSumSuppCount W hsup (u + v) =
          directSumSuppCount W hsup u + directSumSuppCount W hsup v := by
        classical
        have hdisj_f : Disjoint (Finset.univ.filter fun i : Fin l => directSumCoord W hsup u i ≠ 0)
            (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v i ≠ 0) := by
          rw [Finset.disjoint_left]
          intro i hiu hiv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hiu hiv
          have hi_a : i ∈ S_a := by
            by_contra hna; exact hiu (hcoord_zero_of_not u S_a huU i hna)
          have hi_b : i ∈ S_b := by
            by_contra hnb; exact hiv (hcoord_zero_of_not v S_b hvU i hnb)
          exact Finset.disjoint_left.1 hdisj_ab hi_a hi_b
        have hunion : (Finset.univ.filter fun i : Fin l => directSumCoord W hsup (u + v) i ≠ 0) =
            (Finset.univ.filter fun i : Fin l => directSumCoord W hsup u i ≠ 0) ∪
            (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v i ≠ 0) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcoord_add]
          constructor
          · intro hne
            by_cases hu0' : directSumCoord W hsup u i = 0
            · exact Or.inr fun hv0' => hne (by rw [hu0', hv0', add_zero])
            · exact Or.inl hu0'
          · rintro (hu0' | hv0')
            · have hvb : directSumCoord W hsup v i = 0 := by
                apply hcoord_zero_of_not v S_b hvU i
                intro hib
                have hia : i ∉ S_a := Finset.disjoint_right.1 hdisj_ab hib
                exact hu0' (hcoord_zero_of_not u S_a huU i hia)
              rw [hvb, add_zero]; exact hu0'
            · have hua : directSumCoord W hsup u i = 0 := by
                apply hcoord_zero_of_not u S_a huU i
                intro hia
                have hib : i ∉ S_b := Finset.disjoint_left.1 hdisj_ab hia
                exact hv0' (hcoord_zero_of_not v S_b hvU i hib)
              rw [hua, zero_add]; exact hv0'
        rw [directSumSuppCount_eq_card, directSumSuppCount_eq_card, directSumSuppCount_eq_card,
          hunion, Finset.card_union_of_disjoint hdisj_f]
      have hsupp_v_pos : 1 ≤ directSumSuppCount W hsup v := by
        classical
        rw [directSumSuppCount_eq_card, Finset.one_le_card]
        by_contra h
        simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
          Finset.mem_univ, not_not, true_implies] at h
        exact hv0 (by rw [← directSumCoord_sum W hsup v]; simp [h])
      have hBuv : B u v = 0 := by
        have hlin_r : ∀ (x : V) (S : Finset (Fin l)) (f : Fin l → V),
            B x (∑ j ∈ S, f j) = ∑ j ∈ S, B x (f j) := fun x S f => by
          induction S using Finset.induction_on with
          | empty => exact hermitian_zero_right hB x
          | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hB.1, ih]
        have hlin_l : ∀ (S : Finset (Fin l)) (f : Fin l → V) (z : V),
            B (∑ i ∈ S, f i) z = ∑ i ∈ S, B (f i) z := fun S f z => by
          induction S using Finset.induction_on with
          | empty => exact hermitian_zero_left hB z
          | @insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hermitian_add_left hB, ih]
        rw [← directSumCoord_sum W hsup u, ← directSumCoord_sum W hsup v, hlin_l]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [hlin_r]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hij : i = j
        · subst hij
          by_cases hia : i ∈ S_a
          · have hjb : i ∉ S_b := Finset.disjoint_left.1 hdisj_ab hia
            rw [hcoord_zero_of_not v S_b hvU i hjb, hermitian_zero_right hB]
          · rw [hcoord_zero_of_not u S_a huU i hia, hermitian_zero_left hB]
        · exact horth i j hij _ (directSumCoord_mem W hsup u i) _ (directSumCoord_mem W hsup v j)
      have hBvu : B v u = 0 := by rw [hB.2.2.1, hBuv, map_zero]
      have hB_sum : B (u + v) (u + v) = 0 := by
        have h1 := hB.1 (u + v) u v
        have h2 := hermitian_add_left hB u v u
        have h3 := hermitian_add_left hB u v v
        rw [h1, h2, h3, hBu, hBv, hBuv, hBvu]; ring
      have huv0 : u + v ≠ 0 := fun h0 => by
        have h1 := directSum_unique W hdisj (fun i => directSumCoord W hsup u i + directSumCoord W hsup v i)
          (fun _ => 0) (fun i => (W i).add_mem (directSumCoord_mem W hsup u i) (directSumCoord_mem W hsup v i))
          (fun _ => Submodule.zero_mem _)
          (by rw [Finset.sum_add_distrib, directSumCoord_sum, directSumCoord_sum, h0, Finset.sum_const_zero])
        classical
        rw [directSumSuppCount_eq_card] at hsupp_v_pos
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v i ≠ 0).card)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        have hib : i₀ ∈ S_b := by
          by_contra hnb; exact hi₀ (hcoord_zero_of_not v S_b hvU i₀ hnb)
        have hua : directSumCoord W hsup u i₀ = 0 :=
          hcoord_zero_of_not u S_a huU i₀ (Finset.disjoint_right.1 hdisj_ab hib)
        have h0i := h1 i₀
        rw [hua, zero_add] at h0i
        exact hi₀ h0i
      exact h_step u (u + v) hu0 huv0 hBu hB_sum (by omega)
  · subst hl2
    let i₀ : Fin 2 := ⟨0, by omega⟩
    let i₁ : Fin 2 := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hdim_eq2 : Module.finrank K V = 2 * Module.finrank K (W i₀) := by
      have h := directSum_finrank_eq W hsup hdisj hdim (by omega : 1 ≤ 2)
      rwa [show (⟨0, by omega⟩ : Fin 2) = i₀ from rfl] at h
    have hdim1 : 5 ≤ Module.finrank K (W i₁) := by
      have h := hdim i₀ i₁
      omega
    obtain ⟨u₀, hu₀W, hu₀0⟩ := (Submodule.ne_bot_iff _).1 (hWne i₀)
    let φ : W i₁ →ₗ[K] K :=
      { toFun := fun v => B u₀ v.1
        map_add' := fun a b => hB.1 u₀ a.1 b.1
        map_smul' := fun c a => by
          simp only [SetLike.val_smul, hB.2.1, RingHom.id_apply, smul_eq_mul] }
    have hker_ne_bot : LinearMap.ker φ ≠ ⊥ := fun hbot => by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank K (LinearMap.range φ) ≤ 1 := by
        calc Module.finrank K (LinearMap.range φ) ≤ Module.finrank K K := Submodule.finrank_le _
          _ = 1 := Module.finrank_self K
      rw [hbot, finrank_bot, add_zero] at hrk
      omega
    obtain ⟨⟨v₁, hv₁W⟩, hv₁ker, hv₁0'⟩ := (Submodule.ne_bot_iff _).1 hker_ne_bot
    have hv₁0 : v₁ ≠ 0 := fun h => hv₁0' (Subtype.ext h)
    have hBu₀v₁ : B u₀ v₁ = 0 := hv₁ker
    have hBv₁u₀ : B v₁ u₀ = 0 := by rw [hB.2.2.1, hBu₀v₁, map_zero]
    have hBu₀ : B u₀ u₀ = 0 := hiso i₀ u₀ hu₀W u₀ hu₀W
    have hBv₁ : B v₁ v₁ = 0 := hiso i₁ v₁ hv₁W v₁ hv₁W
    have hB_sum : B (u₀ + v₁) (u₀ + v₁) = 0 := by
      have h1 := hB.1 (u₀ + v₁) u₀ v₁
      have h2 := hermitian_add_left hB u₀ v₁ u₀
      have h3 := hermitian_add_left hB u₀ v₁ v₁
      rw [h1, h2, h3, hBu₀, hBv₁, hBu₀v₁, hBv₁u₀]; ring
    have huv0 : u₀ + v₁ ≠ 0 := fun h0 => by
      have heq := directSum_unique W hdisj (fun i => if i = i₀ then u₀ else v₁)
        (fun _ => 0)
        (fun i => by
          fin_cases i
          · simpa [i₀] using hu₀W
          · simpa [i₀, i₁] using hv₁W)
        (fun _ => Submodule.zero_mem _)
        (by rw [Fin.sum_univ_two]; simp [i₀, i₁, h0]) i₀
      simp [i₀] at heq
      exact hu₀0 heq
    have hsupp1 : directSumSuppCount W hsup u₀ = 1 := by
      have hcoord : ∀ j, directSumCoord W hsup u₀ j = if j = i₀ then u₀ else 0 :=
        directSum_unique W hdisj _ _ (directSumCoord_mem W hsup u₀)
          (fun j => by split_ifs with hj <;> simp [hj, hu₀W])
          (by rw [directSumCoord_sum]; simp)
      classical
      have hfilt : (Finset.univ.filter fun j : Fin 2 => directSumCoord W hsup u₀ j ≠ 0) = {i₀} := by
        ext j; simp [hcoord j, hu₀0]
      rw [directSumSuppCount_eq_card, hfilt, Finset.card_singleton]
    have hsupp2 : directSumSuppCount W hsup (u₀ + v₁) = 2 := by
      have hcoord : ∀ j, directSumCoord W hsup (u₀ + v₁) j = if j = i₀ then u₀ else v₁ :=
        directSum_unique W hdisj _ _ (directSumCoord_mem W hsup (u₀ + v₁))
          (fun j => by
            fin_cases j
            · simpa [i₀] using hu₀W
            · simpa [i₀, i₁] using hv₁W)
          (by rw [directSumCoord_sum, Fin.sum_univ_two]; simp [i₀, i₁, Fin.ext_iff])
      classical
      have hfilt : (Finset.univ.filter fun j : Fin 2 => directSumCoord W hsup (u₀ + v₁) j ≠ 0) =
          Finset.univ := by
        ext j; fin_cases j <;> simp [hcoord, hu₀0, hv₁0, i₀]
      rw [directSumSuppCount_eq_card, hfilt, Finset.card_fin]
    exact h_step u₀ (u₀ + v₁) hu₀0 huv0 hBu₀ hB_sum (by omega)

private lemma exists_ne_zero_quadratic_mem_sub_of_all_polar_zero {K V : Type*}
    [Field K] [Fintype K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (U : Submodule K V) (h2 : 2 ≤ Module.finrank K U)
    (hpol : ∀ u ∈ U, ∀ v ∈ U, QuadraticMap.polarBilin Q u v = 0) :
    ∃ v ∈ U, v ≠ 0 ∧ Q v = 0 := by
  classical
  by_cases hp2 : (2 : K) = 0
  · have hadd : ∀ u v : U, Q (u.1 + v.1) = Q u.1 + Q v.1 := fun u v => by
      rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply,
        hpol u.1 u.2 v.1 v.2, add_zero]
    have hmul_sq : ∀ (c : K) (u : U), Q (c • u.1) = c ^ 2 * Q u.1 := fun c u => by
      rw [QuadraticMap.map_smul Q c u.1, smul_eq_mul, sq]
    let fFrob : K →+* K :=
      { toFun := fun c => c ^ 2
        map_one' := one_pow 2
        map_mul' := fun x y => mul_pow x y 2
        map_zero' := zero_pow (by decide)
        map_add' := fun x y => by
          calc (x + y) ^ 2 = x ^ 2 + (2 : K) * x * y + y ^ 2 := by ring
            _ = x ^ 2 + y ^ 2 := by rw [hp2, zero_mul, zero_mul, add_zero] }
    have hbij : Function.Bijective fFrob := (Finite.injective_iff_bijective).1 fFrob.injective
    let eFrob : K ≃+* K := RingEquiv.ofBijective fFrob hbij
    have heFrob : ∀ c : K, eFrob c = c ^ 2 := fun _ => rfl
    let φ : U →ₗ[K] K :=
      { toFun := fun u => eFrob.symm (Q u.1)
        map_add' := fun u v => by simp [hadd u v, map_add]
        map_smul' := fun c u => by
          simp only [SetLike.val_smul, hmul_sq c u, RingEquiv.map_mul, ← heFrob c,
            RingEquiv.symm_apply_apply, RingHom.id_apply, smul_eq_mul] }
    have hker : LinearMap.ker φ ≠ ⊥ := fun hbot => by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank K (LinearMap.range φ) ≤ 1 := by
        calc Module.finrank K (LinearMap.range φ) ≤ Module.finrank K K := Submodule.finrank_le _
          _ = 1 := Module.finrank_self K
      rw [hbot, finrank_bot, add_zero] at hrk
      omega
    obtain ⟨⟨v, hvU⟩, hvker, hv0⟩ := (Submodule.ne_bot_iff _).1 hker
    refine ⟨v, hvU, fun h => hv0 (Subtype.ext h), ?_⟩
    have h1 : eFrob.symm (Q v) = 0 := hvker
    simpa [RingEquiv.apply_symm_apply] using congrArg eFrob h1
  · have hUne : U ≠ ⊥ := fun hbot => by rw [hbot, finrank_bot] at h2; omega
    obtain ⟨u, huU, hu0⟩ := (Submodule.ne_bot_iff _).1 hUne
    refine ⟨u, huU, hu0, ?_⟩
    have h2u : (2 : K) * Q u = 0 := by
      have hp := hpol u huU u huU
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self] at hp
      simpa [smul_eq_mul] using hp
    exact (mul_eq_zero.1 h2u).resolve_left hp2

private lemma not_isPreprimitive_of_C2Form_quadratic {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)]
    (hdim9 : 9 ≤ d) (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (hinvS : ∀ π ∈ H, ∀ P : {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0},
      Q (π P.1).rep = 0)
    {H_S : Subgroup (Perm {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hC2 : IsAschbacherC2Form (K := GaloisField p e) (fun x y => QuadraticMap.polarBilin Q x y)
      ((H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
        (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype)) :
    ¬ IsPreprimitive H_S {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let S_pts := {P : ℙ K V // Q P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨l, W, hl2, hWne, hdim, hsup, hdisj, hform, hperm⟩ := hC2
  have hG₀_sub : G₀ ≤ GammaL K V := by rintro g ⟨⟨g, hg⟩, -, rfl⟩; exact hg
  have hd_eq : l * Module.finrank K (W ⟨0, by omega⟩) = d := by
    have hsum := directSum_finrank_eq W hsup hdisj hdim (by omega : 1 ≤ l)
    rw [Module.finrank_fin_fun] at hsum
    exact hsum.symm
  have h_step : ∀ (v₁ v₂ : V), v₁ ≠ 0 → v₂ ≠ 0 → Q v₁ = 0 → Q v₂ = 0 →
      directSumSuppCount W hsup v₁ ≠ directSumSuppCount W hsup v₂ →
      ¬ IsPreprimitive H_S S_pts := by
    intro v₁ v₂ hv₁0 hv₂0 hQv₁ hQv₂ hne_supp
    let s := directSumSuppCount W hsup v₁
    let P_s : Set S_pts := {P : S_pts | directSumSuppCount W hsup P.1.rep = s}
    have hP_s_inv : ∀ πs ∈ H_S, ∀ P ∈ P_s, πs P ∈ P_s := by
      intro πs hπs P hP
      obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
      have hrep_eq : (πs P).1.rep = (π P.1).rep := by rw [hπ_eq P]
      change directSumSuppCount W hsup (πs P).1.rep = s
      rw [hrep_eq]
      have hG₀_perm : ∀ g ∈ G₀, ∃ τ : Perm (Fin l), ∀ i,
          g '' ((W i : Submodule K V) : Set V) = (W (τ i) : Set V) := hperm
      have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
        obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hx)
        rw [@PGammaL_eq_range K V _ _ _]
        exact ⟨g, rfl⟩
      have hG_lift_proj : (G₀.subgroupOf (GammaL K V)).map (projHom K V) = H := by
        have := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH_le_PG
        exact this.2
      rw [directSumSuppCount_proj_inv W hsup hdisj hG₀_sub hG_lift_proj hG₀_perm π hπH P.1]
      exact hP
    have hQv₁' : Q (Projectivization.mk K v₁ hv₁0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v₁ hv₁0
      rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQv₁, mul_zero]
    have hQv₂' : Q (Projectivization.mk K v₂ hv₂0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v₂ hv₂0
      rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQv₂, mul_zero]
    have h1_mem : (⟨Projectivization.mk K v₁ hv₁0, hQv₁'⟩ : S_pts) ∈ P_s := by
      change directSumSuppCount W hsup (Projectivization.mk K v₁ hv₁0).rep = s
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v₁ hv₁0
      rw [hc, directSumSuppCount_smul W hsup hdisj c.ne_zero v₁]
    have h2_nmem : (⟨Projectivization.mk K v₂ hv₂0, hQv₂'⟩ : S_pts) ∉ P_s := by
      change directSumSuppCount W hsup (Projectivization.mk K v₂ hv₂0).rep ≠ s
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v₂ hv₂0
      rw [hc, directSumSuppCount_smul W hsup hdisj c.ne_zero v₂]
      exact hne_supp.symm
    exact not_isPreprimitive_of_preserves_subset P_s ⟨_, h1_mem⟩ ⟨_, h2_nmem⟩ hP_s_inv
  rcases hform with horth | ⟨hl2_eq, hiso⟩
  · by_cases hdim3 : 3 ≤ Module.finrank K (W ⟨0, by omega⟩)
    · have hdim1 : 3 ≤ Module.finrank K (W ⟨1, by omega⟩) := by
        rw [hdim ⟨1, by omega⟩ ⟨0, by omega⟩]; exact hdim3
      obtain ⟨u₀, hu₀W, hu₀0, hQu₀⟩ := exists_ne_zero_quadratic_mem_sub Q (W ⟨0, by omega⟩) hdim3
      obtain ⟨v₁, hv₁W, hv₁0, hQv₁⟩ := exists_ne_zero_quadratic_mem_sub Q (W ⟨1, by omega⟩) hdim1
      let i₀ : Fin l := ⟨0, by omega⟩
      let i₁ : Fin l := ⟨1, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hBu₀v₁ : QuadraticMap.polarBilin Q u₀ v₁ = 0 := horth i₀ i₁ hi₀₁ u₀ hu₀W v₁ hv₁W
      have hQsum : Q (u₀ + v₁) = 0 := by
        rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, hQu₀, hQv₁, hBu₀v₁,
          add_zero, add_zero]
      have huv0 : u₀ + v₁ ≠ 0 := fun h0 => by
        have heq := directSum_unique W hdisj (fun i => if i = i₀ then u₀ else if i = i₁ then v₁ else 0)
          (fun _ => 0) (fun i => by
            by_cases h0' : i = i₀
            · simp [h0', i₀, hu₀W]
            · by_cases h1' : i = i₁
              · simp [h0', h1', i₁, hi₀₁.symm, hv₁W]
              · simp [h0', h1']) (fun _ => Submodule.zero_mem _)
          (by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
              Finset.sum_eq_single i₁]
            · simp [hi₀₁, hi₀₁.symm, h0]
            · intro j hj1 hj_ne
              have hj₀ : j ≠ i₀ := Finset.ne_of_mem_erase hj1
              simp [hj₀, hj_ne]
            · intro hi1; exact absurd (Finset.mem_erase.2 ⟨hi₀₁.symm, Finset.mem_univ _⟩) hi1) i₀
        simp [i₀] at heq
        exact hu₀0 heq
      have hsupp1 : directSumSuppCount W hsup u₀ = 1 := by
        have hcoord : ∀ j, directSumCoord W hsup u₀ j = if j = i₀ then u₀ else 0 :=
          directSum_unique W hdisj _ _ (directSumCoord_mem W hsup u₀)
            (fun j => by
              by_cases hj : j = i₀
              · simp [hj, i₀, hu₀W]
              · simp [hj])
            (by rw [directSumCoord_sum]; simp)
        classical
        have hfilt : (Finset.univ.filter fun j : Fin l => directSumCoord W hsup u₀ j ≠ 0) = {i₀} := by
          ext j; simp [hcoord j, hu₀0]
        rw [directSumSuppCount_eq_card, hfilt, Finset.card_singleton]
      have hsupp2 : directSumSuppCount W hsup (u₀ + v₁) = 2 := by
        have hcoord : ∀ j, directSumCoord W hsup (u₀ + v₁) j =
            if j = i₀ then u₀ else if j = i₁ then v₁ else 0 :=
          directSum_unique W hdisj _ _ (directSumCoord_mem W hsup (u₀ + v₁))
            (fun j => by
              by_cases hj0 : j = i₀
              · simp [hj0, i₀, hu₀W]
              · by_cases hj1 : j = i₁
                · simp [hj0, hj1, i₁, hi₀₁.symm, hv₁W]
                · simp [hj0, hj1])
            (by
              rw [directSumCoord_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
                Finset.sum_eq_single i₁]
              · simp [hi₀₁, hi₀₁.symm]
              · intro j hj1 hj_ne
                have hj₀ : j ≠ i₀ := Finset.ne_of_mem_erase hj1
                simp [hj₀, hj_ne]
              · intro hi1; exact absurd (Finset.mem_erase.2 ⟨hi₀₁.symm, Finset.mem_univ _⟩) hi1)
        classical
        have hfilt : (Finset.univ.filter fun j : Fin l => directSumCoord W hsup (u₀ + v₁) j ≠ 0) =
            {i₀, i₁} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, hcoord j]
          by_cases hj0 : j = i₀
          · simp [hj0, hu₀0]
          · by_cases hj1 : j = i₁
            · simp [hj0, hj1, hv₁0, hi₀₁.symm]
            · simp [hj0, hj1]
        rw [directSumSuppCount_eq_card, hfilt, Finset.card_pair hi₀₁]
      exact h_step u₀ (u₀ + v₁) hu₀0 huv0 hQu₀ hQsum (by omega)
    · have hk_le2 : Module.finrank K (W ⟨0, by omega⟩) ≤ 2 := by omega
      have hl5 : 5 ≤ l := by nlinarith
      let i₀ : Fin l := ⟨0, by omega⟩
      let i₁ : Fin l := ⟨1, by omega⟩
      let i₂ : Fin l := ⟨2, by omega⟩
      have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
      have hi₀₂ : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
      have hi₁₂ : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
      let S_a : Finset (Fin l) := {i₀, i₁, i₂}
      let U₁ : Submodule K V := ⨆ i ∈ S_a, W i
      have hU₁_dim : 3 ≤ Module.finrank K U₁ := by
        have h := directSum_finrank_iSup_three W hdisj S_a
        have hk0 : 0 < Module.finrank K (W i₀) :=
          Nat.pos_of_ne_zero fun hz => hWne i₀ (Submodule.finrank_eq_zero.1 hz)
        have hk1 : 0 < Module.finrank K (W i₁) :=
          Nat.pos_of_ne_zero fun hz => hWne i₁ (Submodule.finrank_eq_zero.1 hz)
        have hk2 : 0 < Module.finrank K (W i₂) :=
          Nat.pos_of_ne_zero fun hz => hWne i₂ (Submodule.finrank_eq_zero.1 hz)
        have hsum : ∑ i ∈ S_a, Module.finrank K (W i) =
            Module.finrank K (W i₀) + Module.finrank K (W i₁) + Module.finrank K (W i₂) := by
          dsimp [S_a]
          rw [Finset.sum_insert (by simp [hi₀₁, hi₀₂]), Finset.sum_pair hi₁₂]
          omega
        change Module.finrank K U₁ = ∑ i ∈ S_a, Module.finrank K (W i) at h
        omega
      obtain ⟨v₁, hv₁U, hv₁0, hQv₁⟩ := exists_ne_zero_quadratic_mem_sub Q U₁ hU₁_dim
      let S_b : Finset (Fin l) := Finset.univ \ S_a
      have hSa_card : S_a.card = 3 := by
        dsimp [S_a]
        rw [Finset.card_insert_of_notMem (by simp [hi₀₁, hi₀₂]), Finset.card_pair hi₁₂]
      have hSb_card : S_b.card = l - 3 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin, hSa_card]
      let U₂ : Submodule K V := ⨆ j ∈ S_b, W j
      have hU₂_dim : 3 ≤ Module.finrank K U₂ := by
        have hk_pos : 1 ≤ Module.finrank K (W ⟨0, by omega⟩) :=
          Nat.pos_of_ne_zero fun hz => hWne ⟨0, by omega⟩ (Submodule.finrank_eq_zero.1 hz)
        have hdim_Sb : S_b.card * Module.finrank K (W ⟨0, by omega⟩) ≤ Module.finrank K U₂ := by
          have h1 := directSum_finrank_iSup_three W hdisj S_b
          rw [Finset.sum_congr rfl fun j _ => hdim j ⟨0, by omega⟩, Finset.sum_const,
            smul_eq_mul] at h1
          exact h1.ge
        have hsb_mul : 3 ≤ S_b.card * Module.finrank K (W ⟨0, by omega⟩) := by
          rw [hSb_card]
          rcases Nat.eq_or_lt_of_le hk_pos with hk1 | hk2
          · rw [← hk1, mul_one] at hd_eq ⊢; omega
          · have : 2 ≤ l - 3 := by omega
            nlinarith
        exact hsb_mul.trans hdim_Sb
      obtain ⟨v₂, hv₂U, hv₂0, hQv₂⟩ := exists_ne_zero_quadratic_mem_sub Q U₂ hU₂_dim
      have hdisj_ab : Disjoint S_a S_b :=
        Finset.disjoint_left.2 fun _ hx hx' => (Finset.mem_sdiff.1 hx').2 hx
      have hcoord_zero_of_not : ∀ (u : V) (S : Finset (Fin l)),
          u ∈ (⨆ i ∈ S, W i) → ∀ i ∉ S, directSumCoord W hsup u i = 0 := by
        intro u S huS i hiS
        have hc_split : directSumCoord W hsup u i +
            (∑ j ∈ Finset.univ.erase i, directSumCoord W hsup u j) = u := by
          rw [Finset.add_sum_erase Finset.univ (directSumCoord W hsup u) (Finset.mem_univ i),
            directSumCoord_sum]
        have hrem_in : (∑ j ∈ Finset.univ.erase i, directSumCoord W hsup u j) ∈ (⨆ j ≠ i, W j) :=
          Submodule.sum_mem _ fun j hj =>
            Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.ne_of_mem_erase hj)
              (directSumCoord_mem W hsup u j))
        have h_eq : directSumCoord W hsup u i =
            u - (∑ j ∈ Finset.univ.erase i, directSumCoord W hsup u j) :=
          eq_sub_of_add_eq hc_split
        have hc_in_other : directSumCoord W hsup u i ∈ (⨆ j ≠ i, W j) := by
          rw [h_eq]
          refine Submodule.sub_mem _ ?_ hrem_in
          have hS_le : (⨆ j ∈ S, W j) ≤ (⨆ j ≠ i, W j) :=
            iSup_le fun j => iSup_le fun hj =>
              le_iSup_of_le j (le_iSup_of_le (fun hji => hiS (hji ▸ hj)) le_rfl)
          exact hS_le huS
        exact (Submodule.disjoint_def.1 (hdisj i) _ (directSumCoord_mem W hsup u i) hc_in_other)
      have hv₁_in : v₁ ∈ (⨆ i ∈ S_a, W i) := hv₁U
      have hcoord_add : ∀ i, directSumCoord W hsup (v₁ + v₂) i =
          directSumCoord W hsup v₁ i + directSumCoord W hsup v₂ i := fun i =>
        directSum_unique W hdisj _ (fun j => directSumCoord W hsup v₁ j + directSumCoord W hsup v₂ j)
          (directSumCoord_mem W hsup (v₁ + v₂))
          (fun j => (W j).add_mem (directSumCoord_mem W hsup v₁ j) (directSumCoord_mem W hsup v₂ j))
          (by rw [Finset.sum_add_distrib, directSumCoord_sum, directSumCoord_sum, directSumCoord_sum]) i
      have hsupp_v₁v₂ : directSumSuppCount W hsup (v₁ + v₂) =
          directSumSuppCount W hsup v₁ + directSumSuppCount W hsup v₂ := by
        classical
        have hdisj_f : Disjoint (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v₁ i ≠ 0)
            (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v₂ i ≠ 0) := by
          rw [Finset.disjoint_left]
          intro i hi1 hi2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
          have h1a : i ∈ S_a := by by_contra hna; exact hi1 (hcoord_zero_of_not v₁ S_a hv₁_in i hna)
          have h2b : i ∈ S_b := by by_contra hnb; exact hi2 (hcoord_zero_of_not v₂ S_b hv₂U i hnb)
          exact Finset.disjoint_left.1 hdisj_ab h1a h2b
        have hunion : (Finset.univ.filter fun i : Fin l => directSumCoord W hsup (v₁ + v₂) i ≠ 0) =
            (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v₁ i ≠ 0) ∪
            (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v₂ i ≠ 0) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, hcoord_add]
          constructor
          · intro hne
            by_cases h1 : directSumCoord W hsup v₁ i = 0
            · exact Or.inr fun h2 => hne (by rw [h1, h2, add_zero])
            · exact Or.inl h1
          · rintro (h1 | h2)
            · have h20 : directSumCoord W hsup v₂ i = 0 :=
                hcoord_zero_of_not v₂ S_b hv₂U i (Finset.disjoint_left.1 hdisj_ab
                  (by by_contra hna; exact h1 (hcoord_zero_of_not v₁ S_a hv₁_in i hna)))
              rw [h20, add_zero]; exact h1
            · have h10 : directSumCoord W hsup v₁ i = 0 :=
                hcoord_zero_of_not v₁ S_a hv₁_in i (Finset.disjoint_right.1 hdisj_ab
                  (by by_contra hnb; exact h2 (hcoord_zero_of_not v₂ S_b hv₂U i hnb)))
              rw [h10, zero_add]; exact h2
        rw [directSumSuppCount_eq_card, directSumSuppCount_eq_card, directSumSuppCount_eq_card,
          hunion, Finset.card_union_of_disjoint hdisj_f]
      have hsupp_v₂_pos : 1 ≤ directSumSuppCount W hsup v₂ := by
        classical
        rw [directSumSuppCount_eq_card, Finset.one_le_card]
        by_contra h
        simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
          Finset.mem_univ, not_not, true_implies] at h
        exact hv₂0 (by rw [← directSumCoord_sum W hsup v₂]; simp [h])
      have hBv₁v₂ : QuadraticMap.polarBilin Q v₁ v₂ = 0 := by
        rw [← directSumCoord_sum W hsup v₁, ← directSumCoord_sum W hsup v₂, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_sum, LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hij : i = j
        · subst hij
          by_cases hia : i ∈ S_a
          · have hjb : i ∉ S_b := Finset.disjoint_left.1 hdisj_ab hia
            rw [hcoord_zero_of_not v₂ S_b hv₂U i hjb, map_zero]
          · rw [hcoord_zero_of_not v₁ S_a hv₁_in i hia, map_zero, LinearMap.zero_apply]
        · exact horth i j hij _ (directSumCoord_mem W hsup v₁ i) _ (directSumCoord_mem W hsup v₂ j)
      have hQv₁v₂ : Q (v₁ + v₂) = 0 := by
        rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, hQv₁, hQv₂, hBv₁v₂,
          add_zero, add_zero]
      have hv₁v₂0 : v₁ + v₂ ≠ 0 := fun h0 => by
        have h1 := directSum_unique W hdisj (fun i => directSumCoord W hsup v₁ i + directSumCoord W hsup v₂ i)
          (fun _ => 0) (fun i => (W i).add_mem (directSumCoord_mem W hsup v₁ i) (directSumCoord_mem W hsup v₂ i))
          (fun _ => Submodule.zero_mem _)
          (by rw [Finset.sum_add_distrib, directSumCoord_sum, directSumCoord_sum, h0, Finset.sum_const_zero])
        classical
        have hpos' := hsupp_v₂_pos
        rw [directSumSuppCount_eq_card] at hpos'
        obtain ⟨j₀, hj₀⟩ := Finset.card_pos.1 (by omega : 0 < (Finset.univ.filter fun i : Fin l => directSumCoord W hsup v₂ i ≠ 0).card)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₀
        have hjb : j₀ ∈ S_b := by by_contra hnb; exact hj₀ (hcoord_zero_of_not v₂ S_b hv₂U j₀ hnb)
        have h1a : directSumCoord W hsup v₁ j₀ = 0 :=
          hcoord_zero_of_not v₁ S_a hv₁_in j₀ (Finset.disjoint_right.1 hdisj_ab hjb)
        have h0j := h1 j₀
        rw [h1a, zero_add] at h0j
        exact hj₀ h0j
      exact h_step v₁ (v₁ + v₂) hv₁0 hv₁v₂0 hQv₁ hQv₁v₂ (by omega)
  · subst hl2_eq
    let i₀ : Fin 2 := ⟨0, by omega⟩
    let i₁ : Fin 2 := ⟨1, by omega⟩
    have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    have hdim_eq2 : Module.finrank K V = 2 * Module.finrank K (W i₀) := by
      have h := directSum_finrank_eq W hsup hdisj hdim (by omega : 1 ≤ 2)
      rwa [show (⟨0, by omega⟩ : Fin 2) = i₀ from rfl] at h
    rw [Module.finrank_fin_fun] at hdim_eq2
    have hdim0 : 5 ≤ Module.finrank K (W i₀) := by omega
    have hdim1 : 5 ≤ Module.finrank K (W i₁) := by
      have h : Module.finrank K (W i₀) = Module.finrank K (W i₁) := hdim i₀ i₁
      omega
    obtain ⟨u₀, hu₀W, hu₀0, hQu₀⟩ := exists_ne_zero_quadratic_mem_sub_of_all_polar_zero Q (W i₀)
      (show 2 ≤ Module.finrank (GaloisField p e) (W i₀) by change 2 ≤ Module.finrank K (W i₀); omega)
      (fun u hu v hv => hiso i₀ u hu v hv)
    let φ : W i₁ →ₗ[K] K :=
      { toFun := fun v => QuadraticMap.polarBilin Q u₀ v.1
        map_add' := fun a b => map_add (QuadraticMap.polarBilin Q u₀) a.1 b.1
        map_smul' := fun c a => by
          simp only [SetLike.val_smul, map_smul, RingHom.id_apply, smul_eq_mul] }
    have hker_dim : 4 ≤ Module.finrank K (LinearMap.ker φ) := by
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrg : Module.finrank K (LinearMap.range φ) ≤ 1 := by
        calc Module.finrank K (LinearMap.range φ) ≤ Module.finrank K K := Submodule.finrank_le _
          _ = 1 := Module.finrank_self K
      omega
    let U₁ : Submodule K V := (LinearMap.ker φ).map (W i₁).subtype
    have hU₁_dim : 2 ≤ Module.finrank K U₁ := by
      rw [Submodule.finrank_map_subtype_eq]
      exact le_trans (by decide : 2 ≤ 4) hker_dim
    have hU₁_pol : ∀ a ∈ U₁, ∀ b ∈ U₁, QuadraticMap.polarBilin Q a b = 0 := by
      rintro a ⟨⟨a', ha'W⟩, -, rfl⟩ b ⟨⟨b', hb'W⟩, -, rfl⟩
      exact hiso i₁ a' ha'W b' hb'W
    obtain ⟨v₁, hv₁U, hv₁0, hQv₁⟩ := exists_ne_zero_quadratic_mem_sub_of_all_polar_zero Q U₁
      hU₁_dim hU₁_pol
    obtain ⟨⟨v₁', hv₁W⟩, hv₁ker, hv₁_eq⟩ := hv₁U
    change v₁' = v₁ at hv₁_eq
    subst hv₁_eq
    have hBu₀v₁ : QuadraticMap.polarBilin Q u₀ v₁' = 0 := hv₁ker
    have hQsum : Q (u₀ + v₁') = 0 := by
      rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, hQu₀, hQv₁, hBu₀v₁,
        add_zero, add_zero]
    have huv0 : u₀ + v₁' ≠ 0 := fun h0 => by
      have heq := directSum_unique W hdisj (fun i => if i = i₀ then u₀ else v₁')
        (fun _ => 0)
        (fun i => by
          fin_cases i
          · simpa [i₀] using hu₀W
          · simpa [i₀, i₁] using hv₁W)
        (fun _ => Submodule.zero_mem _)
        (by rw [Fin.sum_univ_two]; simp [i₀, i₁, h0]) i₀
      simp [i₀] at heq
      exact hu₀0 heq
    have hsupp1 : directSumSuppCount W hsup u₀ = 1 := by
      have hcoord : ∀ j, directSumCoord W hsup u₀ j = if j = i₀ then u₀ else 0 :=
        directSum_unique W hdisj _ _ (directSumCoord_mem W hsup u₀)
          (fun j => by split_ifs with hj <;> simp [hj, hu₀W])
          (by rw [directSumCoord_sum]; simp)
      classical
      have hfilt : (Finset.univ.filter fun j : Fin 2 => directSumCoord W hsup u₀ j ≠ 0) = {i₀} := by
        ext j; simp [hcoord j, hu₀0]
      rw [directSumSuppCount_eq_card, hfilt, Finset.card_singleton]
    have hsupp2 : directSumSuppCount W hsup (u₀ + v₁') = 2 := by
      have hcoord : ∀ j, directSumCoord W hsup (u₀ + v₁') j = if j = i₀ then u₀ else v₁' :=
        directSum_unique W hdisj _ _ (directSumCoord_mem W hsup (u₀ + v₁'))
          (fun j => by
            fin_cases j
            · simpa [i₀] using hu₀W
            · simpa [i₀, i₁] using hv₁W)
          (by rw [directSumCoord_sum, Fin.sum_univ_two]; simp [i₀, i₁, Fin.ext_iff])
      classical
      have hfilt : (Finset.univ.filter fun j : Fin 2 => directSumCoord W hsup (u₀ + v₁') j ≠ 0) =
          Finset.univ := by
        ext j; fin_cases j <;> simp [hcoord, hu₀0, hv₁0, i₀]
      rw [directSumSuppCount_eq_card, hfilt, Finset.card_fin]
    exact h_step u₀ (u₀ + v₁') hu₀0 huv0 hQu₀ hQsum (by omega)

private lemma exists_ne_zero_trace_eq_zero_of_involution {K K' : Type*} [Field K] [Fintype K]
    [Field K'] [Fintype K'] [Algebra K K'] {r : ℕ} (hr3 : 3 ≤ r)
    (hcard : Fintype.card K' = Fintype.card K ^ r)
    {σ : K ≃+* K} (hσ : σ.symm = σ)
    {σ' : K' ≃+* K'} (hσ' : σ'.symm = σ') (hne' : σ' ≠ RingEquiv.refl K')
    (hcomp : ∀ x : K, σ' (algebraMap K K' x) = algebraMap K K' (σ x)) :
    ∃ α : K', α ≠ 0 ∧ σ' α = α ∧ Algebra.trace K K' α = 0 := by
  classical
  let Fix' : Subfield K' :=
    { carrier := {x | σ' x = x}
      mul_mem' := by rintro a b ha hb; change σ' (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ'
      add_mem' := by rintro a b ha hb; change σ' (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ'
      neg_mem' := by rintro a ha; change σ' (-a) = -a; rw [map_neg, ha]
      inv_mem' := by rintro a ha; change σ' a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  let Fix : Subfield K :=
    { carrier := {x | σ x = x}
      mul_mem' := by rintro a b ha hb; change σ (a * b) = a * b; rw [map_mul, ha, hb]
      one_mem' := map_one σ
      add_mem' := by rintro a b ha hb; change σ (a + b) = a + b; rw [map_add, ha, hb]
      zero_mem' := map_zero σ
      neg_mem' := by rintro a ha; change σ (-a) = -a; rw [map_neg, ha]
      inv_mem' := by rintro a ha; change σ a⁻¹ = a⁻¹; rw [map_inv₀, ha] }
  have hσσ' : ∀ x : K', σ' (σ' x) = x := fun x => by
    conv_lhs => left; rw [← hσ']
    exact σ'.symm_apply_apply x
  have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
    conv_lhs => left; rw [← hσ]
    exact σ.symm_apply_apply x
  obtain ⟨u, hu⟩ : ∃ u : K', σ' u ≠ u := by
    by_contra h
    push Not at h
    exact hne' (RingEquiv.ext h)
  have hu_sub : u - σ' u ≠ 0 := fun h => hu (sub_eq_zero.1 h).symm
  let split : K' → Fix' × Fix' := fun x =>
    let b := (x - σ' x) * (u - σ' u)⁻¹
    let a := x - b * u
    have hb : σ' b = b := by
      dsimp [b]
      rw [map_mul, map_sub, hσσ', map_inv₀, map_sub, hσσ']
      have h1 : σ' x - x = -(x - σ' x) := by ring
      have h2 : (σ' u - u)⁻¹ = -(u - σ' u)⁻¹ := by
        rw [← inv_neg]; congr 1; ring
      rw [h1, h2, neg_mul_neg]
    have ha : σ' a = a := by
      dsimp [a]
      have hsub : a - σ' a = 0 := by
        dsimp [a]
        rw [map_sub, map_mul, hb]
        have hbu : b * (u - σ' u) = x - σ' x := by
          dsimp [b]
          rw [mul_assoc, inv_mul_cancel₀ hu_sub, mul_one]
        calc (x - b * u) - (σ' x - b * σ' u)
            = (x - σ' x) - b * (u - σ' u) := by ring
          _ = 0 := by rw [hbu, sub_self]
      exact (sub_eq_zero.1 hsub).symm
    (⟨a, ha⟩, ⟨b, hb⟩)
  have hsplit_inj : Function.Injective split := by
    intro x y hxy
    have ha := congrArg (fun p : Fix' × Fix' => (p.1 : K')) hxy
    have hb := congrArg (fun p : Fix' × Fix' => (p.2 : K')) hxy
    dsimp [split] at ha hb
    have hx : x = (x - ((x - σ' x) * (u - σ' u)⁻¹) * u) +
        ((x - σ' x) * (u - σ' u)⁻¹) * u := by ring
    have hy : y = (y - ((y - σ' y) * (u - σ' u)⁻¹) * u) +
        ((y - σ' y) * (u - σ' u)⁻¹) * u := by ring
    rw [hx, hy, ha, hb]
  haveI : Fintype Fix' := Fintype.ofFinite Fix'
  haveI : Fintype Fix := Fintype.ofFinite Fix
  have hcard_le : Fintype.card K' ≤ Fintype.card Fix' * Fintype.card Fix' := by
    have h1 := Fintype.card_le_of_injective split hsplit_inj
    simpa [Fintype.card_prod] using h1
  have hcardK2 : Fintype.card Fix < Fintype.card Fix' := by
    have hKpos : 2 ≤ Fintype.card K := Fintype.one_lt_card
    have hK_le : Fintype.card K ^ 3 ≤ Fintype.card Fix' ^ 2 := by
      calc Fintype.card K ^ 3 ≤ Fintype.card K ^ r := Nat.pow_le_pow_right (by omega) hr3
        _ = Fintype.card K' := hcard.symm
        _ ≤ Fintype.card Fix' ^ 2 := by simpa [sq] using hcard_le
    have hFix_le : Fintype.card Fix ≤ Fintype.card K := Fintype.card_subtype_le _
    by_contra hle
    push Not at hle
    have h1 : Fintype.card Fix' ^ 2 ≤ Fintype.card K ^ 2 := Nat.pow_le_pow_left (hle.trans hFix_le) 2
    have h2 : Fintype.card K ^ 3 ≤ Fintype.card K ^ 2 := hK_le.trans h1
    have h3 : Fintype.card K ^ 2 * Fintype.card K ≤ Fintype.card K ^ 2 * 1 := by
      simpa [pow_succ] using h2
    have h4 := Nat.le_of_mul_le_mul_left h3 (by positivity)
    omega
  have heq_map : RingHom.comp (algebraMap K K') (σ : K →+* K) =
      RingHom.comp (σ' : K' →+* K') (algebraMap K K') := by
    ext x
    exact (hcomp x).symm
  have htr_comm : ∀ x : K', σ (Algebra.trace K K' x) = Algebra.trace K K' (σ' x) := by
    intro x
    have h := Algebra.trace_eq_of_equiv_equiv σ σ' heq_map x
    have h1 := congrArg σ h
    rw [RingEquiv.apply_symm_apply] at h1
    exact h1
  let T : Fix' → Fix := fun x =>
    ⟨Algebra.trace K K' x.1, by change σ (Algebra.trace K K' x.1) = Algebra.trace K K' x.1; rw [htr_comm, x.2]⟩
  obtain ⟨x, y, hxy, hxy_T⟩ := Fintype.exists_ne_map_eq_of_card_lt T hcardK2
  refine ⟨x.1 - y.1, sub_ne_zero.2 fun h => hxy (Subtype.ext h), ?_, ?_⟩
  · rw [map_sub, x.2, y.2]
  · rw [map_sub]
    have h1 := congrArg Subtype.val hxy_T
    change Algebra.trace K K' x.1 = Algebra.trace K K' y.1 at h1
    rw [h1, sub_self]

private lemma card_GammaL_le_of_card_eq {p m d : ℕ} [Fact p.Prime] (hm : 1 ≤ m) (hd : 1 ≤ d)
    (K' : Type) [Field K'] [Fintype K']
    (V : Type) [AddCommGroup V] [Module K' V] [Finite V]
    (hdim : Module.finrank K' V = d) (hcardK' : Fintype.card K' = p ^ m) :
    Nat.card (GammaL K' V) ≤ m * (p ^ m) ^ (d * d) := by
  haveI : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; exact hd)
  haveI : Finite (K' ≃+* K') := Finite.of_injective _ DFunLike.coe_injective
  haveI : Fintype (GaloisField p m) := Fintype.ofFinite (GaloisField p m)
  have hcardK'_gf : Fintype.card K' = Fintype.card (GaloisField p m) := by
    rw [hcardK', Fintype.card_eq_nat_card, GaloisField.card p m (by omega)]
  let eK' : K' ≃+* GaloisField p m := FiniteField.ringEquivOfCardEq hcardK'_gf
  have hcard_aut : Nat.card (K' ≃+* K') = m := by
    let eAut : (K' ≃+* K') ≃ (GaloisField p m ≃+* GaloisField p m) :=
      { toFun := fun τ => eK'.symm.trans (τ.trans eK')
        invFun := fun τ => eK'.trans (τ.trans eK'.symm)
        left_inv := fun τ => by ext x; simp
        right_inv := fun τ => by ext x; simp }
    rw [Nat.card_congr eAut, card_ringAut_galoisField p (by omega)]
  let ψ := gammaSigma K' V
  have hkm := Subgroup.card_eq_card_quotient_mul_card_subgroup ψ.ker
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv] at hkm
  have hrange : Nat.card ψ.range ≤ m := by
    have hle := Nat.card_le_card_of_injective ψ.range.subtype ψ.range.subtype_injective
    rwa [hcard_aut] at hle
  have hker : Nat.card ψ.ker = Nat.card (GLV K' V) := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x => ⟨x.1.1, (mem_ker_gammaSigma x.1).1 x.2⟩) ⟨?_, ?_⟩)
    · intro a b h; exact Subtype.ext (Subtype.ext (congrArg (fun z : GLV K' V => (z : Perm V)) h))
    · rintro ⟨g, hg⟩
      exact ⟨⟨⟨g, GLV_le_GammaL K' V hg⟩, (mem_ker_gammaSigma ⟨g, GLV_le_GammaL K' V hg⟩).2 hg⟩, rfl⟩
  have hgl : Nat.card (GLV K' V) ≤ (p ^ m) ^ (d * d) := by
    have hlt := card_GLV_lt_pow (K := K') (V := V) (by rw [hdim]; exact hd)
    rw [hdim, hcardK'] at hlt
    exact hlt.le
  rw [hkm, hker]
  exact Nat.mul_le_mul hrange hgl

private lemma not_isPreprimitive_of_C3U {p f d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p (2 * f))] (hf : 1 ≤ f) (hdim9 : 9 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    {H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))))}
    (hH : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    {H_S : Subgroup (Perm {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hcard : Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ^ 8 <
      Nat.card H)
    (hC3 : IsAschbacherC3U (K := GaloisField p (2 * f)) σ B
      ((H.comap (projHom (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))).map
        (GammaL (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))).subtype)) :
    ¬ IsPreprimitive H_S {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let S_pts := {P : ℙ K V // B P.rep P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨K', hFK', hFinK', hAlgK', hModK', hTowerK', r, hr_prime, hr_odd, hr_deg,
    σ', B', hσ', hne', hcomp, hB', hTr, hG₀_U⟩ := hC3
  haveI : Fintype K' := Fintype.ofFinite K'
  have hr3 : 3 ≤ r := by
    have hr2 := hr_prime.two_le
    rcases Nat.eq_or_lt_of_le hr2 with rfl | h3
    · exfalso; exact absurd hr_odd (by decide)
    · exact h3
  have hfin_V_K : Module.finrank K V = d := Module.finrank_fin_fun _
  have hdim_mul : r * Module.finrank K' V = d := by
    have h := Module.finrank_mul_finrank K K' V
    rw [hr_deg, hfin_V_K] at h
    exact h
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaUV K V B) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  by_cases hdim1 : Module.finrank K' V ≤ 1
  · have hdim_eq1 : Module.finrank K' V = 1 := by
      have hpos : 0 < Module.finrank K' V := by
        by_contra h0
        have : Module.finrank K' V = 0 := by omega
        rw [this, mul_zero] at hdim_mul
        omega
      omega
    have hr_eq_d : r = d := by rw [hdim_eq1, mul_one] at hdim_mul; exact hdim_mul
    have hcardK : Fintype.card K = p ^ (2 * f) :=
      Fintype.card_eq_nat_card.trans (GaloisField.card p (2 * f) (by omega))
    have hcardK' : Fintype.card K' = p ^ (2 * f * d) := by
      have hnat : Nat.card K' = Nat.card K ^ Module.finrank K K' := Module.natCard_eq_pow_finrank
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hr_deg, hr_eq_d, hcardK, ← pow_mul] at hnat
      exact hnat
    have hG₀_GL' : G₀ ≤ GammaL K' V := fun g hg => (hG₀_U hg).1
    have hcardG₀_le : Nat.card G₀ ≤ Nat.card (GammaL K' V) :=
      Subgroup.card_le_of_le hG₀_GL'
    have hcard_GammaL' : Nat.card (GammaL K' V) ≤ (2 * f * d) * (p ^ f) ^ (2 * d) := by
      have h1 := card_GammaL_le_of_card_eq (p := p) (m := 2 * f * d) (d := 1)
        (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega))
        le_rfl K' V hdim_eq1 hcardK'
      rw [mul_one, pow_one] at h1
      have hpow : p ^ (2 * f * d) = (p ^ f) ^ (2 * d) := by
        rw [← pow_mul, show f * (2 * d) = 2 * f * d by ring]
      rwa [hpow] at h1
    have hH_le_G₀ : Nat.card H ≤ Nat.card G₀ := by
      have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V_K]; omega) hH_le_PG
      have hK_pos : 1 ≤ Fintype.card K - 1 := by
        have : 2 ≤ Fintype.card K := Fintype.one_lt_card
        omega
      calc Nat.card H ≤ (Fintype.card K - 1) * Nat.card H := Nat.le_mul_of_pos_left _ hK_pos
        _ = Nat.card G₀ := hlift.1.symm
    have hS_ge := card_S_unitary_ge (p := p) (f := f) (d := d) hf (by omega) σ hσ hne B hB
    have hpf2 : 2 ≤ p ^ f := by
      have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf
    have h2fd : 2 * f * d ≤ (p ^ f) ^ (d + 2) := by
      have hf_le : f ≤ p ^ f := (le_prime_pow_sub_one (Fact.out (p := Nat.Prime p)).two_le hf).trans (Nat.sub_le _ _)
      have hd_le : 2 * d ≤ 2 ^ d := by
        have hall : ∀ m : ℕ, 2 * m ≤ 2 ^ m := fun m => by
          induction m with
          | zero => norm_num
          | succ n ih =>
            rcases Nat.eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
            · norm_num
            · calc 2 * (n + 1) = 2 * n + 2 := by ring
                _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih (Nat.le_self_pow hn.ne' 2)
                _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
        exact hall d
      have h2d_le : 2 * d ≤ (p ^ f) ^ d := hd_le.trans (Nat.pow_le_pow_left hpf2 d)
      calc 2 * f * d = f * (2 * d) := by ring
        _ ≤ p ^ f * (p ^ f) ^ d := Nat.mul_le_mul hf_le h2d_le
        _ = (p ^ f) ^ (d + 1) := by rw [← pow_succ']
        _ ≤ (p ^ f) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hbound : Nat.card H ≤ Nat.card S_pts ^ 8 := by
      calc Nat.card H ≤ Nat.card G₀ := hH_le_G₀
        _ ≤ Nat.card (GammaL K' V) := hcardG₀_le
        _ ≤ (2 * f * d) * (p ^ f) ^ (2 * d) := hcard_GammaL'
        _ ≤ (p ^ f) ^ (d + 2) * (p ^ f) ^ (2 * d) := Nat.mul_le_mul_right _ h2fd
        _ = (p ^ f) ^ (3 * d + 2) := by rw [← pow_add]; congr 1; ring
        _ ≤ (p ^ f) ^ (8 * (2 * d - 3)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = ((p ^ f) ^ (2 * d - 3)) ^ 8 := by rw [← pow_mul (p ^ f), mul_comm 8]
        _ ≤ Nat.card S_pts ^ 8 := Nat.pow_le_pow_left hS_ge 8
    exact absurd hcard (not_lt_of_ge hbound)
  · have hdim2 : 2 ≤ Module.finrank K' V := by omega
    let S_iso' : Set S_pts := {P : S_pts | B' P.1.rep P.1.rep = 0}
    have hS_iso'_inv : ∀ πs ∈ H_S, ∀ P ∈ S_iso', πs P ∈ S_iso' := by
      intro πs hπs P hP
      obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
      change B' (πs P).1.rep (πs P).1.rep = 0
      rw [hπ_eq P]
      have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V_K]; omega) hH_le_PG
      have hπ_in : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V) := hlift.2 ▸ hπH
      obtain ⟨g, hgG₀, rfl⟩ := hπ_in
      obtain ⟨c, hc⟩ := projPerm_rep_smul g P.1
      change B' (projHom K V g P.1).rep (projHom K V g P.1).rep = 0
      rw [hc]
      have hg_U : (g : Perm V) ∈ GammaUV K' V B' := hG₀_U hgG₀
      obtain ⟨_, τ, μ, _, hsmul', hB'_map⟩ := hg_U
      rw [← algebraMap_smul K' (c : K)]
      rw [hermitian_smul_left hB', hB'.2.1, hB'_map P.1.rep P.1.rep, hP, map_zero, mul_zero,
        mul_zero, mul_zero]
    obtain ⟨e, he0, hee⟩ := exists_ne_zero_hermitian_eq_zero hσ' hne' hB' hdim2
    have hBee : B e e = 0 := by rw [hTr, hee, map_zero]
    have hBee' : B (Projectivization.mk K e he0).rep (Projectivization.mk K e he0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e he0
      rw [hc, hermitian_smul_left hB, hB.2.1, hBee, mul_zero, mul_zero]
    have he_iso' : (⟨Projectivization.mk K e he0, hBee'⟩ : S_pts) ∈ S_iso' := by
      change B' (Projectivization.mk K e he0).rep (Projectivization.mk K e he0).rep = 0
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e he0
      rw [hc, ← algebraMap_smul K' (c : K), hermitian_smul_left hB', hB'.2.1, hee, mul_zero, mul_zero]
    have hcardK_eq : Fintype.card K' = Fintype.card K ^ r := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← hr_deg]
      exact Module.natCard_eq_pow_finrank
    obtain ⟨α, hα0, hαfix, hαtr⟩ := exists_ne_zero_trace_eq_zero_of_involution hr3 hcardK_eq
      hσ hσ' hne' hcomp
    obtain ⟨u, hu⟩ := (hermitian_norm_trace_surjective σ' hσ' hne').2 1 (map_one σ')
    obtain ⟨e₁, f₁, _, he₁e₁, hf₁f₁, he₁f₁⟩ := exists_hyperbolic_pair_hermitian hσ' hne' hB' hdim2
    have hf₁e₁ : B' f₁ e₁ = 1 := by rw [hB'.2.2.1, he₁f₁, map_one]
    let c : K' := u * α
    let w : V := e₁ + c • f₁
    have hB'w : B' w w = α := by
      dsimp [w]
      rw [hB'.1, hermitian_add_left hB', hermitian_add_left hB', he₁e₁,
        hB'.2.1, he₁f₁, mul_one, hermitian_smul_left hB', hf₁e₁, mul_one,
        hermitian_smul_left hB', hB'.2.1, hf₁f₁, mul_zero, mul_zero]
      have hcalc : (0 : K') + σ' c + (c + 0) = (u + σ' u) * α := by
        dsimp [c]
        rw [map_mul, hαfix]
        ring
      rw [hcalc, hu, one_mul]
    have hw0 : w ≠ 0 := fun h0 => by
      rw [h0, hermitian_zero_left hB'] at hB'w
      exact hα0 hB'w.symm
    have hBw : B w w = 0 := by rw [hTr, hB'w, hαtr]
    have hBw' : B (Projectivization.mk K w hw0).rep (Projectivization.mk K w hw0).rep = 0 := by
      obtain ⟨k, hk⟩ := rep_mk_smul (K := K) w hw0
      rw [hk, hermitian_smul_left hB, hB.2.1, hBw, mul_zero, mul_zero]
    have hw_nmem : (⟨Projectivization.mk K w hw0, hBw'⟩ : S_pts) ∉ S_iso' := by
      change B' (Projectivization.mk K w hw0).rep (Projectivization.mk K w hw0).rep ≠ 0
      obtain ⟨k, hk⟩ := rep_mk_smul (K := K) w hw0
      rw [hk, ← algebraMap_smul K' (k : K), hermitian_smul_left hB', hB'.2.1, hB'w]
      have hkne : algebraMap K K' (k : K) ≠ 0 := by simp [k.ne_zero]
      exact mul_ne_zero (fun h => hkne ((RingEquiv.map_eq_zero_iff σ').1 h))
        (mul_ne_zero hkne hα0)
    exact not_isPreprimitive_of_preserves_subset S_iso' ⟨_, he_iso'⟩ ⟨_, hw_nmem⟩ hS_iso'_inv

private lemma not_isPreprimitive_of_C3O {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)] (he : 1 ≤ e) (hdim9 : 9 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    {H_S : Subgroup (Perm {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hcard : Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ^ 8 <
      Nat.card H)
    (hC3 : IsAschbacherC3O (K := GaloisField p e) Q
      ((H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
        (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype)) :
    ¬ IsPreprimitive H_S {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let S_pts := {P : ℙ K V // Q P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hfin_V_K : Module.finrank K V = d := Module.finrank_fin_fun _
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  rcases hC3 with
    ⟨K', hFK', hFinK', hAlgK', hModK', hTowerK', r, hr_prime, hr_deg, Q', hQ', hTr, hG₀_O⟩ |
    ⟨K', hFK', hFinK', hAlgK', hModK', hTowerK', hr_deg, σ', B', hσ', hne', hB', hTr, hG₀_U⟩
  · haveI : Fintype K' := Fintype.ofFinite K'
    have hdim_mul : r * Module.finrank K' V = d := by
      have h := Module.finrank_mul_finrank K K' V
      rw [hr_deg, hfin_V_K] at h
      exact h
    by_cases hdim2 : Module.finrank K' V ≤ 2
    · have hdim_pos : 1 ≤ Module.finrank K' V := by
        by_contra h0
        have : Module.finrank K' V = 0 := by omega
        rw [this, mul_zero] at hdim_mul
        omega
      have hr_le_d : r ≤ d := by nlinarith
      have hcardK : Fintype.card K = p ^ e :=
        Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))
      have hcardK' : Fintype.card K' = p ^ (e * r) := by
        have hnat : Nat.card K' = Nat.card K ^ Module.finrank K K' := Module.natCard_eq_pow_finrank
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hr_deg, hcardK, ← pow_mul] at hnat
        exact hnat
      have hG₀_GL' : G₀ ≤ GammaL K' V := fun g hg => (hG₀_O hg).1
      have hcard_GammaL' : Nat.card (GammaL K' V) ≤ (e * r) * (p ^ e) ^ (2 * d) := by
        have h1 := card_GammaL_le_of_card_eq (p := p) (m := e * r)
          (d := Module.finrank K' V) (mul_pos (by omega) hr_prime.pos) hdim_pos
          K' V rfl hcardK'
        have hexp : (e * r) * (Module.finrank K' V * Module.finrank K' V) ≤ e * (2 * d) := by
          have h2 : r * (Module.finrank K' V * Module.finrank K' V) ≤ 2 * d := by
            rcases Nat.eq_or_lt_of_le hdim2 with h2 | h1'
            · nlinarith
            · have : Module.finrank K' V = 1 := by omega
              rw [this, mul_one, mul_one]; omega
          calc (e * r) * (Module.finrank K' V * Module.finrank K' V)
              = e * (r * (Module.finrank K' V * Module.finrank K' V)) := by ring
            _ ≤ e * (2 * d) := Nat.mul_le_mul_left e h2
        calc Nat.card (GammaL K' V)
            ≤ (e * r) * (p ^ (e * r)) ^ (Module.finrank K' V * Module.finrank K' V) := h1
          _ = (e * r) * p ^ ((e * r) * (Module.finrank K' V * Module.finrank K' V)) := by
              rw [← pow_mul]
          _ ≤ (e * r) * p ^ (e * (2 * d)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Fact.out (p := Nat.Prime p)).pos hexp)
          _ = (e * r) * (p ^ e) ^ (2 * d) := by rw [pow_mul]
      have hH_le_G₀ : Nat.card H ≤ Nat.card G₀ := by
        have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V_K]; omega) hH_le_PG
        have hK_pos : 1 ≤ Fintype.card K - 1 := by
          have : 2 ≤ Fintype.card K := Fintype.one_lt_card
          omega
        calc Nat.card H ≤ (Fintype.card K - 1) * Nat.card H := Nat.le_mul_of_pos_left _ hK_pos
          _ = Nat.card G₀ := hlift.1.symm
      have hS_ge := card_S_orth_ge (p := p) (e := e) (d := d) he (by omega) Q hQ
      have hpe2 : 2 ≤ p ^ e := by
        have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
        calc 2 ≤ p := hp2
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
      have her : e * r ≤ (p ^ e) ^ (d + 1) := by
        have he_le : e ≤ p ^ e := (le_prime_pow_sub_one (Fact.out (p := Nat.Prime p)).two_le he).trans (Nat.sub_le _ _)
        have hr_le : r ≤ (p ^ e) ^ d := hr_le_d.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hpe2 d))
        calc e * r ≤ p ^ e * (p ^ e) ^ d := Nat.mul_le_mul he_le hr_le
          _ = (p ^ e) ^ (d + 1) := (pow_succ' _ _).symm
      have hbound : Nat.card H ≤ Nat.card S_pts ^ 8 := by
        calc Nat.card H ≤ Nat.card G₀ := hH_le_G₀
          _ ≤ Nat.card (GammaL K' V) := Subgroup.card_le_of_le hG₀_GL'
          _ ≤ (e * r) * (p ^ e) ^ (2 * d) := hcard_GammaL'
          _ ≤ (p ^ e) ^ (d + 1) * (p ^ e) ^ (2 * d) := Nat.mul_le_mul_right _ her
          _ = (p ^ e) ^ (3 * d + 1) := by rw [← pow_add]; congr 1; ring
          _ ≤ (p ^ e) ^ (8 * (d - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = ((p ^ e) ^ (d - 2)) ^ 8 := by rw [← pow_mul (p ^ e), mul_comm 8]
          _ ≤ Nat.card S_pts ^ 8 := Nat.pow_le_pow_left hS_ge 8
      exact absurd hcard (not_lt_of_ge hbound)
    · have hdim3 : 3 ≤ Module.finrank K' V := by omega
      let S_iso' : Set S_pts := {P : S_pts | Q' P.1.rep = 0}
      have hS_iso'_inv : ∀ πs ∈ H_S, ∀ P ∈ S_iso', πs P ∈ S_iso' := by
        intro πs hπs P hP
        obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
        change Q' (πs P).1.rep = 0
        rw [hπ_eq P]
        have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V_K]; omega) hH_le_PG
        have hπ_in : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V) := hlift.2 ▸ hπH
        obtain ⟨g, hgG₀, rfl⟩ := hπ_in
        obtain ⟨c, hc⟩ := projPerm_rep_smul g P.1
        change Q' (projHom K V g P.1).rep = 0
        rw [hc]
        obtain ⟨_, τ, μ, _, _, hQ'_map⟩ := hG₀_O hgG₀
        have hQ'g : Q' (g.1 P.1.rep) = μ * τ (Q' P.1.rep) := hQ'_map P.1.rep
        rw [← algebraMap_smul K' (c : K) (g.1 P.1.rep), QuadraticMap.map_smul, smul_eq_mul,
          hQ'g, hP, map_zero, mul_zero, mul_zero]
      obtain ⟨e₀, he₀, hQ'e₀⟩ := exists_ne_zero_quadratic_eq_zero Q' hdim3
      have hQe₀ : Q e₀ = 0 := by rw [hTr, hQ'e₀, map_zero]
      have hQe₀' : Q (Projectivization.mk K e₀ he₀).rep = 0 := by
        obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e₀ he₀
        rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQe₀, mul_zero]
      have he₀_mem : (⟨Projectivization.mk K e₀ he₀, hQe₀'⟩ : S_pts) ∈ S_iso' := by
        change Q' (Projectivization.mk K e₀ he₀).rep = 0
        obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e₀ he₀
        rw [hc, ← algebraMap_smul K' (c : K) e₀, QuadraticMap.map_smul, smul_eq_mul, hQ'e₀,
          mul_zero]
      have htr_ker : LinearMap.ker (Algebra.trace K K') ≠ ⊥ := fun hbot => by
        have hbot' : LinearMap.ker (Algebra.trace (GaloisField p e) K') = ⊥ := hbot
        have hrk := LinearMap.finrank_range_add_finrank_ker (Algebra.trace (GaloisField p e) K')
        have hrg : Module.finrank (GaloisField p e) (LinearMap.range (Algebra.trace (GaloisField p e) K')) ≤ 1 := by
          calc Module.finrank (GaloisField p e) (LinearMap.range (Algebra.trace (GaloisField p e) K')) ≤
              Module.finrank (GaloisField p e) (GaloisField p e) := Submodule.finrank_le _
            _ = 1 := Module.finrank_self _
        have hr2 := hr_prime.two_le
        rw [hbot', finrank_bot, add_zero, hr_deg] at hrk
        omega
      obtain ⟨α, hαker, hα0⟩ := (Submodule.ne_bot_iff _).1 htr_ker
      have hαtr : Algebra.trace K K' α = 0 := hαker
      obtain ⟨e₁, f₁, _, he₁e₁, hf₁f₁, he₁f₁⟩ := exists_hyperbolic_pair_quadratic Q' hQ' hdim3
      let w : V := e₁ + α • f₁
      have hQ'w : Q' w = α := by
        dsimp [w]
        rw [QuadraticMap.map_add Q', QuadraticMap.map_smul Q', he₁e₁, hf₁f₁, smul_zero, zero_add,
          zero_add, ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul,
          he₁f₁, mul_one]
      have hw0 : w ≠ 0 := fun h0 => by
        rw [h0, map_zero] at hQ'w
        exact hα0 hQ'w.symm
      have hQw : Q w = 0 := by rw [hTr, hQ'w, hαtr]
      have hQw' : Q (Projectivization.mk K w hw0).rep = 0 := by
        obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w hw0
        rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQw, mul_zero]
      have hw_nmem : (⟨Projectivization.mk K w hw0, hQw'⟩ : S_pts) ∉ S_iso' := by
        change Q' (Projectivization.mk K w hw0).rep ≠ 0
        obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w hw0
        rw [hc, ← algebraMap_smul K' (c : K) w, QuadraticMap.map_smul, smul_eq_mul, hQ'w]
        have hcne : algebraMap K K' (c : K) ≠ 0 := by simp [c.ne_zero]
        exact mul_ne_zero (mul_ne_zero hcne hcne) hα0
      exact not_isPreprimitive_of_preserves_subset S_iso' ⟨_, he₀_mem⟩ ⟨_, hw_nmem⟩ hS_iso'_inv
  · haveI : Fintype K' := Fintype.ofFinite K'
    have hdim_mul : 2 * Module.finrank K' V = d := by
      have h := Module.finrank_mul_finrank K K' V
      rw [hr_deg, hfin_V_K] at h
      exact h
    have hdim2 : 2 ≤ Module.finrank K' V := by omega
    obtain ⟨v₀, hv₀0, hB'v₀⟩ := exists_ne_zero_hermitian_eq_zero hσ' hne' hB' hdim2
    let R : S_pts → S_pts → Prop := fun x y =>
      x.1.rep ∈ Submodule.span K' ({y.1.rep} : Set V)
    have hR_refl : ∀ x : S_pts, R x x := fun x => Submodule.mem_span_singleton_self _
    have hR_symm : ∀ {x y : S_pts}, R x y → R y x := by
      intro x y hxy
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxy
      have ha0 : a ≠ 0 := fun h0 => x.1.rep_ne_zero (by rw [← ha, h0, zero_smul])
      dsimp only [R]
      rw [Submodule.mem_span_singleton]
      exact ⟨a⁻¹, by rw [← ha, smul_smul, inv_mul_cancel₀ ha0, one_smul]⟩
    have hR_trans : ∀ {x y z : S_pts}, R x y → R y z → R x z := by
      intro x y z hxy hyz
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxy
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hyz
      dsimp only [R]
      rw [Submodule.mem_span_singleton]
      exact ⟨a * b, by rw [← ha, ← hb, smul_smul]⟩
    have hinv_S : ∀ π ∈ H, ∀ x : S_pts, Q (π x.1).rep = 0 := by
      intro π hπH x
      obtain ⟨g, hgO, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hπH)
      obtain ⟨_, τ, μ, _, _, hQ_map⟩ := hgO
      obtain ⟨k, hk⟩ := projPerm_rep_smul g x.1
      rw [hk, QuadraticMap.map_smul, smul_eq_mul, hQ_map x.1.rep, x.2, map_zero, mul_zero,
        mul_zero]
    have hR_inv : ∀ π ∈ H, ∀ x y : S_pts, R x y ↔
        ∃ (hx : Q (π x.1).rep = 0) (hy : Q (π y.1).rep = 0),
          R ⟨π x.1, hx⟩ ⟨π y.1, hy⟩ := by
      have hfwd : ∀ π ∈ H, ∀ x y : S_pts, R x y →
          ∃ (hx : Q (π x.1).rep = 0) (hy : Q (π y.1).rep = 0),
            R ⟨π x.1, hx⟩ ⟨π y.1, hy⟩ := by
        intro π hπH x y hxy
        refine ⟨hinv_S π hπH x, hinv_S π hπH y, ?_⟩
        have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V_K]; omega) hH_le_PG
        obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
        obtain ⟨_, τ, μ, _, hg_smul, _⟩ := hG₀_U hgG₀
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hxy
        obtain ⟨kx, hkx⟩ := projPerm_rep_smul g x.1
        obtain ⟨ky, hky⟩ := projPerm_rep_smul g y.1
        change (projHom K V g x.1).rep ∈ Submodule.span K' ({(projHom K V g y.1).rep} : Set V)
        have hg_smul' : g.1 (a • y.1.rep) = τ a • g.1 y.1.rep := hg_smul a y.1.rep
        rw [hkx, hky, ← algebraMap_smul K' (kx : K), ← algebraMap_smul K' (ky : K),
          ← ha, hg_smul', Submodule.mem_span_singleton]
        have hky0 : algebraMap K K' (ky : K) ≠ 0 := by simp [ky.ne_zero]
        refine ⟨algebraMap K K' (kx : K) * τ a * (algebraMap K K' (ky : K))⁻¹, ?_⟩
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hky0, mul_one, ← smul_smul]
      intro π hπH x y
      constructor
      · exact hfwd π hπH x y
      · rintro ⟨hx, hy, hRπ⟩
        obtain ⟨_, _, hback⟩ := hfwd π⁻¹ (H.inv_mem hπH) ⟨π x.1, hx⟩ ⟨π y.1, hy⟩ hRπ
        simpa using hback
    have hK'_gt_K : ∃ α : K', α ∉ Set.range (algebraMap K K') := by
      by_contra hall
      push Not at hall
      have hsurj : Function.Surjective (algebraMap K K') := fun x => by
        simpa using hall x
      have hinj := (algebraMap K K').injective
      have hcard : Fintype.card K = Fintype.card K' := Fintype.card_of_bijective ⟨hinj, hsurj⟩
      have hpow := Module.natCard_eq_pow_finrank (K := K) (V := K')
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hr_deg, hcard] at hpow
      have hK2 : 2 ≤ Fintype.card K' := Fintype.one_lt_card
      nlinarith [sq_nonneg (Fintype.card K')]
    obtain ⟨α, hα_nmem⟩ := hK'_gt_K
    have hα0 : α ≠ 0 := fun h0 => hα_nmem ⟨0, by rw [h0, map_zero]⟩
    have hQv₀ : Q v₀ = 0 := by
      have h1 : algebraMap K K' (Q v₀) = 0 := by rw [hTr, hB'v₀]
      rw [← map_zero (algebraMap K K')] at h1
      exact (algebraMap K K').injective h1
    have hQv₀' : Q (Projectivization.mk K v₀ hv₀0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) v₀ hv₀0
      rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQv₀, mul_zero]
    have hαv₀0 : α • v₀ ≠ 0 := smul_ne_zero hα0 hv₀0
    have hQαv₀ : Q (α • v₀) = 0 := by
      have h1 : algebraMap K K' (Q (α • v₀)) = 0 := by
        rw [hTr, hermitian_smul_left hB', hB'.2.1, hB'v₀, mul_zero, mul_zero]
      rw [← map_zero (algebraMap K K')] at h1
      exact (algebraMap K K').injective h1
    have hQαv₀' : Q (Projectivization.mk K (α • v₀) hαv₀0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) (α • v₀) hαv₀0
      rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQαv₀, mul_zero]
    let p₁ : S_pts := ⟨Projectivization.mk K v₀ hv₀0, hQv₀'⟩
    let p₂ : S_pts := ⟨Projectivization.mk K (α • v₀) hαv₀0, hQαv₀'⟩
    have hp₁_ne_p₂ : p₁ ≠ p₂ := by
      intro heq
      have hproj : Projectivization.mk K v₀ hv₀0 = Projectivization.mk K (α • v₀) hαv₀0 :=
        congrArg Subtype.val heq
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K v₀ (α • v₀) hv₀0 hαv₀0).1 hproj
      have hsub : (algebraMap K K' c * α - 1) • v₀ = 0 := by
        have hc' : (c • (α • v₀)) = (algebraMap K K' c * α) • v₀ := by
          rw [← algebraMap_smul K' c, smul_smul]
        rw [sub_smul, one_smul, ← hc', hc, sub_self]
      have h0 : algebraMap K K' c * α - 1 = 0 := (smul_eq_zero.1 hsub).resolve_right hv₀0
      have hc0 : c ≠ 0 := fun h => by
        rw [h, map_zero, zero_mul, zero_sub, neg_eq_zero] at h0
        exact one_ne_zero h0
      exact hα_nmem ⟨c⁻¹, by
        rw [map_inv₀]
        have h1 : algebraMap K K' c * α = 1 := sub_eq_zero.1 h0
        calc (algebraMap K K' c)⁻¹ = (algebraMap K K' c)⁻¹ * 1 := (mul_one _).symm
          _ = (algebraMap K K' c)⁻¹ * (algebraMap K K' c * α) := by rw [h1]
          _ = α := by rw [← mul_assoc, inv_mul_cancel₀ (by simp [hc0]), one_mul]⟩
    have hp₁₂_R : R p₁ p₂ := by
      change (Projectivization.mk K v₀ hv₀0).rep ∈
        Submodule.span K' ({(Projectivization.mk K (α • v₀) hαv₀0).rep} : Set V)
      obtain ⟨c₁, hc₁⟩ := rep_mk_smul (K := K) v₀ hv₀0
      obtain ⟨c₂, hc₂⟩ := rep_mk_smul (K := K) (α • v₀) hαv₀0
      rw [hc₁, hc₂, ← algebraMap_smul K' (c₁ : K), ← algebraMap_smul K' (c₂ : K),
        Submodule.mem_span_singleton]
      have hden : algebraMap K K' (c₂ : K) * α ≠ 0 :=
        mul_ne_zero (by simp [c₂.ne_zero]) hα0
      refine ⟨algebraMap K K' (c₁ : K) * (algebraMap K K' (c₂ : K) * α)⁻¹, ?_⟩
      rw [smul_smul, smul_smul, mul_assoc, mul_assoc (algebraMap K K' (c₁ : K)),
        inv_mul_cancel₀ hden, mul_one]
    have hB'v₀_orth : ∃ f₀ : V, f₀ ≠ 0 ∧ B' f₀ f₀ = 0 ∧ B' v₀ f₀ ≠ 0 := by
      obtain ⟨w, hw⟩ : ∃ w, B' v₀ w ≠ 0 := by
        by_contra h; push Not at h; exact hv₀0 (hB'.2.2.2 v₀ h)
      by_cases hww : B' w w = 0
      · exact ⟨w, fun h0 => hw (by rw [h0, hermitian_zero_right hB']), hww, hw⟩
      · obtain ⟨t, ht⟩ := (hermitian_norm_trace_surjective σ' hσ' hne').2 (- B' w w) (by
          rw [map_neg, hermitian_self_fixed hB'])
        let β := B' w v₀
        have hβ : β ≠ 0 := fun h0 => hw (by
          rw [hB'.2.2.1 v₀ w, show B' w v₀ = 0 from h0, map_zero])
        let f₀ : V := (t * β⁻¹) • v₀ + w
        have hBf₀f₀ : B' f₀ f₀ = 0 := by
          dsimp [f₀]
          rw [hB'.1, hermitian_add_left hB', hermitian_add_left hB', hermitian_smul_left hB',
            hB'.2.1, hB'v₀, mul_zero, mul_zero, zero_add]
          rw [hermitian_smul_left hB', hB'.2.1]
          have hB'v₀w : B' v₀ w = σ' β := hB'.2.2.1 v₀ w
          rw [hB'v₀w]
          have hcalc : (t * β⁻¹) * β + (σ' (t * β⁻¹) * σ' β + B' w w) = (t + σ' t) + B' w w := by
            rw [mul_assoc, inv_mul_cancel₀ hβ, mul_one, ← map_mul, mul_assoc, inv_mul_cancel₀ hβ,
              mul_one]
            ring
          rw [hcalc, ht, neg_add_cancel]
        have hB'v₀f₀ : B' v₀ f₀ = B' v₀ w := by
          dsimp [f₀]
          rw [hB'.1, hB'.2.1, hB'v₀, mul_zero, zero_add]
        exact ⟨f₀, fun h0 => hw (by rw [← hB'v₀f₀, h0, hermitian_zero_right hB']), hBf₀f₀,
          by rw [hB'v₀f₀]; exact hw⟩
    obtain ⟨f₀, hf₀0, hB'f₀, hB'v₀f₀⟩ := hB'v₀_orth
    have hQf₀ : Q f₀ = 0 := by
      have h1 : algebraMap K K' (Q f₀) = 0 := by rw [hTr, hB'f₀]
      rw [← map_zero (algebraMap K K')] at h1
      exact (algebraMap K K').injective h1
    have hQf₀' : Q (Projectivization.mk K f₀ hf₀0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) f₀ hf₀0
      rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQf₀, mul_zero]
    let p₃ : S_pts := ⟨Projectivization.mk K f₀ hf₀0, hQf₀'⟩
    have hp₁₃_nR : ¬ R p₁ p₃ := by
      intro hR
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hR
      obtain ⟨c₁, hc₁⟩ := rep_mk_smul (K := K) v₀ hv₀0
      obtain ⟨c₃, hc₃⟩ := rep_mk_smul (K := K) f₀ hf₀0
      have hc₁0 : algebraMap K K' (c₁ : K) ≠ 0 := by simp [c₁.ne_zero]
      have hv₀_eq : v₀ = ((algebraMap K K' (c₁ : K))⁻¹ * (a * algebraMap K K' (c₃ : K))) • f₀ := by
        have h1 : (algebraMap K K' (c₁ : K))⁻¹ • (Projectivization.mk K v₀ hv₀0).rep = v₀ := by
          rw [hc₁, ← algebraMap_smul K' (c₁ : K), smul_smul, inv_mul_cancel₀ hc₁0, one_smul]
        have h2 : (Projectivization.mk K v₀ hv₀0).rep = a • (Projectivization.mk K f₀ hf₀0).rep := ha.symm
        rw [← h1, h2, hc₃, ← algebraMap_smul K' (c₃ : K), smul_smul, smul_smul, mul_assoc]
      have h0 : B' v₀ f₀ = 0 := by
        rw [hv₀_eq, hermitian_smul_left hB', hB'f₀, mul_zero]
      exact hB'v₀f₀ h0
    exact not_isPreprimitive_of_block_S_pts hH_S.2 R hR_refl hR_symm hR_trans hR_inv
      hp₁_ne_p₂ hp₁₂_R hp₁₃_nR

private lemma tensor_rank_two_not_rank_one {K A B V : Type*} [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup V] [Module K V] (ι : V ≃ₗ[K] TensorProduct K A B)
    {a₁ a₂ : A} (fA₁ fA₂ : A →ₗ[K] K) (ha11 : fA₁ a₁ = 1) (ha12 : fA₁ a₂ = 0)
    (ha21 : fA₂ a₁ = 0) (ha22 : fA₂ a₂ = 1)
    {b₁ b₂ : B} (fB₁ fB₂ : B →ₗ[K] K) (hb11 : fB₁ b₁ = 1) (hb12 : fB₁ b₂ = 0)
    (hb21 : fB₂ b₁ = 0) (hb22 : fB₂ b₂ = 1)
    (c₂ : K) (hc₂ : c₂ ≠ 0) :
    let w := ι.symm (a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] (c₂ • b₂))
    w ≠ 0 ∧ ∀ (u : A) (v : B), w ≠ ι.symm (u ⊗ₜ[K] v) := by
  intro w
  let ev (f : A →ₗ[K] K) (g : B →ₗ[K] K) : TensorProduct K A B →ₗ[K] K :=
    TensorProduct.lift
      { toFun := fun a => f a • g
        map_add' := fun x y => by ext b; simp [add_mul]
        map_smul' := fun r x => by ext b; simp [smul_smul, mul_assoc] }
  have hev : ∀ (f : A →ₗ[K] K) (g : B →ₗ[K] K) (a : A) (b : B),
      ev f g (a ⊗ₜ[K] b) = f a * g b := fun f g a b => by
    simp [ev, TensorProduct.lift.tmul, smul_eq_mul]
  have hw_ev11 : ev fA₁ fB₁ (ι w) = 1 := by
    dsimp [w]; simp [map_add, hev, ha11, hb11, ha12, hb12]
  have hw_ev22 : ev fA₂ fB₂ (ι w) = c₂ := by
    dsimp [w]; simp [map_add, hev, ha21, hb21, ha22, hb22]
  have hw_ev12 : ev fA₁ fB₂ (ι w) = 0 := by
    dsimp [w]; simp [map_add, hev, ha11, hb21, ha12, hb22]
  have hw_ev21 : ev fA₂ fB₁ (ι w) = 0 := by
    dsimp [w]; simp [map_add, hev, ha21, hb11, ha22, hb12]
  refine ⟨fun h0 => ?_, fun u v h => ?_⟩
  · rw [h0, map_zero, map_zero] at hw_ev11
    exact zero_ne_one hw_ev11
  · have hι : ι w = u ⊗ₜ[K] v := by rw [h, LinearEquiv.apply_symm_apply]
    have hdet_w : ev fA₁ fB₁ (ι w) * ev fA₂ fB₂ (ι w) -
        ev fA₁ fB₂ (ι w) * ev fA₂ fB₁ (ι w) = c₂ := by
      rw [hw_ev11, hw_ev22, hw_ev12, hw_ev21]; ring
    have hdet_uv : ev fA₁ fB₁ (u ⊗ₜ[K] v) * ev fA₂ fB₂ (u ⊗ₜ[K] v) -
        ev fA₁ fB₂ (u ⊗ₜ[K] v) * ev fA₂ fB₁ (u ⊗ₜ[K] v) = 0 := by
      simp only [hev]; ring
    rw [hι, hdet_uv] at hdet_w
    exact hc₂ hdet_w.symm

private lemma exists_dual_pair_of_linearIndependent {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] {a₁ a₂ : A} (hli : LinearIndependent K ![a₁, a₂]) :
    ∃ f₁ f₂ : A →ₗ[K] K, f₁ a₁ = 1 ∧ f₁ a₂ = 0 ∧ f₂ a₁ = 0 ∧ f₂ a₂ = 1 := by
  classical
  let s : Set A := Set.range ![a₁, a₂]
  have hs : LinearIndepOn K id s := hli.linearIndepOn_id
  let b := Module.Basis.extend hs
  let i₁ : hs.extend (Set.subset_univ s) := ⟨a₁, hs.subset_extend (Set.subset_univ s) ⟨0, rfl⟩⟩
  let i₂ : hs.extend (Set.subset_univ s) := ⟨a₂, hs.subset_extend (Set.subset_univ s) ⟨1, rfl⟩⟩
  have hne12 : i₁ ≠ i₂ := fun h => by
    have h1 : a₁ = a₂ := congrArg Subtype.val h
    exact (by decide : (0 : Fin 2) ≠ 1) (hli.injective (by simp [h1] : (![a₁, a₂] (0 : Fin 2)) = ![a₁, a₂] 1))
  refine ⟨b.coord i₁, b.coord i₂, ?_, ?_, ?_, ?_⟩
  · have hb1 : b i₁ = a₁ := by simp [b, i₁, Module.Basis.extend_apply_self]
    rw [← hb1, b.coord_apply, b.repr_self, Finsupp.single_eq_same]
  · have hb2 : b i₂ = a₂ := by simp [b, i₂, Module.Basis.extend_apply_self]
    rw [← hb2, b.coord_apply, b.repr_self, Finsupp.single_apply, if_neg hne12.symm]
  · have hb1 : b i₁ = a₁ := by simp [b, i₁, Module.Basis.extend_apply_self]
    rw [← hb1, b.coord_apply, b.repr_self, Finsupp.single_apply, if_neg hne12]
  · have hb2 : b i₂ = a₂ := by simp [b, i₂, Module.Basis.extend_apply_self]
    rw [← hb2, b.coord_apply, b.repr_self, Finsupp.single_eq_same]

private lemma exists_two_linearIndependent_of_finrank {K A : Type*} [Field K] [AddCommGroup A]
    [Module K A] [Module.Finite K A] (h2 : 2 ≤ Module.finrank K A) :
    ∃ a₁ a₂ : A, LinearIndependent K ![a₁, a₂] := by
  let b := Module.finBasis K A
  let i₀ : Fin (Module.finrank K A) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank K A) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  refine ⟨b i₀, b i₁, ?_⟩
  have hcomp : ![b i₀, b i₁] = b ∘ ![i₀, i₁] := by ext k; fin_cases k <;> rfl
  rw [hcomp]
  exact b.linearIndependent.comp _ (fun x y h => by
    fin_cases x <;> fin_cases y <;> simp at h ⊢
    · exact absurd h hi₀₁
    · exact absurd h.symm hi₀₁)

private lemma not_isPreprimitive_of_C4_PG {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite V] [Nontrivial V] (hd2 : 2 ≤ Module.finrank K V)
    {H : Subgroup (Perm (ℙ K V))} (hH : H ≤ PGammaL K V)
    (hC4 : IsAschbacherC4 (K := K) ((H.comap (projHom K V)).map (GammaL K V).subtype)) :
    ¬ IsPreprimitive H (ℙ K V) := by
  classical
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨A, B, hAA, hMA, hAB, hMB, ι, hdimA, hdimB, hact⟩ := hC4
  haveI : Module.Finite K A := by
    by_contra hinf
    exact absurd (Module.finrank_of_infinite_dimensional hinf) (by omega)
  haveI : Module.Finite K B := by
    by_contra hinf
    exact absurd (Module.finrank_of_infinite_dimensional hinf) (by omega)
  let S_rk1 : Set (ℙ K V) := {P : ℙ K V | ∃ (u : A) (w : B), u ≠ 0 ∧ w ≠ 0 ∧ P.rep = ι.symm (u ⊗ₜ[K] w)}
  have hS_inv : ∀ π ∈ H, ∀ P ∈ S_rk1, π P ∈ S_rk1 := by
    intro π hπH P ⟨u, w, hu, hw, hPrep⟩
    obtain ⟨g, hgG₀, rfl⟩ := by
      have hlift : (G₀.subgroupOf (GammaL K V)).map (projHom K V) = H := by
        have hsub : G₀.subgroupOf (GammaL K V) = H.comap (projHom K V) := by
          ext x; simp [G₀, Subgroup.mem_subgroupOf, Subgroup.mem_map]
        rw [hsub, Subgroup.map_comap_eq, ← @PGammaL_eq_range K V _ _ _, inf_of_le_right hH]
      exact hlift ▸ hπH
    obtain ⟨σ, gA, gB, hgA_add, hgA_smul, hgB_add, hgB_smul, hg_tens⟩ := hact g.1 hgG₀
    obtain ⟨c, hc⟩ := projPerm_rep_smul g P
    have hrep : (projHom K V g P).rep = ι.symm (((c : K) • gA u) ⊗ₜ[K] gB w) := by
      rw [hc, hPrep]
      have hg_val : g.1 (ι.symm (u ⊗ₜ[K] w)) = ι.symm (gA u ⊗ₜ[K] gB w) := by
        simpa using congrArg ι.symm (hg_tens u w)
      rw [hg_val, ← map_smul, TensorProduct.smul_tmul']
    have hgAu0 : gA u ≠ 0 := fun h => hu (gA.injective (h.trans (perm_map_zero_of_add gA hgA_add).symm))
    have hgBw0 : gB w ≠ 0 := fun h => hw (gB.injective (h.trans (perm_map_zero_of_add gB hgB_add).symm))
    exact ⟨(c : K) • gA u, gB w, smul_ne_zero c.ne_zero hgAu0, hgBw0, hrep⟩
  obtain ⟨a₁, a₂, hliA⟩ := exists_two_linearIndependent_of_finrank hdimA
  obtain ⟨b₁, b₂, hliB⟩ := exists_two_linearIndependent_of_finrank hdimB
  obtain ⟨fA₁, fA₂, ha11, ha12, ha21, ha22⟩ := exists_dual_pair_of_linearIndependent hliA
  obtain ⟨fB₁, fB₂, hb11, hb12, hb21, hb22⟩ := exists_dual_pair_of_linearIndependent hliB
  have ha₁0 : a₁ ≠ 0 := fun h => by rw [h, map_zero] at ha11; exact zero_ne_one ha11
  have hb₁0 : b₁ ≠ 0 := fun h => by rw [h, map_zero] at hb11; exact zero_ne_one hb11
  have hv₁0 : ι.symm (a₁ ⊗ₜ[K] b₁) ≠ 0 := fun h0 => by
    have h1 := tensor_rank_two_not_rank_one ι fA₁ fA₂ ha11 ha12 ha21 ha22 fB₁ fB₂ hb11 hb12 hb21 hb22
      1 one_ne_zero
    have hev : TensorProduct.lift
        { toFun := fun a => fA₁ a • fB₁
          map_add' := fun x y => by ext b; simp [add_mul]
          map_smul' := fun r x => by ext b; simp [smul_smul, mul_assoc] } (a₁ ⊗ₜ[K] b₁) = 1 := by
      simp [TensorProduct.lift.tmul, smul_eq_mul, ha11, hb11]
    have hzero := congrArg (TensorProduct.lift
      { toFun := fun a => fA₁ a • fB₁
        map_add' := fun x y => by ext b; simp [add_mul]
        map_smul' := fun r x => by ext b; simp [smul_smul, mul_assoc] } ∘ ι) h0
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply, map_zero] at hzero
    rw [hev] at hzero
    exact one_ne_zero hzero
  have hp₁_mem : Projectivization.mk K (ι.symm (a₁ ⊗ₜ[K] b₁)) hv₁0 ∈ S_rk1 := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) (ι.symm (a₁ ⊗ₜ[K] b₁)) hv₁0
    refine ⟨(c : K) • a₁, b₁, smul_ne_zero c.ne_zero ha₁0, hb₁0, ?_⟩
    rw [hc, ← map_smul, TensorProduct.smul_tmul']
  have h2 := tensor_rank_two_not_rank_one ι fA₁ fA₂ ha11 ha12 ha21 ha22 fB₁ fB₂ hb11 hb12 hb21 hb22
    1 one_ne_zero
  let w₂ := ι.symm (a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] ((1 : K) • b₂))
  have hw₂0 : w₂ ≠ 0 := h2.1
  have hp₂_nmem : Projectivization.mk K w₂ hw₂0 ∉ S_rk1 := by
    rintro ⟨u, v, _, _, hrep⟩
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w₂ hw₂0
    have heq : w₂ = ι.symm (((c : K)⁻¹ • u) ⊗ₜ[K] v) := by
      calc w₂ = (c : K)⁻¹ • ((c : K) • w₂) := by rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        _ = (c : K)⁻¹ • (Projectivization.mk K w₂ hw₂0).rep := by rw [← hc]
        _ = (c : K)⁻¹ • ι.symm (u ⊗ₜ[K] v) := by rw [hrep]
        _ = ι.symm (((c : K)⁻¹ • u) ⊗ₜ[K] v) := by rw [← map_smul, TensorProduct.smul_tmul']
    exact h2.2 ((c : K)⁻¹ • u) v heq
  exact not_isPreprimitive_of_preserves_subset S_rk1 ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private lemma not_isPreprimitive_of_C4U {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Finite V] [Nontrivial V] (hd2 : 2 ≤ Module.finrank K V)
    {σ : K ≃+* K} (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl K)
    {B : V → V → K} (hB : IsHermitianForm σ B)
    {H : Subgroup (Perm (ℙ K V))} (hH : H ≤ PGammaU K V B)
    {H_S : Subgroup (Perm {P : ℙ K V // B P.rep P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hC4 : IsAschbacherC4U (K := K) σ B ((H.comap (projHom K V)).map (GammaL K V).subtype)) :
    ¬ IsPreprimitive H_S {P : ℙ K V // B P.rep P.rep = 0} := by
  classical
  let S_pts := {P : ℙ K V // B P.rep P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨A, B₀, hAA, hMA, hAB, hMB, ι, hdimA, hdimB, ⟨BA, BB, hBA, hBB, hB_tens⟩, hact⟩ := hC4
  haveI : Module.Finite K A := by
    by_contra hinf
    exact absurd (Module.finrank_of_infinite_dimensional hinf) (by omega)
  haveI : Module.Finite K B₀ := by
    by_contra hinf
    exact absurd (Module.finrank_of_infinite_dimensional hinf) (by omega)
  let S_rk1 : Set S_pts :=
    {P : S_pts | ∃ (u : A) (w : B₀), u ≠ 0 ∧ w ≠ 0 ∧ P.1.rep = ι.symm (u ⊗ₜ[K] w)}
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaUV K V B) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hS_inv : ∀ πs ∈ H_S, ∀ P ∈ S_rk1, πs P ∈ S_rk1 := by
    intro πs hπs P ⟨u, w, hu, hw, hPrep⟩
    obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
    have hlift := lift_PGammaL_card_and_proj hd2 hH_le_PG
    obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
    obtain ⟨τ, gA, gB, hgA_add, _, hgB_add, _, hg_tens⟩ := hact g.1 hgG₀
    obtain ⟨c, hc⟩ := projPerm_rep_smul g P.1
    change ∃ u' w', u' ≠ 0 ∧ w' ≠ 0 ∧ (πs P).1.rep = ι.symm (u' ⊗ₜ[K] w')
    rw [hπ_eq P, hc, hPrep]
    have hg_val : g.1 (ι.symm (u ⊗ₜ[K] w)) = ι.symm (gA u ⊗ₜ[K] gB w) := by
      simpa using congrArg ι.symm (hg_tens u w)
    rw [hg_val, ← map_smul, TensorProduct.smul_tmul']
    have hgAu0 : gA u ≠ 0 := fun h => hu (gA.injective (h.trans (perm_map_zero_of_add gA hgA_add).symm))
    have hgBw0 : gB w ≠ 0 := fun h => hw (gB.injective (h.trans (perm_map_zero_of_add gB hgB_add).symm))
    exact ⟨(c : K) • gA u, gB w, smul_ne_zero c.ne_zero hgAu0, hgBw0, rfl⟩
  obtain ⟨eA, fA, hfA0, heAA, hfAA, heAfA⟩ := exists_hyperbolic_pair_hermitian hσ hne hBA hdimA
  obtain ⟨eB, fB, hfB0, heBB, hfBB, heBfB⟩ := exists_hyperbolic_pair_hermitian hσ hne hBB hdimB
  have heA0 : eA ≠ 0 := fun h => by rw [h, hermitian_zero_left hBA] at heAfA; exact zero_ne_one heAfA
  have heB0 : eB ≠ 0 := fun h => by rw [h, hermitian_zero_left hBB] at heBfB; exact zero_ne_one heBfB
  have hliA : LinearIndependent K ![eA, fA] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrArg (fun x => BA eA x) hc
    rw [hermitian_zero_right hBA] at h1
    have h1' : c 0 * BA eA eA + c 1 * BA eA fA = 0 := by
      simpa [Fin.sum_univ_two, hBA.1, hBA.2.1] using h1
    rw [heAA, heAfA, mul_zero, zero_add, mul_one] at h1'
    have h0 : c 0 = 0 := by
      have h2 := congrArg (fun x => BA fA x) hc
      rw [hermitian_zero_right hBA] at h2
      have hfAeA : BA fA eA = 1 := by rw [hBA.2.2.1, heAfA, map_one]
      have h2' : c 0 * BA fA eA + c 1 * BA fA fA = 0 := by
        simpa [Fin.sum_univ_two, hBA.1, hBA.2.1] using h2
      rwa [hfAeA, hfAA, mul_one, mul_zero, add_zero] at h2'
    intro i; fin_cases i <;> assumption
  have hliB : LinearIndependent K ![eB, fB] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 := congrArg (fun x => BB eB x) hc
    rw [hermitian_zero_right hBB] at h1
    have h1' : c 0 * BB eB eB + c 1 * BB eB fB = 0 := by
      simpa [Fin.sum_univ_two, hBB.1, hBB.2.1] using h1
    rw [heBB, heBfB, mul_zero, zero_add, mul_one] at h1'
    have h0 : c 0 = 0 := by
      have h2 := congrArg (fun x => BB fB x) hc
      rw [hermitian_zero_right hBB] at h2
      have hfBeB : BB fB eB = 1 := by rw [hBB.2.2.1, heBfB, map_one]
      have h2' : c 0 * BB fB eB + c 1 * BB fB fB = 0 := by
        simpa [Fin.sum_univ_two, hBB.1, hBB.2.1] using h2
      rwa [hfBeB, hfBB, mul_one, mul_zero, add_zero] at h2'
    intro i; fin_cases i <;> assumption
  obtain ⟨fA₁, fA₂, ha11, ha12, ha21, ha22⟩ := exists_dual_pair_of_linearIndependent hliA
  obtain ⟨fB₁, fB₂, hb11, hb12, hb21, hb22⟩ := exists_dual_pair_of_linearIndependent hliB
  have h1_pair := tensor_rank_two_not_rank_one ι fA₁ fA₂ ha11 ha12 ha21 ha22
    fB₁ fB₂ hb11 hb12 hb21 hb22 1 one_ne_zero
  have hv₁0 : ι.symm (eA ⊗ₜ[K] eB) ≠ 0 := fun h0 => by
    have hev := congrArg (TensorProduct.lift
      { toFun := fun a => fA₁ a • fB₁
        map_add' := fun x y => by ext b; simp [add_mul]
        map_smul' := fun r x => by ext b; simp [smul_smul, mul_assoc] } ∘ ι) h0
    simp only [Function.comp_apply, LinearEquiv.apply_symm_apply, map_zero,
      TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
      smul_eq_mul, ha11, hb11, mul_one] at hev
    exact one_ne_zero hev
  have hBv₁ : B (ι.symm (eA ⊗ₜ[K] eB)) (ι.symm (eA ⊗ₜ[K] eB)) = 0 := by
    rw [hB_tens, heAA, zero_mul]
  have hBv₁' : B (Projectivization.mk K (ι.symm (eA ⊗ₜ[K] eB)) hv₁0).rep
      (Projectivization.mk K (ι.symm (eA ⊗ₜ[K] eB)) hv₁0).rep = 0 := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) (ι.symm (eA ⊗ₜ[K] eB)) hv₁0
    rw [hc, hermitian_smul_left hB, hB.2.1, hBv₁, mul_zero, mul_zero]
  have hp₁_mem : (⟨Projectivization.mk K (ι.symm (eA ⊗ₜ[K] eB)) hv₁0, hBv₁'⟩ : S_pts) ∈ S_rk1 := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) (ι.symm (eA ⊗ₜ[K] eB)) hv₁0
    refine ⟨(c : K) • eA, eB, smul_ne_zero c.ne_zero heA0, heB0, ?_⟩
    rw [hc, ← map_smul, TensorProduct.smul_tmul']
  obtain ⟨u, hu⟩ : ∃ u : K, σ u ≠ u := by
    by_contra h; push Not at h; exact hne (RingEquiv.ext h)
  let c₂ : K := u - σ u
  have hc₂0 : c₂ ≠ 0 := fun h => hu (sub_eq_zero.1 h).symm
  have hσσ : ∀ x : K, σ (σ x) = x := fun x => by
    conv_lhs => left; rw [← hσ]
    exact σ.symm_apply_apply x
  have hσc₂ : σ c₂ + c₂ = 0 := by
    dsimp [c₂]; rw [map_sub, hσσ]; ring
  have h2_pair := tensor_rank_two_not_rank_one ι fA₁ fA₂ ha11 ha12 ha21 ha22
    fB₁ fB₂ hb11 hb12 hb21 hb22 c₂ hc₂0
  let v₁ := ι.symm (eA ⊗ₜ[K] eB)
  let v₂ := ι.symm (fA ⊗ₜ[K] (c₂ • fB))
  let w₂ := v₁ + v₂
  have hw₂_eq : w₂ = ι.symm (eA ⊗ₜ[K] eB + fA ⊗ₜ[K] (c₂ • fB)) := (map_add ι.symm _ _).symm
  have hw₂0 : w₂ ≠ 0 := by rw [hw₂_eq]; exact h2_pair.1
  have hBv₂ : B v₂ v₂ = 0 := by
    dsimp [v₂]; rw [hB_tens, hfAA, zero_mul]
  have hBv₁v₂ : B v₁ v₂ = c₂ := by
    dsimp [v₁, v₂]; rw [hB_tens, heAfA, one_mul, hBB.2.1, heBfB, mul_one]
  have hBv₂v₁ : B v₂ v₁ = σ c₂ := by rw [hB.2.2.1, hBv₁v₂]
  have hBw₂ : B w₂ w₂ = 0 := by
    dsimp [w₂]
    rw [hB.1, hermitian_add_left hB, hermitian_add_left hB, hBv₁, hBv₂, hBv₁v₂, hBv₂v₁]
    linear_combination hσc₂
  have hBw₂' : B (Projectivization.mk K w₂ hw₂0).rep (Projectivization.mk K w₂ hw₂0).rep = 0 := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w₂ hw₂0
    rw [hc, hermitian_smul_left hB, hB.2.1, hBw₂, mul_zero, mul_zero]
  have hp₂_nmem : (⟨Projectivization.mk K w₂ hw₂0, hBw₂'⟩ : S_pts) ∉ S_rk1 := by
    rintro ⟨u', v', _, _, hrep⟩
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w₂ hw₂0
    have heq : ι.symm (eA ⊗ₜ[K] eB + fA ⊗ₜ[K] (c₂ • fB)) = ι.symm (((c : K)⁻¹ • u') ⊗ₜ[K] v') := by
      calc ι.symm (eA ⊗ₜ[K] eB + fA ⊗ₜ[K] (c₂ • fB)) = w₂ := hw₂_eq.symm
        _ = (c : K)⁻¹ • ((c : K) • w₂) := by rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
        _ = (c : K)⁻¹ • (Projectivization.mk K w₂ hw₂0).rep := by rw [← hc]
        _ = (c : K)⁻¹ • ι.symm (u' ⊗ₜ[K] v') := by rw [hrep]
        _ = ι.symm (((c : K)⁻¹ • u') ⊗ₜ[K] v') := by rw [← map_smul, TensorProduct.smul_tmul']
    exact h2_pair.2 ((c : K)⁻¹ • u') v' heq
  exact not_isPreprimitive_of_preserves_subset S_rk1 ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private lemma not_isPreprimitive_of_C4O {K V : Type*} [Field K] [Fintype K] [AddCommGroup V]
    [Module K V] [Finite V] [Nontrivial V] (hd9 : 9 ≤ Module.finrank K V)
    {Q : QuadraticForm K V} (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ K V))} (hH : H ≤ PGammaO K V Q)
    {H_S : Subgroup (Perm {P : ℙ K V // Q P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hC4 : IsAschbacherC4O (K := K) Q ((H.comap (projHom K V)).map (GammaL K V).subtype)) :
    ¬ IsPreprimitive H_S {P : ℙ K V // Q P.rep = 0} := by
  classical
  let S_pts := {P : ℙ K V // Q P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨A, B₀, hAA, hMA, hAB, hMB, ι, hdimA, hdimB, ⟨BA, BB, hBA_nd, hBB_nd, hcases⟩, hact⟩ := hC4
  haveI : Module.Finite K A := by
    by_contra hinf
    exact absurd (Module.finrank_of_infinite_dimensional hinf) (by omega)
  haveI : Module.Finite K B₀ := by
    by_contra hinf
    exact absurd (Module.finrank_of_infinite_dimensional hinf) (by omega)
  have hfin_prod : Module.finrank K A * Module.finrank K B₀ = Module.finrank K V := by
    rw [← Module.finrank_tensorProduct, ι.symm.finrank_eq]
  have h3_or_3 : 3 ≤ Module.finrank K A ∨ 3 ≤ Module.finrank K B₀ := by
    by_contra h
    push Not at h
    have h1 : Module.finrank K A ≤ 2 := by omega
    have h2 : Module.finrank K B₀ ≤ 2 := by omega
    nlinarith
  let S_rk1 : Set S_pts :=
    {P : S_pts | ∃ (u : A) (w : B₀), u ≠ 0 ∧ w ≠ 0 ∧ P.1.rep = ι.symm (u ⊗ₜ[K] w)}
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hS_inv : ∀ πs ∈ H_S, ∀ P ∈ S_rk1, πs P ∈ S_rk1 := by
    intro πs hπs P ⟨u, w, hu, hw, hPrep⟩
    obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
    have hlift := lift_PGammaL_card_and_proj (by omega) hH_le_PG
    obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
    obtain ⟨τ, gA, gB, hgA_add, _, hgB_add, _, hg_tens⟩ := hact g.1 hgG₀
    obtain ⟨c, hc⟩ := projPerm_rep_smul g P.1
    change ∃ u' w', u' ≠ 0 ∧ w' ≠ 0 ∧ (πs P).1.rep = ι.symm (u' ⊗ₜ[K] w')
    rw [hπ_eq P, hc, hPrep]
    have hg_val : g.1 (ι.symm (u ⊗ₜ[K] w)) = ι.symm (gA u ⊗ₜ[K] gB w) := by
      simpa using congrArg ι.symm (hg_tens u w)
    rw [hg_val, ← map_smul, TensorProduct.smul_tmul']
    have hgAu0 : gA u ≠ 0 := fun h => hu (gA.injective (h.trans (perm_map_zero_of_add gA hgA_add).symm))
    have hgBw0 : gB w ≠ 0 := fun h => hw (gB.injective (h.trans (perm_map_zero_of_add gB hgB_add).symm))
    exact ⟨(c : K) • gA u, gB w, smul_ne_zero c.ne_zero hgAu0, hgBw0, rfl⟩
  have h_pure_orth_to_rk2 :
      ∀ (a₁ a₂ : A) (b₁ b₂ : B₀),
        LinearIndependent K ![a₁, a₂] → LinearIndependent K ![b₁, b₂] →
        Q (ι.symm (a₁ ⊗ₜ[K] b₁)) = 0 → Q (ι.symm (a₂ ⊗ₜ[K] b₂)) = 0 →
        QuadraticMap.polarBilin Q (ι.symm (a₁ ⊗ₜ[K] b₁)) (ι.symm (a₂ ⊗ₜ[K] b₂)) = 0 →
        ¬ IsPreprimitive H_S S_pts := by
    intro a₁ a₂ b₁ b₂ hliA hliB hQ1 hQ2 hpol12
    obtain ⟨fA₁, fA₂, ha11, ha12, ha21, ha22⟩ := exists_dual_pair_of_linearIndependent hliA
    obtain ⟨fB₁, fB₂, hb11, hb12, hb21, hb22⟩ := exists_dual_pair_of_linearIndependent hliB
    have ha₁0 : a₁ ≠ 0 := fun h => by rw [h, map_zero] at ha11; exact zero_ne_one ha11
    have hb₁0 : b₁ ≠ 0 := fun h => by rw [h, map_zero] at hb11; exact zero_ne_one hb11
    have hv₁0 : ι.symm (a₁ ⊗ₜ[K] b₁) ≠ 0 := fun h0 => by
      have hev := congrArg (TensorProduct.lift
        { toFun := fun a => fA₁ a • fB₁
          map_add' := fun x y => by ext b; simp [add_mul]
          map_smul' := fun r x => by ext b; simp [smul_smul, mul_assoc] } ∘ ι) h0
      simp only [Function.comp_apply, LinearEquiv.apply_symm_apply, map_zero,
        TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
        smul_eq_mul, ha11, hb11, mul_one] at hev
      exact one_ne_zero hev
    have hQ1' : Q (Projectivization.mk K (ι.symm (a₁ ⊗ₜ[K] b₁)) hv₁0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) (ι.symm (a₁ ⊗ₜ[K] b₁)) hv₁0
      rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQ1, mul_zero]
    have hp₁_mem : (⟨Projectivization.mk K (ι.symm (a₁ ⊗ₜ[K] b₁)) hv₁0, hQ1'⟩ : S_pts) ∈ S_rk1 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) (ι.symm (a₁ ⊗ₜ[K] b₁)) hv₁0
      refine ⟨(c : K) • a₁, b₁, smul_ne_zero c.ne_zero ha₁0, hb₁0, ?_⟩
      rw [hc, ← map_smul, TensorProduct.smul_tmul']
    have h2_pair := tensor_rank_two_not_rank_one ι fA₁ fA₂ ha11 ha12 ha21 ha22
      fB₁ fB₂ hb11 hb12 hb21 hb22 1 one_ne_zero
    let w₂ := ι.symm (a₁ ⊗ₜ[K] b₁) + ι.symm (a₂ ⊗ₜ[K] b₂)
    have hw₂_eq : w₂ = ι.symm (a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] ((1 : K) • b₂)) := by
      rw [one_smul, map_add]
    have hw₂0 : w₂ ≠ 0 := by rw [hw₂_eq]; exact h2_pair.1
    have hQw₂ : Q w₂ = 0 := by
      dsimp [w₂]
      rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, hQ1, hQ2, hpol12,
        add_zero, add_zero]
    have hQw₂' : Q (Projectivization.mk K w₂ hw₂0).rep = 0 := by
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w₂ hw₂0
      rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQw₂, mul_zero]
    have hp₂_nmem : (⟨Projectivization.mk K w₂ hw₂0, hQw₂'⟩ : S_pts) ∉ S_rk1 := by
      rintro ⟨u', v', _, _, hrep⟩
      obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w₂ hw₂0
      have heq : ι.symm (a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] ((1 : K) • b₂)) = ι.symm (((c : K)⁻¹ • u') ⊗ₜ[K] v') := by
        calc ι.symm (a₁ ⊗ₜ[K] b₁ + a₂ ⊗ₜ[K] ((1 : K) • b₂)) = w₂ := hw₂_eq.symm
          _ = (c : K)⁻¹ • ((c : K) • w₂) := by rw [smul_smul, inv_mul_cancel₀ c.ne_zero, one_smul]
          _ = (c : K)⁻¹ • (Projectivization.mk K w₂ hw₂0).rep := by rw [← hc]
          _ = (c : K)⁻¹ • ι.symm (u' ⊗ₜ[K] v') := by rw [hrep]
          _ = ι.symm (((c : K)⁻¹ • u') ⊗ₜ[K] v') := by rw [← map_smul, TensorProduct.smul_tmul']
      exact h2_pair.2 ((c : K)⁻¹ • u') v' heq
    exact not_isPreprimitive_of_preserves_subset S_rk1 ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv
  haveI : Nontrivial A := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by omega) hdimA)
  haveI : Nontrivial B₀ := Module.nontrivial_of_finrank_pos (Nat.lt_of_lt_of_le (by omega) hdimB)
  rcases hcases with ⟨hBA_alt, hBB_alt, hQ_zero, hpol⟩ | ⟨hBA_symm, hBB_symm, hQ_mul, hpol⟩
  · rcases h3_or_3 with h3A | h3B
    · obtain ⟨a₁, ha₁0⟩ := exists_ne (0 : A)
      have hker : 2 ≤ Module.finrank K (LinearMap.ker (BA a₁)) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (BA a₁)
        have hrg : Module.finrank K (LinearMap.range (BA a₁)) ≤ 1 := by
          calc Module.finrank K (LinearMap.range (BA a₁)) ≤ Module.finrank K K := Submodule.finrank_le _
            _ = 1 := Module.finrank_self K
        omega
      have hnot_le : ¬ LinearMap.ker (BA a₁) ≤ Submodule.span K ({a₁} : Set A) := fun hle => by
        have hdim := Submodule.finrank_mono hle
        have hsp : Module.finrank K (Submodule.span K ({a₁} : Set A)) ≤ 1 :=
          (finrank_span_le_card ({a₁} : Set A)).trans (by simp)
        omega
      obtain ⟨a₂, ha₂_ker, ha₂_span⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
      have hliA : LinearIndependent K ![a₁, a₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc1 : c 1 = 0 := by
          by_contra hc10
          have ha2_in : a₂ ∈ Submodule.span K ({a₁} : Set A) := by
            have h1 : a₂ = (-(c 0 * (c 1)⁻¹)) • a₁ := by
              have hc' : c 0 • a₁ + c 1 • a₂ = 0 := by simpa [Fin.sum_univ_two] using hc
              have hsub : c 1 • a₂ = (-c 0) • a₁ := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc'
              calc a₂ = (c 1)⁻¹ • (c 1 • a₂) := by rw [smul_smul, inv_mul_cancel₀ hc10, one_smul]
                _ = (c 1)⁻¹ • ((-c 0) • a₁) := by rw [hsub]
                _ = (-(c 0 * (c 1)⁻¹)) • a₁ := by rw [smul_smul]; ring_nf
            rw [h1]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          exact ha₂_span ha2_in
        have hc0 : c 0 = 0 := by
          have hc' : c 0 • a₁ + c 1 • a₂ = 0 := by simpa [Fin.sum_univ_two] using hc
          rw [hc1, zero_smul, add_zero] at hc'
          exact (smul_eq_zero.1 hc').resolve_right ha₁0
        intro i; fin_cases i <;> assumption
      obtain ⟨b₁, b₂, hliB⟩ := exists_two_linearIndependent_of_finrank hdimB
      exact h_pure_orth_to_rk2 a₁ a₂ b₁ b₂ hliA hliB (hQ_zero a₁ b₁) (hQ_zero a₂ b₂)
        (by rw [hpol, show BA a₁ a₂ = 0 from ha₂_ker, zero_mul])
    · obtain ⟨b₁, hb₁0⟩ := exists_ne (0 : B₀)
      have hker : 2 ≤ Module.finrank K (LinearMap.ker (BB b₁)) := by
        have hrk := LinearMap.finrank_range_add_finrank_ker (BB b₁)
        have hrg : Module.finrank K (LinearMap.range (BB b₁)) ≤ 1 := by
          calc Module.finrank K (LinearMap.range (BB b₁)) ≤ Module.finrank K K := Submodule.finrank_le _
            _ = 1 := Module.finrank_self K
        omega
      have hnot_le : ¬ LinearMap.ker (BB b₁) ≤ Submodule.span K ({b₁} : Set B₀) := fun hle => by
        have hdim := Submodule.finrank_mono hle
        have hsp : Module.finrank K (Submodule.span K ({b₁} : Set B₀)) ≤ 1 :=
          (finrank_span_le_card ({b₁} : Set B₀)).trans (by simp)
        omega
      obtain ⟨b₂, hb₂_ker, hb₂_span⟩ := IsConcreteLE.not_le_iff_exists.1 hnot_le
      have hliB : LinearIndependent K ![b₁, b₂] := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc1 : c 1 = 0 := by
          by_contra hc10
          have hb2_in : b₂ ∈ Submodule.span K ({b₁} : Set B₀) := by
            have h1 : b₂ = (-(c 0 * (c 1)⁻¹)) • b₁ := by
              have hc' : c 0 • b₁ + c 1 • b₂ = 0 := by simpa [Fin.sum_univ_two] using hc
              have hsub : c 1 • b₂ = (-c 0) • b₁ := by
                rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hc'
              calc b₂ = (c 1)⁻¹ • (c 1 • b₂) := by rw [smul_smul, inv_mul_cancel₀ hc10, one_smul]
                _ = (c 1)⁻¹ • ((-c 0) • b₁) := by rw [hsub]
                _ = (-(c 0 * (c 1)⁻¹)) • b₁ := by rw [smul_smul]; ring_nf
            rw [h1]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
          exact hb₂_span hb2_in
        have hc0 : c 0 = 0 := by
          have hc' : c 0 • b₁ + c 1 • b₂ = 0 := by simpa [Fin.sum_univ_two] using hc
          rw [hc1, zero_smul, add_zero] at hc'
          exact (smul_eq_zero.1 hc').resolve_right hb₁0
        intro i; fin_cases i <;> assumption
      obtain ⟨a₁, a₂, hliA⟩ := exists_two_linearIndependent_of_finrank hdimA
      exact h_pure_orth_to_rk2 a₁ a₂ b₁ b₂ hliA hliB (hQ_zero a₁ b₁) (hQ_zero a₂ b₂)
        (by rw [hpol, show BB b₁ b₂ = 0 from hb₂_ker, mul_zero])
  · have hp2 : (2 : K) ≠ 0 := by
      intro h20
      have hpol0 : ∀ a₁ a₂ : A, ∀ b₁ b₂ : B₀,
          QuadraticMap.polarBilin Q (ι.symm (a₁ ⊗ₜ[K] b₁)) (ι.symm (a₂ ⊗ₜ[K] b₂)) = 0 := by
        intro a₁ a₂ b₁ b₂
        rw [hpol, h20, zero_mul, zero_mul]
      have hpol_all : ∀ x y : V, QuadraticMap.polarBilin Q x y = 0 := by
        intro x y
        obtain ⟨tx, rfl⟩ := ι.symm.surjective x
        obtain ⟨ty, rfl⟩ := ι.symm.surjective y
        induction tx using TensorProduct.inductionOn with
        | tmul a₁ b₁ =>
          induction ty using TensorProduct.inductionOn with
          | tmul a₂ b₂ => exact hpol0 a₁ a₂ b₁ b₂
          | add u v ihu ihv => simp only [map_add, ihu, ihv, add_zero]
        | add u v ihu ihv => simp only [map_add, LinearMap.add_apply, ihu, ihv, add_zero]
      obtain ⟨v, hv0⟩ := exists_ne (0 : V)
      obtain ⟨y, hy⟩ : ∃ y : V, QuadraticMap.polarBilin Q v y ≠ 0 := by
        by_contra h; push Not at h; exact hv0 (hQ.1 v h)
      exact hy (hpol_all v y)
    have exists_orth_li_of_symm : ∀ {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
        (BM : LinearMap.BilinForm K M), 2 ≤ Module.finrank K M → BM.IsSymm → BM.Nondegenerate →
        ∃ m₁ m₂ : M, LinearIndependent K ![m₁, m₂] ∧ BM m₁ m₂ = 0 := by
      intro M _ _ _ BM hdimM hsymm hndM
      have hne_diag : ∃ m₁ : M, BM m₁ m₁ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hBM0 : ∀ x y : M, BM x y = 0 := fun x y => by
          have hxy := hall (x + y)
          simp only [map_add, LinearMap.add_apply, hall x, hall y, zero_add, add_zero] at hxy
          rw [hsymm.eq x y] at hxy
          have h2 : (2 : K) * BM y x = 0 := by
            calc (2 : K) * BM y x = BM y x + BM y x := two_mul _
              _ = 0 := hxy
          rw [hsymm.eq x y]
          exact (mul_eq_zero.1 h2).resolve_left hp2
        haveI : Nontrivial M := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank K M)
        obtain ⟨x, hx⟩ := exists_ne (0 : M)
        obtain ⟨y, hy⟩ : ∃ y : M, BM x y ≠ 0 := by
          by_contra h; push Not at h; exact hx (hndM.1 x h)
        exact hy (hBM0 x y)
      obtain ⟨m₁, hm₁_diag⟩ := hne_diag
      have hm₁0 : m₁ ≠ 0 := fun h0 => hm₁_diag (by simp [h0])
      have hker : LinearMap.ker (BM m₁) ≠ ⊥ := fun hbot => by
        have hrk := LinearMap.finrank_range_add_finrank_ker (BM m₁)
        have hrg : Module.finrank K (LinearMap.range (BM m₁)) ≤ 1 := by
          calc Module.finrank K (LinearMap.range (BM m₁)) ≤ Module.finrank K K := Submodule.finrank_le _
            _ = 1 := Module.finrank_self K
        rw [hbot, finrank_bot, add_zero] at hrk
        omega
      obtain ⟨m₂, hm₂_ker, hm₂0⟩ := (Submodule.ne_bot_iff _).1 hker
      have hBM12 : BM m₁ m₂ = 0 := hm₂_ker
      refine ⟨m₁, m₂, ?_, hBM12⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c 0 = 0 := by
        have h1 := congrArg (fun x => BM m₁ x) hc
        rw [map_zero] at h1
        have h1' : c 0 * BM m₁ m₁ + c 1 * BM m₁ m₂ = 0 := by
          simpa [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul] using h1
        rw [hBM12, mul_zero, add_zero] at h1'
        exact (mul_eq_zero.1 h1').resolve_right hm₁_diag
      have hc1 : c 1 = 0 := by
        have hc' : c 0 • m₁ + c 1 • m₂ = 0 := by simpa [Fin.sum_univ_two] using hc
        rw [hc0, zero_smul, zero_add] at hc'
        exact (smul_eq_zero.1 hc').resolve_right hm₂0
      intro i; fin_cases i <;> assumption
    have exists_hyp_of_symm : ∀ {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M]
        (BM : LinearMap.BilinForm K M), 3 ≤ Module.finrank K M → BM.IsSymm → BM.Nondegenerate →
        ∃ e f : M, LinearIndependent K ![e, f] ∧ BM e e = 0 ∧ BM f f = 0 := by
      intro M _ _ _ BM hdimM hsymm hndM
      let QM : QuadraticForm K M := LinearMap.BilinMap.toQuadraticMap BM
      have hQM_pol : ∀ x y : M, QuadraticMap.polarBilin QM x y = 2 * BM x y := fun x y => by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
        simp only [QM, LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply]
        rw [hsymm.eq y x]
        ring
      have hQM_nd : (QuadraticMap.polarBilin QM).Nondegenerate :=
        ⟨fun x hx => hndM.1 x fun y => (mul_eq_zero.1 ((hQM_pol x y).symm.trans (hx y))).resolve_left hp2,
         fun y hy => hndM.1 y fun x => by
           have := hy x
           rw [hQM_pol, hsymm.eq x y] at this
           exact (mul_eq_zero.1 this).resolve_left hp2⟩
      obtain ⟨e, f, hf0, hee, hff, hef⟩ := exists_hyperbolic_pair_quadratic QM hQM_nd hdimM
      have hBee : BM e e = 0 := hee
      have hBff : BM f f = 0 := hff
      have hBef : 2 * BM e f = 1 := by rw [← hQM_pol, hef]
      have hBef0 : BM e f ≠ 0 := fun h => by rw [h, mul_zero] at hBef; exact zero_ne_one hBef
      have he0 : e ≠ 0 := fun h => hBef0 (by rw [h, map_zero, LinearMap.zero_apply])
      refine ⟨e, f, ?_, hBee, hBff⟩
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc1 : c 1 = 0 := by
        have h1 := congrArg (fun x => BM e x) hc
        rw [map_zero] at h1
        have h1' : c 0 * BM e e + c 1 * BM e f = 0 := by
          simpa [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul] using h1
        rw [hBee, mul_zero, zero_add] at h1'
        exact (mul_eq_zero.1 h1').resolve_right hBef0
      have hc0 : c 0 = 0 := by
        have hc' : c 0 • e + c 1 • f = 0 := by simpa [Fin.sum_univ_two] using hc
        rw [hc1, zero_smul, add_zero] at hc'
        exact (smul_eq_zero.1 hc').resolve_right he0
      intro i; fin_cases i <;> assumption
    rcases h3_or_3 with h3A | h3B
    · obtain ⟨eA, fA, hliA, hBAe, hBAf⟩ := exists_hyp_of_symm BA h3A hBA_symm hBA_nd
      obtain ⟨b₁, b₂, hliB, hBB12⟩ := exists_orth_li_of_symm BB hdimB hBB_symm hBB_nd
      exact h_pure_orth_to_rk2 eA fA b₁ b₂ hliA hliB
        (by rw [hQ_mul, hBAe, zero_mul]) (by rw [hQ_mul, hBAf, zero_mul])
        (by rw [hpol, hBB12, mul_zero])
    · obtain ⟨eB, fB, hliB, hBBe, hBBf⟩ := exists_hyp_of_symm BB h3B hBB_symm hBB_nd
      obtain ⟨a₁, a₂, hliA, hBA12⟩ := exists_orth_li_of_symm BA hdimA hBA_symm hBA_nd
      exact h_pure_orth_to_rk2 a₁ a₂ eB fB hliA hliB
        (by rw [hQ_mul, hBBe, mul_zero]) (by rw [hQ_mul, hBBf, mul_zero])
        (by rw [hpol, hBA12, mul_zero, zero_mul])

private lemma C5_smul_add_smul_not_mem {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite V] (hd2 : 2 ≤ Module.finrank K V) (K₀ : Subfield K) (V₀ : Submodule K₀ V)
    (hspan : Submodule.span K (V₀ : Set V) = ⊤)
    (hfin : Module.finrank K₀ V₀ = Module.finrank K V)
    {e z : V} (he : e ∈ V₀) (hz : z ∈ V₀) (hli : LinearIndependent K ![e, z])
    {α : K} (hα : α ∉ K₀) (c : Kˣ) :
    (c : K) • (e + α • z) ∉ V₀ := by
  classical
  haveI : Module.Finite K₀ V₀ := Module.finite_of_finrank_pos (by omega)
  let b₀ := Module.finBasis K₀ V₀
  let b_fun : Fin (Module.finrank K₀ V₀) → V := fun i => (b₀ i : V)
  have hspan_K : ⊤ ≤ Submodule.span K (Set.range b_fun) := by
    rw [← hspan]
    refine Submodule.span_le.2 fun v hv => ?_
    have h1 : (⟨v, hv⟩ : V₀) = ∑ i, b₀.repr ⟨v, hv⟩ i • b₀ i := (b₀.sum_repr ⟨v, hv⟩).symm
    have h1' := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, SetLike.val_smul] at h1'
    have h2 : v = ∑ i, ((b₀.repr ⟨v, hv⟩ i : K₀) : K) • b_fun i := h1'
    rw [h2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis (Fin (Module.finrank K₀ V₀)) K V :=
    basisOfTopLeSpanOfCardEqFinrank b_fun hspan_K (by rw [Fintype.card_fin, hfin])
  have hcoe_K : ∀ u (hu : u ∈ V₀) (i : Fin (Module.finrank K₀ V₀)),
      bK.repr u i = ((b₀.repr ⟨u, hu⟩ i : K₀) : K) := by
    intro u hu i
    have hsmul_coe : ∀ (a : K₀) (w : V), a • w = (a : K) • w := fun _ _ => rfl
    have h1 : (⟨u, hu⟩ : V₀) = ∑ j, b₀.repr ⟨u, hu⟩ j • b₀ j := (b₀.sum_repr ⟨u, hu⟩).symm
    have h1' := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, SetLike.val_smul, hsmul_coe] at h1'
    have h2 : u = ∑ j, ((b₀.repr ⟨u, hu⟩ j : K₀) : K) • bK j := by
      simpa only [coe_basisOfTopLeSpanOfCardEqFinrank, bK, b_fun] using h1'
    have h3 := congrArg (bK.coord i) h2
    simp only [Module.Basis.coord_apply, map_sum, map_smul, smul_eq_mul, bK.repr_self,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at h3
    exact h3
  let ce : Fin (Module.finrank K₀ V₀) → K₀ := fun i => b₀.repr ⟨e, he⟩ i
  let cz : Fin (Module.finrank K₀ V₀) → K₀ := fun i => b₀.repr ⟨z, hz⟩ i
  have he_ne0 : e ≠ 0 := fun h0 => by
    have := hli.ne_zero (0 : Fin 2)
    exact this h0
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, ce i₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    apply he_ne0
    have h1 : (⟨e, he⟩ : V₀) = ∑ i, ce i • b₀ i := (b₀.sum_repr ⟨e, he⟩).symm
    have h1' := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, SetLike.val_smul] at h1'
    have h2 : e = ∑ i, (ce i : K₀) • (b₀ i : V) := h1'
    rw [h2]; simp [hall]
  obtain ⟨i₂, hi₂⟩ : ∃ i₂, ce i₁ * cz i₂ - ce i₂ * cz i₁ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hcomb : ((ce i₁ : K₀) : K) • z + (-((cz i₁ : K₀) : K)) • e = 0 := by
      have h0 : ce i₁ • (⟨z, hz⟩ : V₀) - cz i₁ • (⟨e, he⟩ : V₀) = 0 := by
        apply b₀.repr.injective
        refine Finsupp.ext fun j => Subtype.ext ?_
        simp only [map_sub, map_smul, map_zero, Finsupp.coe_sub, Finsupp.coe_smul,
          Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply]
        have hj := hall j
        change ((ce i₁ * cz j - cz i₁ * ce j : K₀) : K) = 0
        have hj' : ce i₁ * cz j - cz i₁ * ce j = 0 := by linear_combination hj
        rw [hj', ZeroMemClass.coe_zero]
      have h0' := congrArg Subtype.val h0
      have hsmul_coe : ∀ (a : K₀) (w : V), a • w = (a : K) • w := fun _ _ => rfl
      simpa only [sub_eq_add_neg, Submodule.coe_add, Submodule.coe_neg,
        SetLike.val_smul, ZeroMemClass.coe_zero, hsmul_coe, neg_smul] using h0'
    have h0' := (Fintype.linearIndependent_iff.1 hli)
        (![(-((cz i₁ : K₀) : K)), ((ce i₁ : K₀) : K)])
        (by simpa [Fin.sum_univ_two, add_comm] using hcomb) 1
    exact hi₁ (Subtype.ext (by simpa using h0'))
  intro hv_mem
  let cw : Fin (Module.finrank K₀ V₀) → K₀ := fun i => b₀.repr ⟨(c : K) • (e + α • z), hv_mem⟩ i
  have heq_coord : ∀ i, (c : K) * (ce i : K) + ((c : K) * α) * (cz i : K) = (cw i : K) := by
    intro i
    have hL : bK.repr ((c : K) • (e + α • z)) i = (cw i : K) := hcoe_K _ hv_mem i
    have hR : bK.repr ((c : K) • (e + α • z)) i =
        (c : K) * (ce i : K) + ((c : K) * α) * (cz i : K) := by
      rw [smul_add, map_add, map_smul, map_smul, map_smul, smul_smul, Finsupp.coe_add,
        Finsupp.coe_smul, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hcoe_K e he i, hcoe_K z hz i]
    exact hR.symm.trans hL
  let det₀ : K₀ := ce i₁ * cz i₂ - ce i₂ * cz i₁
  have hdet0 : (det₀ : K) ≠ 0 := by exact_mod_cast hi₂
  have hdet0' : (ce i₁ : K) * (cz i₂ : K) - (ce i₂ : K) * (cz i₁ : K) ≠ 0 := by exact_mod_cast hi₂
  have hc_in : (c : K) = (((cw i₁ * cz i₂ - cw i₂ * cz i₁) * det₀⁻¹ : K₀) : K) := by
    apply mul_right_cancel₀ hdet0
    have h1 := heq_coord i₁
    have h2 := heq_coord i₂
    push_cast [det₀]
    rw [inv_mul_cancel_right₀ hdet0']
    linear_combination (cz i₂ : K) * h1 - (cz i₁ : K) * h2
  have hcα_in : (c : K) * α = (((ce i₁ * cw i₂ - ce i₂ * cw i₁) * det₀⁻¹ : K₀) : K) := by
    apply mul_right_cancel₀ hdet0
    have h1 := heq_coord i₁
    have h2 := heq_coord i₂
    push_cast [det₀]
    rw [inv_mul_cancel_right₀ hdet0']
    linear_combination (ce i₁ : K) * h2 - (ce i₂ : K) * h1
  let c₀ : K₀ := (cw i₁ * cz i₂ - cw i₂ * cz i₁) * det₀⁻¹
  let d₀ : K₀ := (ce i₁ * cw i₂ - ce i₂ * cw i₁) * det₀⁻¹
  have hα_in : α = ((c₀⁻¹ * d₀ : K₀) : K) := by
    have hc_eq : (c : K) = (c₀ : K) := hc_in
    have hca_eq : (c : K) * α = (d₀ : K) := hcα_in
    have hc₀0 : (c₀ : K) ≠ 0 := hc_eq ▸ c.ne_zero
    push_cast
    calc α = (c₀ : K)⁻¹ * ((c₀ : K) * α) := by rw [← mul_assoc, inv_mul_cancel₀ hc₀0, one_mul]
      _ = (c₀ : K)⁻¹ * (d₀ : K) := by rw [← hc_eq, hca_eq]
  exact hα (hα_in ▸ (c₀⁻¹ * d₀).2)

private lemma not_isPreprimitive_of_C5_PG {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Finite V] [Nontrivial V] (hd2 : 2 ≤ Module.finrank K V)
    {H : Subgroup (Perm (ℙ K V))} (hH : H ≤ PGammaL K V)
    (hC5 : IsAschbacherC5 (K := K) ((H.comap (projHom K V)).map (GammaL K V).subtype)) :
    ¬ IsPreprimitive H (ℙ K V) := by
  classical
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨K₀, V₀, hK₀_ne, hspan, hfin, hstab⟩ := hC5
  let S_sub : Set (ℙ K V) := {P : ℙ K V | ∃ c : Kˣ, (c : K) • P.rep ∈ V₀}
  have hS_inv : ∀ π ∈ H, ∀ P ∈ S_sub, π P ∈ S_sub := by
    intro π hπH P ⟨c, hcV₀⟩
    have hlift : (G₀.subgroupOf (GammaL K V)).map (projHom K V) = H := by
      have hsub : G₀.subgroupOf (GammaL K V) = H.comap (projHom K V) := by
        ext x; simp [G₀, Subgroup.mem_subgroupOf, Subgroup.mem_map]
      rw [hsub, Subgroup.map_comap_eq, ← @PGammaL_eq_range K V _ _ _, inf_of_le_right hH]
    obtain ⟨g, hgG₀, rfl⟩ := hlift ▸ hπH
    obtain ⟨σ, _, hsmul⟩ := g.2
    obtain ⟨c₁, hc₁⟩ := hstab g.1 hgG₀
    obtain ⟨k, hk⟩ := projPerm_rep_smul g P
    have hmem : g.1 ((c : K) • P.rep) ∈ g.1 '' (V₀ : Set V) := ⟨(c : K) • P.rep, hcV₀, rfl⟩
    rw [hc₁] at hmem
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := hmem
    have hσc0 : σ (c : K) ≠ 0 := by rw [ne_eq, map_eq_zero]; exact c.ne_zero
    let u : Kˣ := Units.mk0 ((c₁ : K)⁻¹ * σ (c : K) * (k : K)⁻¹)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero c₁.ne_zero) hσc0) (inv_ne_zero k.ne_zero))
    refine ⟨u, ?_⟩
    change (u : K) • (projHom K V g P).rep ∈ V₀
    rw [hk]
    have heq : (u : K) • ((k : K) • g.1 P.rep) = v₀ := by
      dsimp [u]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ k.ne_zero, mul_one, mul_smul,
        ← hsmul (c : K) P.rep, ← hv₀_eq, smul_smul, inv_mul_cancel₀ c₁.ne_zero, one_smul]
    rw [heq]
    exact hv₀
  haveI : Module.Finite K₀ V₀ := Module.finite_of_finrank_pos (by omega)
  let b₀ := Module.finBasis K₀ V₀
  let i₀ : Fin (Module.finrank K₀ V₀) := ⟨0, by omega⟩
  let i₁ : Fin (Module.finrank K₀ V₀) := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let e : V := b₀ i₀
  let z : V := b₀ i₁
  have heV₀ : e ∈ V₀ := (b₀ i₀).2
  have hzV₀ : z ∈ V₀ := (b₀ i₁).2
  have he0 : e ≠ 0 := fun h => (b₀.ne_zero i₀) (Subtype.ext h)
  have hp₁_mem : Projectivization.mk K e he0 ∈ S_sub := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e he0
    exact ⟨c⁻¹, by rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]; exact heV₀⟩
  let b_fun : Fin (Module.finrank K₀ V₀) → V := fun i => (b₀ i : V)
  have hspan_K : ⊤ ≤ Submodule.span K (Set.range b_fun) := by
    rw [← hspan]
    refine Submodule.span_le.2 fun v hv => ?_
    have h1 : (⟨v, hv⟩ : V₀) = ∑ i, b₀.repr ⟨v, hv⟩ i • b₀ i := (b₀.sum_repr ⟨v, hv⟩).symm
    have h1' := congrArg Subtype.val h1
    simp only [Submodule.coe_sum, SetLike.val_smul] at h1'
    have h2 : v = ∑ i, ((b₀.repr ⟨v, hv⟩ i : K₀) : K) • b_fun i := h1'
    rw [h2]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bK : Module.Basis (Fin (Module.finrank K₀ V₀)) K V :=
    basisOfTopLeSpanOfCardEqFinrank b_fun hspan_K (by rw [Fintype.card_fin, hfin])
  have hli : LinearIndependent K ![e, z] := by
    have hcomp : ![e, z] = bK ∘ ![i₀, i₁] := by
      ext k; fin_cases k <;> simp [bK, coe_basisOfTopLeSpanOfCardEqFinrank, b_fun, e, z]
    rw [hcomp]
    exact bK.linearIndependent.comp _ (fun x y h => by
      fin_cases x <;> fin_cases y <;> simp at h ⊢
      · exact absurd h hi₀₁
      · exact absurd h.symm hi₀₁)
  obtain ⟨α, hα⟩ : ∃ α : K, α ∉ K₀ := by
    by_contra hall
    push Not at hall
    apply hK₀_ne
    rw [eq_top_iff]
    intro x _; exact hall x
  let w : V := e + α • z
  have hw0 : w ≠ 0 := fun h0 => by
    have hcomb : (1 : K) • e + α • z = 0 := by simpa [w] using h0
    have := (Fintype.linearIndependent_iff.1 hli) ![1, α]
      (by simpa [Fin.sum_univ_two] using hcomb) 0
    exact one_ne_zero this
  have hp₂_nmem : Projectivization.mk K w hw0 ∉ S_sub := by
    rintro ⟨c, hcV₀⟩
    obtain ⟨k, hk⟩ := rep_mk_smul (K := K) w hw0
    rw [hk, smul_smul] at hcV₀
    exact C5_smul_add_smul_not_mem hd2 K₀ V₀ hspan hfin heV₀ hzV₀ hli hα (c * k) hcV₀
  exact not_isPreprimitive_of_preserves_subset S_sub ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private lemma finiteField_subfield_aut_mem {p f : ℕ} [Fact p.Prime] (hf : 1 ≤ f)
    (K₀ : Subfield (GaloisField p f)) (σ : GaloisField p f ≃+* GaloisField p f)
    {x : GaloisField p f} (hx : x ∈ K₀) : σ x ∈ K₀ := by
  classical
  haveI : Fintype (GaloisField p f) := Fintype.ofFinite _
  haveI : Fintype K₀ := Fintype.ofFinite K₀
  obtain ⟨f₀, hf₀, _, _, hcard, _⟩ := subfield_card_galoisField hf K₀
  have hpow : x ^ (p ^ f₀) = x := by
    have h1 : (⟨x, hx⟩ : K₀) ^ Fintype.card K₀ = ⟨x, hx⟩ := FiniteField.pow_card (⟨x, hx⟩ : K₀)
    rw [← Nat.card_eq_fintype_card, hcard] at h1
    exact congrArg Subtype.val h1
  have hpow_σ : (σ x) ^ (p ^ f₀) = σ x := by
    rw [← map_pow, hpow]
  have hdeg : 1 < p ^ f₀ := by
    have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
    calc 1 < 2 := by norm_num
      _ ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ f₀ := Nat.pow_le_pow_right (by omega) hf₀
  let P : Polynomial (GaloisField p f) := Polynomial.X ^ (p ^ f₀) - Polynomial.X
  have hP0 : P ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun q : Polynomial (GaloisField p f) => q.coeff (p ^ f₀)) h0
    simp only [P, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_left,
      Polynomial.coeff_X, if_neg (by omega : 1 ≠ p ^ f₀), sub_zero,
      Polynomial.coeff_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hroots_sub : (K₀ : Set (GaloisField p f)) ⊆ (P.roots.toFinset : Set (GaloisField p f)) := by
    intro y hy
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X]
    have hy1 : (⟨y, hy⟩ : K₀) ^ Fintype.card K₀ = ⟨y, hy⟩ := FiniteField.pow_card (⟨y, hy⟩ : K₀)
    rw [← Nat.card_eq_fintype_card, hcard] at hy1
    have hy2 := congrArg Subtype.val hy1
    change y ^ (p ^ f₀) = y at hy2
    rw [hy2, sub_self]
  have hcard_roots : P.roots.toFinset.card ≤ p ^ f₀ := by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ ≤ p ^ f₀ := by
        dsimp [P]
        exact le_trans (Polynomial.natDegree_sub_le _ _)
          (max_le (Polynomial.natDegree_X_pow_le _) (Polynomial.natDegree_X_le.trans (by omega)))
  have hcard_K₀_fin : (Finset.univ.filter fun y : GaloisField p f => y ∈ K₀).card = p ^ f₀ := by
    have h1 : (Finset.univ.filter fun y : GaloisField p f => y ∈ K₀).card = Nat.card K₀ := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rwa [hcard] at h1
  have hsub_fin : (Finset.univ.filter fun y : GaloisField p f => y ∈ K₀) ⊆ P.roots.toFinset := by
    intro y hy
    exact hroots_sub (Finset.mem_filter.1 hy).2
  have heq_fin : P.roots.toFinset = Finset.univ.filter fun y : GaloisField p f => y ∈ K₀ :=
    (Finset.eq_of_subset_of_card_le hsub_fin (hcard_roots.trans hcard_K₀_fin.ge)).symm
  have hσ_root : σ x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_X_pow, Polynomial.eval_X, hpow_σ, sub_self]
  rw [heq_fin, Finset.mem_filter] at hσ_root
  exact hσ_root.2

private lemma not_isPreprimitive_of_C5U {p f d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p (2 * f))] (hf : 1 ≤ f) (hd9 : 9 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    {H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))))}
    (hH : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    {H_S : Subgroup (Perm {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hC5 : IsAschbacherC5U (K := GaloisField p (2 * f)) B
      ((H.comap (projHom (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))).map
        (GammaL (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))).subtype)) :
    ¬ IsPreprimitive H_S {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let S_pts := {P : ℙ K V // B P.rep P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨K₀, V₀, hK₀_ne, hspan, hfin, ⟨c₀, hc₀⟩, hstab⟩ := hC5
  have hfin_V : Module.finrank K V = d := Module.finrank_fin_fun _
  have hfin_pos : 0 < Module.finrank K₀ V₀ := by rw [hfin, hfin_V]; omega
  haveI : Module.Finite K₀ V₀ := Module.finite_of_finrank_pos hfin_pos
  let S_sub : Set S_pts := {P : S_pts | ∃ c : Kˣ, (c : K) • P.1.rep ∈ V₀}
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaUV K V B) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hS_inv : ∀ πs ∈ H_S, ∀ P ∈ S_sub, πs P ∈ S_sub := by
    intro πs hπs P ⟨c, hcV₀⟩
    obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
    have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V]; omega) hH_le_PG
    obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
    obtain ⟨τ, _, hsmul⟩ := g.2
    obtain ⟨c₁, hc₁⟩ := hstab g.1 hgG₀
    obtain ⟨k, hk⟩ := projPerm_rep_smul g P.1
    have hmem : g.1 ((c : K) • P.1.rep) ∈ g.1 '' (V₀ : Set V) := ⟨(c : K) • P.1.rep, hcV₀, rfl⟩
    rw [hc₁] at hmem
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := hmem
    have hτc0 : τ (c : K) ≠ 0 := by rw [ne_eq, map_eq_zero]; exact c.ne_zero
    let u : Kˣ := Units.mk0 ((c₁ : K)⁻¹ * τ (c : K) * (k : K)⁻¹)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero c₁.ne_zero) hτc0) (inv_ne_zero k.ne_zero))
    refine ⟨u, ?_⟩
    change (u : K) • (πs P).1.rep ∈ V₀
    rw [hπ_eq P, hk]
    have heq : (u : K) • ((k : K) • g.1 P.1.rep) = v₀ := by
      dsimp [u]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ k.ne_zero, mul_one, mul_smul,
        ← hsmul (c : K) P.1.rep, ← hv₀_eq, smul_smul, inv_mul_cancel₀ c₁.ne_zero, one_smul]
    rw [heq]
    exact hv₀
  have h_iso_sub : ∀ (U : Submodule K₀ V), U ≤ V₀ → 3 ≤ Module.finrank K₀ U →
      ∃ u ∈ U, u ≠ 0 ∧ B u u = 0 := by
    intro U hUV₀ hU3
    by_cases hex : ∃ u ∈ U, u ≠ 0 ∧ B u u = 0
    · exact hex
    · push Not at hex
      have hUne : U ≠ ⊥ := fun h => by rw [h, finrank_bot] at hU3; omega
      obtain ⟨u₀, hu₀U, hu₀0⟩ := (Submodule.ne_bot_iff _).1 hUne
      have hBu₀ : B u₀ u₀ ≠ 0 := hex u₀ hu₀U hu₀0
      let a₀ : K := B u₀ u₀
      have ha₀_K₀ : (c₀ : K) * a₀ ∈ K₀ := hc₀ u₀ (hUV₀ hu₀U) u₀ (hUV₀ hu₀U)
      have ha₀0 : (c₀ : K) * a₀ ≠ 0 := mul_ne_zero c₀.ne_zero hBu₀
      let B₁ : U → U → K₀ := fun x y =>
        ⟨a₀⁻¹ * B x.1 y.1, by
          have h1 : a₀⁻¹ * B x.1 y.1 = ((c₀ : K) * a₀)⁻¹ * ((c₀ : K) * B x.1 y.1) := by
            field_simp [c₀.ne_zero, hBu₀]
          rw [h1]
          exact K₀.mul_mem (K₀.inv_mem ha₀_K₀) (hc₀ x.1 (hUV₀ x.2) y.1 (hUV₀ y.2))⟩
      have hσ_mem : ∀ x : K₀, σ (x : K) ∈ K₀ := fun x =>
        finiteField_subfield_aut_mem (by omega) K₀ σ x.2
      let σ₀ : K₀ ≃+* K₀ :=
        { toFun := fun x => ⟨σ x.1, hσ_mem x⟩
          invFun := fun x => ⟨σ x.1, hσ_mem x⟩
          left_inv := fun x => Subtype.ext (by
            have h := σ.symm_apply_apply x.1
            rwa [hσ] at h)
          right_inv := fun x => Subtype.ext (by
            have h := σ.apply_symm_apply x.1
            rwa [hσ] at h)
          map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
          map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1) }
      have hB₁_add : ∀ x y z : U, B₁ x (y + z) = B₁ x y + B₁ x z := fun x y z =>
        Subtype.ext (by dsimp [B₁]; rw [hB.1, mul_add])
      have hB₁_smul : ∀ (k : K₀) (x y : U), B₁ x (k • y) = k * B₁ x y := fun k x y =>
        Subtype.ext (by
          dsimp [B₁]
          change a₀⁻¹ * B x.1 ((k : K) • y.1) = (k : K) * (a₀⁻¹ * B x.1 y.1)
          rw [hB.2.1]; ring)
      have hB₁_symm : ∀ x y : U, B₁ y x = σ₀ (B₁ x y) := fun x y =>
        Subtype.ext (by
          dsimp [B₁, σ₀]
          rw [map_mul, map_inv₀, hermitian_self_fixed hB, hB.2.2.1])
      haveI : Fintype K₀ := Fintype.ofFinite K₀
      haveI : Module.Finite K₀ U := Module.Finite.of_injective U.subtype Subtype.coe_injective
      by_cases hσ₀_id : σ₀ = RingEquiv.refl K₀
      · have hσ₀_fix : ∀ k : K₀, σ₀ k = k := fun k => congrArg (fun e => e k) hσ₀_id
        let B₁_lin : LinearMap.BilinForm K₀ U :=
          LinearMap.mk₂ K₀ B₁
            (fun x y z => by rw [hB₁_symm, hB₁_add, map_add, ← hB₁_symm, ← hB₁_symm])
            (fun k x y => by rw [hB₁_symm, hB₁_smul, map_mul, hσ₀_fix, ← hB₁_symm, smul_eq_mul])
            hB₁_add
            (fun k x y => by rw [hB₁_smul, smul_eq_mul])
        let Q₀ : QuadraticForm K₀ U := LinearMap.BilinMap.toQuadraticMap B₁_lin
        obtain ⟨w, hw0, hQw⟩ := exists_ne_zero_quadratic_eq_zero Q₀ hU3
        have hBw : B w.1 w.1 = 0 := by
          have h1 : B₁ w w = 0 := hQw
          have h2 : a₀⁻¹ * B w.1 w.1 = 0 := congrArg Subtype.val h1
          exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hBu₀)
        exact absurd hBw (hex w.1 w.2 (fun h => hw0 (Subtype.ext h)))
      · have hnd_B₁ : ∀ x : U, (∀ y : U, B₁ x y = 0) → x = 0 := fun x hx => by
          by_contra hx0
          have hx' : B x.1 x.1 = 0 := by
            have h1 := congrArg Subtype.val (hx x)
            exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero hBu₀)
          exact hex x.1 x.2 (fun h => hx0 (Subtype.ext h)) hx'
        have hB₁_herm : IsHermitianForm σ₀ B₁ := ⟨hB₁_add, hB₁_smul, fun x y => hB₁_symm y x, hnd_B₁⟩
        have hσ₀_symm : σ₀.symm = σ₀ := RingEquiv.ext fun x => Subtype.ext rfl
        obtain ⟨w, hw0, hBw1⟩ := exists_ne_zero_hermitian_eq_zero hσ₀_symm hσ₀_id hB₁_herm
          (by omega : 2 ≤ Module.finrank K₀ U)
        have hBw : B w.1 w.1 = 0 := by
          have h2 : a₀⁻¹ * B w.1 w.1 = 0 := congrArg Subtype.val hBw1
          exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hBu₀)
        exact absurd hBw (hex w.1 w.2 (fun h => hw0 (Subtype.ext h)))
  obtain ⟨e, heV₀, he0, hBe⟩ := h_iso_sub V₀ le_rfl (by rw [hfin, hfin_V]; omega)
  have hf₀_ex : ∃ f₀ ∈ V₀, B e f₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hall_V : ∀ v : V, B e v = 0 := fun v => by
      have hv_span : v ∈ Submodule.span K (V₀ : Set V) := hspan ▸ Submodule.mem_top
      induction hv_span using Submodule.span_induction with
      | mem x hx => exact hall x hx
      | zero => exact hermitian_zero_right hB e
      | add x y _ _ ihx ihy => rw [hB.1, ihx, ihy, add_zero]
      | smul a x _ ih => rw [hB.2.1, ih, mul_zero]
    exact he0 (hB.2.2.2 e hall_V)
  obtain ⟨f₀, hf₀V₀, hBef₀⟩ := hf₀_ex
  let φ : V₀ →ₗ[K₀] (K₀ × K₀) :=
    { toFun := fun v =>
        (⟨(c₀ : K) * B e v.1, hc₀ e heV₀ v.1 v.2⟩, ⟨(c₀ : K) * B f₀ v.1, hc₀ f₀ hf₀V₀ v.1 v.2⟩)
      map_add' := fun u v => by ext <;> simp [hB.1, mul_add]
      map_smul' := fun k u => by
        ext
        · change (c₀ : K) * B e ((k : K) • u.1) = (k : K) * ((c₀ : K) * B e u.1)
          rw [hB.2.1]; ring
        · change (c₀ : K) * B f₀ ((k : K) • u.1) = (k : K) * ((c₀ : K) * B f₀ u.1)
          rw [hB.2.1]; ring }
  have hker_dim : 3 ≤ Module.finrank K₀ (LinearMap.ker φ) := by
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank K₀ (LinearMap.range φ) ≤ 2 := by
      calc Module.finrank K₀ (LinearMap.range φ) ≤ Module.finrank K₀ (K₀ × K₀) := Submodule.finrank_le _
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    rw [hfin, hfin_V] at hrk
    omega
  let U_ker : Submodule K₀ V := (LinearMap.ker φ).map V₀.subtype
  have hU_ker_le : U_ker ≤ V₀ := by rintro v ⟨⟨v, hv⟩, -, rfl⟩; exact hv
  have hU_ker_dim : 3 ≤ Module.finrank K₀ U_ker := by
    rw [Submodule.finrank_map_subtype_eq]
    exact hker_dim
  obtain ⟨z₁, hzU_ker, hz₁0, hBz₁⟩ := h_iso_sub U_ker hU_ker_le hU_ker_dim
  obtain ⟨⟨z, hzV₀⟩, hz_ker, hz_eq⟩ := hzU_ker
  have hz0 : z ≠ 0 := fun h => hz₁0 (h ▸ hz_eq.symm)
  have hBez : B e z = 0 := by
    have h1 := congrArg (fun p : K₀ × K₀ => (p.1 : K)) hz_ker
    change (c₀ : K) * B e z = 0 at h1
    exact (mul_eq_zero.1 h1).resolve_left c₀.ne_zero
  have hBf₀z : B f₀ z = 0 := by
    have h1 := congrArg (fun p : K₀ × K₀ => (p.2 : K)) hz_ker
    change (c₀ : K) * B f₀ z = 0 at h1
    exact (mul_eq_zero.1 h1).resolve_left c₀.ne_zero
  have hBz : B z z = 0 := by change z = z₁ at hz_eq; rw [hz_eq]; exact hBz₁
  have hli : LinearIndependent K ![e, z] := by
    rw [Fintype.linearIndependent_iff]
    intro k hk
    have hk0 : k 0 = 0 := by
      have h1 := congrArg (fun x => B f₀ x) hk
      rw [hermitian_zero_right hB] at h1
      have h1' : k 0 * B f₀ e + k 1 * B f₀ z = 0 := by
        simpa [Fin.sum_univ_two, hB.1, hB.2.1] using h1
      have hBf₀e : B f₀ e ≠ 0 := fun h => hBef₀ (by rw [hB.2.2.1, h, map_zero])
      rw [hBf₀z, mul_zero, add_zero] at h1'
      exact (mul_eq_zero.1 h1').resolve_right hBf₀e
    have hk1 : k 1 = 0 := by
      have hk' : k 0 • e + k 1 • z = 0 := by simpa [Fin.sum_univ_two] using hk
      rw [hk0, zero_smul, zero_add] at hk'
      exact (smul_eq_zero.1 hk').resolve_right hz0
    exact fun i => match i with
      | ⟨0, _⟩ => hk0
      | ⟨1, _⟩ => hk1
  obtain ⟨α, hα⟩ : ∃ α : K, α ∉ K₀ := by
    by_contra hall; push Not at hall; apply hK₀_ne; rw [eq_top_iff]; intro x _; exact hall x
  let w : V := e + α • z
  have hw0 : w ≠ 0 := fun h0 => by
    have hcomb : (1 : K) • e + α • z = 0 := by simpa [w] using h0
    exact one_ne_zero ((Fintype.linearIndependent_iff.1 hli) ![1, α]
      (by simpa [Fin.sum_univ_two] using hcomb) 0)
  have hBw : B w w = 0 := by
    dsimp [w]
    have hBze : B z e = 0 := by rw [hB.2.2.1, hBez, map_zero]
    rw [hB.1, hermitian_add_left hB, hermitian_add_left hB, hBe, hB.2.1, hBez, mul_zero,
      hermitian_smul_left hB, hBze, mul_zero, hermitian_smul_left hB, hB.2.1, hBz, mul_zero,
      mul_zero, add_zero, zero_add]
  have hBe' : B (Projectivization.mk K e he0).rep (Projectivization.mk K e he0).rep = 0 := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e he0
    rw [hc, hermitian_smul_left hB, hB.2.1, hBe, mul_zero, mul_zero]
  have hp₁_mem : (⟨Projectivization.mk K e he0, hBe'⟩ : S_pts) ∈ S_sub := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e he0
    exact ⟨c⁻¹, by rw [hc, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]; exact heV₀⟩
  have hBw' : B (Projectivization.mk K w hw0).rep (Projectivization.mk K w hw0).rep = 0 := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w hw0
    rw [hc, hermitian_smul_left hB, hB.2.1, hBw, mul_zero, mul_zero]
  have hp₂_nmem : (⟨Projectivization.mk K w hw0, hBw'⟩ : S_pts) ∉ S_sub := by
    rintro ⟨c, hcV₀⟩
    obtain ⟨k, hk⟩ := rep_mk_smul (K := K) w hw0
    rw [hk, smul_smul] at hcV₀
    exact C5_smul_add_smul_not_mem (by rw [hfin_V]; omega) K₀ V₀ hspan hfin heV₀ hzV₀ hli hα
      (c * k) hcV₀
  exact not_isPreprimitive_of_preserves_subset S_sub ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private lemma C5O_isotropic_perp_pair {K V : Type*} [Field K] [Fintype K]
    [AddCommGroup V] [Module K V] [Module.Finite K V]
    (Q : QuadraticForm K V) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (K₀ : Subfield K) (V₀ : Submodule K₀ V)
    (hspan : Submodule.span K (V₀ : Set V) = ⊤)
    (hfin : Module.finrank K₀ V₀ = Module.finrank K V)
    (hdim5 : 5 ≤ Module.finrank K V)
    (c₀ : Kˣ) (hc₀ : ∀ v ∈ V₀, (c₀ : K) * Q v ∈ K₀) :
    ∃ e z : V, e ∈ V₀ ∧ z ∈ V₀ ∧ e ≠ 0 ∧ z ≠ 0 ∧
      Q e = 0 ∧ Q z = 0 ∧ QuadraticMap.polarBilin Q e z = 0 ∧ LinearIndependent K ![e, z] := by
  classical
  have hfin_pos : 0 < Module.finrank K₀ V₀ := by rw [hfin]; omega
  haveI : Module.Finite K₀ V₀ := Module.finite_of_finrank_pos hfin_pos
  haveI : Fintype K₀ := Fintype.ofFinite K₀
  let Q₀ : QuadraticForm K₀ V₀ :=
    { toFun := fun v => ⟨(c₀ : K) * Q v.1, hc₀ v.1 v.2⟩
      toFun_smul := fun k v => Subtype.ext (by
        change (c₀ : K) * Q ((k : K) • v.1) = (k : K) * (k : K) * ((c₀ : K) * Q v.1)
        rw [QuadraticMap.map_smul, smul_eq_mul]; ring)
      exists_companion' := by
        refine ⟨LinearMap.mk₂ K₀ (fun u v => ⟨(c₀ : K) * QuadraticMap.polarBilin Q u.1 v.1, by
            have h1 : (c₀ : K) * QuadraticMap.polarBilin Q u.1 v.1 =
                (c₀ : K) * Q (u.1 + v.1) - (c₀ : K) * Q u.1 - (c₀ : K) * Q v.1 := by
              rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]; ring
            rw [h1]
            exact K₀.sub_mem (K₀.sub_mem (hc₀ _ (V₀.add_mem u.2 v.2)) (hc₀ _ u.2)) (hc₀ _ v.2)⟩)
          (fun x y z => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q (x.1 + y.1) z.1 = _
            rw [map_add, LinearMap.add_apply, mul_add]; rfl))
          (fun k x y => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q ((k : K) • x.1) y.1 =
              (k : K) * ((c₀ : K) * QuadraticMap.polarBilin Q x.1 y.1)
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring))
          (fun x y z => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q x.1 (y.1 + z.1) = _
            rw [map_add, mul_add]; rfl))
          (fun k x y => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q x.1 ((k : K) • y.1) =
              (k : K) * ((c₀ : K) * QuadraticMap.polarBilin Q x.1 y.1)
            rw [map_smul, smul_eq_mul]; ring)),
          fun u v => Subtype.ext (by
            change (c₀ : K) * Q (u.1 + v.1) =
              (c₀ : K) * Q u.1 + (c₀ : K) * Q v.1 + (c₀ : K) * QuadraticMap.polarBilin Q u.1 v.1
            rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply]; ring)⟩ }
  obtain ⟨e₀, he₀0, hQ₀e⟩ := exists_ne_zero_quadratic_eq_zero Q₀ (by rw [hfin]; omega)
  let e : V := e₀.1
  have heV₀ : e ∈ V₀ := e₀.2
  have he0 : e ≠ 0 := fun h => he₀0 (Subtype.ext h)
  have hQe : Q e = 0 := by
    have h1 : (c₀ : K) * Q e = 0 := congrArg Subtype.val hQ₀e
    exact (mul_eq_zero.1 h1).resolve_left c₀.ne_zero
  have hf₀_ex : ∃ f₀ ∈ V₀, QuadraticMap.polarBilin Q e f₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hall_V : ∀ v : V, QuadraticMap.polarBilin Q e v = 0 := fun v => by
      have hv_span : v ∈ Submodule.span K (V₀ : Set V) := hspan ▸ Submodule.mem_top
      induction hv_span using Submodule.span_induction with
      | mem x hx => exact hall x hx
      | zero => exact map_zero _
      | add x y _ _ ihx ihy => rw [map_add, ihx, ihy, add_zero]
      | smul a x _ ih => rw [map_smul, smul_eq_mul, ih, mul_zero]
    exact he0 (hQ.1 e hall_V)
  obtain ⟨f₀, hf₀V₀, hBef₀⟩ := hf₀_ex
  have hpol_K₀ : ∀ u ∈ V₀, ∀ v ∈ V₀, (c₀ : K) * QuadraticMap.polarBilin Q u v ∈ K₀ := fun u hu v hv => by
    have h1 : (c₀ : K) * QuadraticMap.polarBilin Q u v =
        (c₀ : K) * Q (u + v) - (c₀ : K) * Q u - (c₀ : K) * Q v := by
      rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]; ring
    rw [h1]
    exact K₀.sub_mem (K₀.sub_mem (hc₀ _ (V₀.add_mem hu hv)) (hc₀ _ hu)) (hc₀ _ hv)
  let φ : V₀ →ₗ[K₀] (K₀ × K₀) :=
    { toFun := fun v =>
        (⟨(c₀ : K) * QuadraticMap.polarBilin Q e v.1, hpol_K₀ e heV₀ v.1 v.2⟩,
         ⟨(c₀ : K) * QuadraticMap.polarBilin Q f₀ v.1, hpol_K₀ f₀ hf₀V₀ v.1 v.2⟩)
      map_add' := fun u v => by ext <;> simp [map_add, mul_add]
      map_smul' := fun k u => by
        ext
        · change (c₀ : K) * QuadraticMap.polarBilin Q e ((k : K) • u.1) =
            (k : K) * ((c₀ : K) * QuadraticMap.polarBilin Q e u.1)
          rw [map_smul, smul_eq_mul]; ring
        · change (c₀ : K) * QuadraticMap.polarBilin Q f₀ ((k : K) • u.1) =
            (k : K) * ((c₀ : K) * QuadraticMap.polarBilin Q f₀ u.1)
          rw [map_smul, smul_eq_mul]; ring }
  let U_ker : Submodule K₀ V := (LinearMap.ker φ).map V₀.subtype
  have hU_ker_le : U_ker ≤ V₀ := Submodule.map_subtype_le V₀ (LinearMap.ker φ)
  have hker_dim : 3 ≤ Module.finrank K₀ U_ker := by
    have heq : Module.finrank K₀ U_ker = Module.finrank K₀ (LinearMap.ker φ) :=
      LinearEquiv.finrank_eq
        (Submodule.equivMapOfInjective V₀.subtype Subtype.coe_injective (LinearMap.ker φ)).symm
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hrg : Module.finrank K₀ (LinearMap.range φ) ≤ 2 := by
      calc Module.finrank K₀ (LinearMap.range φ) ≤ Module.finrank K₀ (K₀ × K₀) := Submodule.finrank_le _
        _ = 2 := by rw [Module.finrank_prod, Module.finrank_self]
    rw [hfin] at hrk
    omega
  let Q_ker : QuadraticForm K₀ U_ker :=
    { toFun := fun v => ⟨(c₀ : K) * Q v.1, hc₀ v.1 (hU_ker_le v.2)⟩
      toFun_smul := fun k v => Subtype.ext (by
        change (c₀ : K) * Q ((k : K) • v.1) = (k : K) * (k : K) * ((c₀ : K) * Q v.1)
        rw [QuadraticMap.map_smul, smul_eq_mul]; ring)
      exists_companion' := by
        refine ⟨LinearMap.mk₂ K₀ (fun u v => ⟨(c₀ : K) * QuadraticMap.polarBilin Q u.1 v.1,
            hpol_K₀ u.1 (hU_ker_le u.2) v.1 (hU_ker_le v.2)⟩)
          (fun x y z => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q (x.1 + y.1) z.1 = _
            rw [map_add, LinearMap.add_apply, mul_add]; rfl))
          (fun k x y => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q ((k : K) • x.1) y.1 =
              (k : K) * ((c₀ : K) * QuadraticMap.polarBilin Q x.1 y.1)
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; ring))
          (fun x y z => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q x.1 (y.1 + z.1) = _
            rw [map_add, mul_add]; rfl))
          (fun k x y => Subtype.ext (by
            change (c₀ : K) * QuadraticMap.polarBilin Q x.1 ((k : K) • y.1) =
              (k : K) * ((c₀ : K) * QuadraticMap.polarBilin Q x.1 y.1)
            rw [map_smul, smul_eq_mul]; ring)),
          fun u v => Subtype.ext (by
            change (c₀ : K) * Q (u.1 + v.1) =
              (c₀ : K) * Q u.1 + (c₀ : K) * Q v.1 + (c₀ : K) * QuadraticMap.polarBilin Q u.1 v.1
            rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply]; ring)⟩ }
  let f_U_V₀ : U_ker →ₗ[K₀] V₀ :=
    { toFun := fun x => ⟨x.1, hU_ker_le x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  haveI : Module.Finite K₀ U_ker :=
    Module.Finite.of_injective f_U_V₀ (fun _ _ h => Subtype.ext (congrArg (Subtype.val : V₀ → V) h))
  obtain ⟨z₀, hz₀0, hQ₀z⟩ := exists_ne_zero_quadratic_eq_zero Q_ker hker_dim
  let z : V := z₀.1
  have hzV₀ : z ∈ V₀ := hU_ker_le z₀.2
  have hz0 : z ≠ 0 := fun h => hz₀0 (Subtype.ext h)
  have hz_ker : ∃ z' ∈ LinearMap.ker φ, (z' : V₀).1 = z := by
    rcases (Submodule.mem_map).1 z₀.2 with ⟨z', hz', hzq⟩
    exact ⟨z', hz', hzq⟩
  obtain ⟨z', hz'ker, hz'eq⟩ := hz_ker
  have hBez : QuadraticMap.polarBilin Q e z = 0 := by
    have h1 := congrArg (fun p : K₀ × K₀ => (p.1 : K)) hz'ker
    change (c₀ : K) * QuadraticMap.polarBilin Q e z'.1 = 0 at h1
    rw [hz'eq] at h1
    exact (mul_eq_zero.1 h1).resolve_left c₀.ne_zero
  have hBf₀z : QuadraticMap.polarBilin Q f₀ z = 0 := by
    have h1 := congrArg (fun p : K₀ × K₀ => (p.2 : K)) hz'ker
    change (c₀ : K) * QuadraticMap.polarBilin Q f₀ z'.1 = 0 at h1
    rw [hz'eq] at h1
    exact (mul_eq_zero.1 h1).resolve_left c₀.ne_zero
  have hQz : Q z = 0 := by
    have h1 : (c₀ : K) * Q z = 0 := congrArg Subtype.val hQ₀z
    exact (mul_eq_zero.1 h1).resolve_left c₀.ne_zero
  have hli : LinearIndependent K ![e, z] := by
    rw [Fintype.linearIndependent_iff]
    intro k hk
    have hk0 : k 0 = 0 := by
      have h1 := congrArg (fun x => QuadraticMap.polarBilin Q f₀ x) hk
      rw [map_zero] at h1
      have h1' : k 0 * QuadraticMap.polarBilin Q f₀ e + k 1 * QuadraticMap.polarBilin Q f₀ z = 0 := by
        simpa [Fin.sum_univ_two, map_add, map_smul, smul_eq_mul] using h1
      have hBf₀e : QuadraticMap.polarBilin Q f₀ e ≠ 0 := fun h => hBef₀ (by
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm]
        exact h)
      rw [hBf₀z, mul_zero, add_zero] at h1'
      exact (mul_eq_zero.1 h1').resolve_right hBf₀e
    have hk1 : k 1 = 0 := by
      have hk' : k 0 • e + k 1 • z = 0 := by simpa [Fin.sum_univ_two] using hk
      rw [hk0, zero_smul, zero_add] at hk'
      exact (smul_eq_zero.1 hk').resolve_right hz0
    exact fun i => match i with
      | ⟨0, _⟩ => hk0
      | ⟨1, _⟩ => hk1
  exact ⟨e, z, heV₀, hzV₀, he0, hz0, hQe, hQz, hBez, hli⟩

private lemma not_isPreprimitive_of_C5O {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    {H_S : Subgroup (Perm {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hC5 : IsAschbacherC5O (K := GaloisField p e) Q
      ((H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
        (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype)) :
    ¬ IsPreprimitive H_S {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let S_pts := {P : ℙ K V // Q P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨K₀, V₀, hK₀_ne, hspan, hfin, ⟨c₀, hc₀⟩, hstab⟩ := hC5
  have hfin_V : Module.finrank K V = d := Module.finrank_fin_fun _
  let S_sub : Set S_pts := {P : S_pts | ∃ c : Kˣ, (c : K) • P.1.rep ∈ V₀}
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hS_inv : ∀ πs ∈ H_S, ∀ P ∈ S_sub, πs P ∈ S_sub := by
    intro πs hπs P ⟨c, hcV₀⟩
    obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
    have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V]; omega) hH_le_PG
    obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
    obtain ⟨τ, _, hsmul⟩ := g.2
    obtain ⟨c₁, hc₁⟩ := hstab g.1 hgG₀
    obtain ⟨k, hk⟩ := projPerm_rep_smul g P.1
    have hmem : g.1 ((c : K) • P.1.rep) ∈ g.1 '' (V₀ : Set V) := ⟨(c : K) • P.1.rep, hcV₀, rfl⟩
    rw [hc₁] at hmem
    obtain ⟨v₀, hv₀, hv₀_eq⟩ := hmem
    have hτc0 : τ (c : K) ≠ 0 := by rw [ne_eq, map_eq_zero]; exact c.ne_zero
    let u : Kˣ := Units.mk0 ((c₁ : K)⁻¹ * τ (c : K) * (k : K)⁻¹)
      (mul_ne_zero (mul_ne_zero (inv_ne_zero c₁.ne_zero) hτc0) (inv_ne_zero k.ne_zero))
    refine ⟨u, ?_⟩
    change (u : K) • (πs P).1.rep ∈ V₀
    rw [hπ_eq P, hk]
    have heq : (u : K) • ((k : K) • g.1 P.1.rep) = v₀ := by
      dsimp [u]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ k.ne_zero, mul_one, mul_smul,
        ← hsmul (c : K) P.1.rep, ← hv₀_eq, smul_smul, inv_mul_cancel₀ c₁.ne_zero, one_smul]
    rw [heq]
    exact hv₀
  obtain ⟨e, z, heV₀, hzV₀, he0, hz0, hQe, hQz, hBez, hli⟩ :=
    C5O_isotropic_perp_pair Q hQ K₀ V₀ hspan hfin (by rw [hfin_V]; omega) c₀ hc₀
  obtain ⟨α, hα⟩ : ∃ α : K, α ∉ K₀ := by
    by_contra hall; push Not at hall; apply hK₀_ne; rw [eq_top_iff]; intro x _; exact hall x
  let w : V := e + α • z
  have hw0 : w ≠ 0 := fun h0 => by
    have hcomb : (1 : K) • e + α • z = 0 := by simpa [w] using h0
    exact one_ne_zero ((Fintype.linearIndependent_iff.1 hli) ![1, α]
      (by simpa [Fin.sum_univ_two] using hcomb) 0)
  have hQw : Q w = 0 := by
    dsimp [w]
    rw [QuadraticMap.map_add Q, QuadraticMap.map_smul Q, hQe, hQz, smul_zero,
      ← QuadraticMap.polarBilin_apply_apply, LinearMap.map_smul, smul_eq_mul, hBez,
      mul_zero, add_zero, add_zero]
  obtain ⟨c_e, hc_e⟩ := rep_mk_smul (K := K) e he0
  have hQe' : Q (Projectivization.mk K e he0).rep = 0 := by
    rw [hc_e, QuadraticMap.map_smul, smul_eq_mul, hQe, mul_zero]
  have hp₁_mem : (⟨Projectivization.mk K e he0, hQe'⟩ : S_pts) ∈ S_sub := by
    refine ⟨c_e⁻¹, ?_⟩
    have hcc : ((c_e⁻¹ : Kˣ) : K) * (c_e : K) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have hp_eq := congrArg (fun v : V => ((c_e⁻¹ : Kˣ) : K) • v) hc_e
    rw [smul_smul, hcc, one_smul] at hp_eq
    change ((c_e⁻¹ : Kˣ) : K) • (Projectivization.mk K e he0).rep ∈ V₀
    rw [hp_eq]
    exact heV₀
  have hQw' : Q (Projectivization.mk K w hw0).rep = 0 := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w hw0
    rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQw, mul_zero]
  have hp₂_nmem : (⟨Projectivization.mk K w hw0, hQw'⟩ : S_pts) ∉ S_sub := by
    rintro ⟨c, hcV₀⟩
    obtain ⟨k, hk⟩ := rep_mk_smul (K := K) w hw0
    rw [hk, smul_smul] at hcV₀
    exact C5_smul_add_smul_not_mem (by rw [hfin_V]; omega) K₀ V₀ hspan hfin heV₀ hzV₀ hli hα
      (c * k) hcV₀
  exact not_isPreprimitive_of_preserves_subset S_sub ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private lemma card_C6_contra {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hC6 : IsAschbacherC6 p (K := GaloisField p e) d
      ((H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
        (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype)) :
    Nat.card H ≤ ((p ^ e) ^ (d - 2)) ^ 8 := by
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hG₀_sub : G₀ ≤ GammaL K V := by rintro g ⟨⟨g, hg⟩, -, rfl⟩; exact hg
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH
  obtain ⟨r, k, hr, _, hk, hdr, _, hproj⟩ := card_le_of_isAschbacherC6 he hG₀_sub hC6
  have hH_le : Nat.card H ≤ e * r ^ (4 * k * k + 2 * k) := by
    rw [← hlift.2]
    exact hproj (by omega)
  have hc6 : r ^ (4 * k * k + 2 * k) ≤ 2 ^ (6 * d) := by
    have h1 := c6_pow_bound hr.two_le hk (by rw [← hdr]; omega)
    rw [show 4 * k ^ 2 + 2 * k = 4 * k * k + 2 * k by ring, ← hdr] at h1
    exact h1
  have hpe2 : 2 ≤ p ^ e := by
    have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have he_le : e ≤ p ^ e := (le_prime_pow_sub_one (Fact.out (p := Nat.Prime p)).two_le he).trans
    (Nat.sub_le _ _)
  calc Nat.card H ≤ e * r ^ (4 * k * k + 2 * k) := hH_le
    _ ≤ p ^ e * 2 ^ (6 * d) := Nat.mul_le_mul he_le hc6
    _ ≤ p ^ e * (p ^ e) ^ (6 * d) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpe2 (6 * d))
    _ = (p ^ e) ^ (6 * d + 1) := by rw [← pow_succ']
    _ ≤ (p ^ e) ^ (8 * (d - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((p ^ e) ^ (d - 2)) ^ 8 := by rw [← pow_mul (p ^ e), mul_comm 8]

private lemma card_C7_contra {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hC7 : IsAschbacherC7 (K := GaloisField p e) d
      ((H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
        (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype)) :
    Nat.card H ≤ ((p ^ e) ^ (d - 2)) ^ 8 := by
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hG₀_sub : G₀ ≤ GammaL K V := by rintro g ⟨⟨g, hg⟩, -, rfl⟩; exact hg
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH
  obtain ⟨t, a₀, ht, ha₀, hda, hG₀_lt⟩ := card_le_of_isAschbacherC7 he hG₀_sub hC7
  have hcardK : Fintype.card K = p ^ e :=
    Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))
  have he_le : e ≤ Fintype.card K - 1 := by
    rw [hcardK]; exact le_prime_pow_sub_one (Fact.out (p := Nat.Prime p)).two_le he
  have hH_lt : Nat.card H < t.factorial * (p ^ e) ^ (t * (a₀ * a₀)) := by
    have hmul : e * Nat.card H < e * (t.factorial * (p ^ e) ^ (t * (a₀ * a₀))) := by
      calc e * Nat.card H ≤ (Fintype.card K - 1) * Nat.card H := Nat.mul_le_mul_right _ he_le
        _ = Nat.card G₀ := by dsimp only [G₀]; exact hlift.1.symm
        _ < e * t.factorial * (p ^ e) ^ (t * (a₀ * a₀)) := hG₀_lt
        _ = e * (t.factorial * (p ^ e) ^ (t * (a₀ * a₀))) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hpe2 : 2 ≤ p ^ e := by
    have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have htfact : t.factorial ≤ (p ^ e) ^ d := by
    have h1 := factorial_le_two_pow_two_pow t
    have h2 : 2 ^ t ≤ d := by
      calc 2 ^ t ≤ a₀ ^ t := Nat.pow_le_pow_left ha₀ t
        _ = d := hda
    have h3 : 2 ^ 2 ^ t ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) h2
    exact (h1.trans h3).trans (Nat.pow_le_pow_left hpe2 d)
  have hdim_bd : t * (a₀ * a₀) ≤ 2 * d := by
    have h1 := c7_dim_bound ha₀ ht
    simpa [sq, hda] using h1
  calc Nat.card H ≤ t.factorial * (p ^ e) ^ (t * (a₀ * a₀)) := hH_lt.le
    _ ≤ (p ^ e) ^ d * (p ^ e) ^ (2 * d) :=
      Nat.mul_le_mul htfact (Nat.pow_le_pow_right (by omega) hdim_bd)
    _ = (p ^ e) ^ (3 * d) := by rw [← pow_add]; congr 1; ring
    _ ≤ (p ^ e) ^ (8 * (d - 2)) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = ((p ^ e) ^ (d - 2)) ^ 8 := by rw [← pow_mul (p ^ e), mul_comm 8]

private lemma preservesC3FieldExt_or_card_contra {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (K' : Type) [Field K'] [Finite K'] [Algebra (GaloisField p e) K']
    [Module K' (Fin d → GaloisField p e)]
    [IsScalarTower (GaloisField p e) K' (Fin d → GaloisField p e)]
    {r : ℕ} (hr : r.Prime) (hdeg : Module.finrank (GaloisField p e) K' = r)
    (hG₀_L' : (H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
      (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype ≤
      GammaL K' (Fin d → GaloisField p e))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H) :
    PreservesC3FieldExt H := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Fintype K' := Fintype.ofFinite K'
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hfin_V : Module.finrank K V = d := Module.finrank_fin_fun _
  have hdim_mul : r * Module.finrank K' V = d := by
    have h := Module.finrank_mul_finrank K K' V
    rwa [hdeg, hfin_V] at h
  by_cases hdim1 : Module.finrank K' V ≤ 1
  · exfalso
    have hdim_eq1 : Module.finrank K' V = 1 := by
      have hpos : 0 < Module.finrank K' V := by
        by_contra h0
        have : Module.finrank K' V = 0 := by omega
        rw [this, mul_zero] at hdim_mul
        omega
      omega
    have hr_eq_d : r = d := by rw [hdim_eq1, mul_one] at hdim_mul; exact hdim_mul
    have hcardK : Fintype.card K = p ^ e :=
      Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))
    have hcardK' : Fintype.card K' = p ^ (e * d) := by
      have hnat : Nat.card K' = Nat.card K ^ Module.finrank K K' := Module.natCard_eq_pow_finrank
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hdeg, hr_eq_d, hcardK, ← pow_mul] at hnat
      exact hnat
    have hcard_GammaL' : Nat.card (GammaL K' V) ≤ (e * d) * (p ^ e) ^ d := by
      have h1 := card_GammaL_le_of_card_eq (p := p) (m := e * d) (d := 1) (Nat.mul_pos he (by omega))
        le_rfl K' V hdim_eq1 hcardK'
      rwa [mul_one, pow_one, pow_mul] at h1
    have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V]; omega) hH
    have hK_pos : 1 ≤ Fintype.card K - 1 := by
      have : 2 ≤ Fintype.card K := Fintype.one_lt_card
      omega
    have hpe2 : 2 ≤ p ^ e := by
      have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
    have hed : e * d ≤ (p ^ e) ^ (d + 1) := by
      have he_le : e ≤ p ^ e := (le_prime_pow_sub_one (Fact.out (p := Nat.Prime p)).two_le he).trans
        (Nat.sub_le _ _)
      have hd_le : d ≤ (p ^ e) ^ d := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hpe2 d)
      calc e * d ≤ p ^ e * (p ^ e) ^ d := Nat.mul_le_mul he_le hd_le
        _ = (p ^ e) ^ (d + 1) := (pow_succ' _ _).symm
    have hPG_ge : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ K V) := by
      rw [← hcardK]
      exact card_PG_ge (by omega)
    have hbound : Nat.card H ≤ Nat.card (ℙ K V) ^ 8 := by
      calc Nat.card H ≤ (Fintype.card K - 1) * Nat.card H := Nat.le_mul_of_pos_left _ hK_pos
        _ = Nat.card G₀ := hlift.1.symm
        _ ≤ Nat.card (GammaL K' V) := Subgroup.card_le_of_le hG₀_L'
        _ ≤ (e * d) * (p ^ e) ^ d := hcard_GammaL'
        _ ≤ (p ^ e) ^ (d + 1) * (p ^ e) ^ d := Nat.mul_le_mul_right _ hed
        _ = (p ^ e) ^ (2 * d + 1) := by rw [← pow_add]; congr 1; ring
        _ ≤ (p ^ e) ^ (8 * (d - 1)) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = ((p ^ e) ^ (d - 1)) ^ 8 := by rw [← pow_mul (p ^ e), mul_comm 8]
        _ ≤ Nat.card (ℙ K V) ^ 8 := Nat.pow_le_pow_left hPG_ge 8
    exact absurd hcard (not_lt_of_ge hbound)
  · refine ⟨K', ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, by rw [hdeg]; exact hr.two_le,
      by change 2 ≤ Module.finrank K' V; omega, ?_⟩
    have hfwd : ∀ π ∈ H, ∀ x y : ℙ K V,
        (∃ u ∈ x.submodule, ∃ v ∈ y.submodule, u ≠ 0 ∧ v ≠ 0 ∧ ∃ c : K', c • u = v) →
        (∃ u' ∈ (π x).submodule, ∃ v' ∈ (π y).submodule, u' ≠ 0 ∧ v' ≠ 0 ∧ ∃ c : K', c • u' = v') := by
      intro π hπH x y ⟨u, hu, v, hv, hu0, hv0, c, hcu⟩
      have hlift := lift_PGammaL_card_and_proj (by rw [hfin_V]; omega) hH
      obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
      obtain ⟨σK, _, hgK_smul⟩ := g.2
      obtain ⟨σ', _, hgK'_smul⟩ := hG₀_L' hgG₀
      have hg_in : ∀ (z : ℙ K V) (w : V), w ∈ z.submodule → w ≠ 0 →
          g.1 w ∈ (projHom K V g z).submodule ∧ g.1 w ≠ 0 := by
        intro z w hw hw0
        rw [Projectivization.submodule_eq, Submodule.mem_span_singleton] at hw
        obtain ⟨a, ha⟩ := hw
        obtain ⟨k, hk⟩ := projPerm_rep_smul g z
        have hg_ne0 : g.1 w ≠ 0 := fun h0 =>
          hw0 (g.1.injective (h0.trans (GammaL_map_zero K V g.2).symm))
        refine ⟨?_, hg_ne0⟩
        rw [Projectivization.submodule_eq, Submodule.mem_span_singleton]
        refine ⟨σK a * (k : K)⁻¹, ?_⟩
        rw [← ha, hgK_smul a z.rep]
        have hk' : (k : K)⁻¹ • (projHom K V g z).rep = g.1 z.rep := by
          rw [hk, smul_smul, inv_mul_cancel₀ k.ne_zero, one_smul]
        rw [← hk', smul_smul]
      obtain ⟨hu', hu'0⟩ := hg_in x u hu hu0
      obtain ⟨hv', hv'0⟩ := hg_in y v hv hv0
      refine ⟨g.1 u, hu', g.1 v, hv', hu'0, hv'0, σ' c, ?_⟩
      have hsm : g.1 (c • u) = σ' c • g.1 u := hgK'_smul c u
      rw [← hsm, hcu]
    intro π hπH x y
    exact ⟨hfwd π hπH x y, fun h => by
      have h1 := hfwd π⁻¹ (H.inv_mem hπH) (π x) (π y) h
      simpa using h1⟩

private lemma not_isPreprimitive_PG_of_GammaUV {p f d : ℕ} [Fact p.Prime] (hd2 : 2 ≤ d)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hB : IsHermitianForm σ B)
    {H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))))}
    (hH : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B) :
    ¬ IsPreprimitive H (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f))) := by
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let S_iso : Set (ℙ K V) := {P : ℙ K V | B P.rep P.rep = 0}
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaUV K V B) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hS_inv : ∀ π ∈ H, ∀ P ∈ S_iso, π P ∈ S_iso := by
    intro π hπH P hP
    obtain ⟨g, hgU, rfl⟩ := mem_projImage_map (M := GammaUV K V B) (fun _ h => h.1) (hH hπH)
    obtain ⟨_, τ, μ, _, _, hB_map⟩ := hgU
    obtain ⟨c, hc⟩ := projPerm_rep_smul g P
    change B (projHom K V g P).rep (projHom K V g P).rep = 0
    rw [hc, hermitian_smul_left hB, hB.2.1, hB_map P.rep P.rep, hP, map_zero, mul_zero,
      mul_zero, mul_zero]
  have hdimV : 2 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; exact hd2
  obtain ⟨e, he0, hee⟩ := exists_ne_zero_hermitian_eq_zero hσ hne hB hdimV
  have hp₁_mem : Projectivization.mk K e he0 ∈ S_iso := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e he0
    change B (Projectivization.mk K e he0).rep (Projectivization.mk K e he0).rep = 0
    rw [hc, hermitian_smul_left hB, hB.2.1, hee, mul_zero, mul_zero]
  obtain ⟨e₁, f₁, _, he₁e₁, hf₁f₁, he₁f₁⟩ := exists_hyperbolic_pair_hermitian hσ hne hB hdimV
  have hf₁e₁ : B f₁ e₁ = 1 := by rw [hB.2.2.1, he₁f₁, map_one]
  obtain ⟨u, hu⟩ := (hermitian_norm_trace_surjective σ hσ hne).2 1 (map_one σ)
  let w : V := e₁ + u • f₁
  have hBw : B w w = 1 := by
    dsimp [w]
    rw [hB.1, hermitian_add_left hB, hermitian_add_left hB, he₁e₁, hB.2.1, he₁f₁, mul_one,
      hermitian_smul_left hB, hf₁e₁, mul_one, hermitian_smul_left hB, hB.2.1, hf₁f₁,
      mul_zero, mul_zero, zero_add, add_zero, add_comm, hu]
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, hermitian_zero_left hB] at hBw
    exact zero_ne_one hBw
  have hp₂_nmem : Projectivization.mk K w hw0 ∉ S_iso := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w hw0
    change B (Projectivization.mk K w hw0).rep (Projectivization.mk K w hw0).rep ≠ 0
    rw [hc, hermitian_smul_left hB, hB.2.1, hBw, mul_one]
    exact mul_ne_zero (by rw [ne_eq, map_eq_zero]; exact c.ne_zero) c.ne_zero
  exact not_isPreprimitive_of_preserves_subset S_iso ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private lemma not_isPreprimitive_PG_of_GammaOV {p e d : ℕ} [Fact p.Prime] (hd3 : 3 ≤ d)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q) :
    ¬ IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)) := by
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let S_sing : Set (ℙ K V) := {P : ℙ K V | Q P.rep = 0}
  have hS_inv : ∀ π ∈ H, ∀ P ∈ S_sing, π P ∈ S_sing := by
    intro π hπH P hP
    obtain ⟨g, hgO, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hπH)
    obtain ⟨_, τ, μ, _, _, hQ_map⟩ := hgO
    obtain ⟨c, hc⟩ := projPerm_rep_smul g P
    change Q (projHom K V g P).rep = 0
    rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQ_map P.rep, hP, map_zero, mul_zero, mul_zero]
  have hdimV : 3 ≤ Module.finrank K V := by rw [Module.finrank_fin_fun]; exact hd3
  obtain ⟨e₀, he₀0, hQe₀⟩ := exists_ne_zero_quadratic_eq_zero Q hdimV
  have hp₁_mem : Projectivization.mk K e₀ he₀0 ∈ S_sing := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) e₀ he₀0
    change Q (Projectivization.mk K e₀ he₀0).rep = 0
    rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQe₀, mul_zero]
  obtain ⟨e₁, f₁, _, he₁e₁, hf₁f₁, he₁f₁⟩ := exists_hyperbolic_pair_quadratic Q hQ hdimV
  let w : V := e₁ + f₁
  have hQw : Q w = 1 := by
    dsimp [w]
    rw [QuadraticMap.map_add Q, ← QuadraticMap.polarBilin_apply_apply, he₁e₁, hf₁f₁, he₁f₁,
      add_zero, zero_add]
  have hw0 : w ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hQw
    exact zero_ne_one hQw
  have hp₂_nmem : Projectivization.mk K w hw0 ∉ S_sing := by
    obtain ⟨c, hc⟩ := rep_mk_smul (K := K) w hw0
    change Q (Projectivization.mk K w hw0).rep ≠ 0
    rw [hc, QuadraticMap.map_smul, smul_eq_mul, hQw, mul_one]
    exact mul_ne_zero c.ne_zero c.ne_zero
  exact not_isPreprimitive_of_preserves_subset S_sing ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private def vecE (K : Type*) [Field K] (c : ℕ) (i j : Fin c) : sumZeroSubmodule K c :=
  ⟨fun k => (if k = i then (1 : K) else 0) - (if k = j then 1 else 0), by
    change ∑ k : Fin c, ((if k = i then (1 : K) else 0) - (if k = j then 1 else 0)) = 0
    simp [Finset.sum_sub_distrib]⟩

private noncomputable def deletedPermWeight (K : Type*) [Field K] [DecidableEq K] (c : ℕ)
    (x : DeletedPermModule K c) : ℕ :=
  sInf { n : ℕ | ∃ f : sumZeroSubmodule K c,
    (Submodule.Quotient.mk f : DeletedPermModule K c) = x ∧
    (Finset.univ.filter fun i : Fin c => f.1 i ≠ 0).card = n }

private lemma deletedPermWeight_smul {K : Type*} [Field K] [DecidableEq K] {c : ℕ} (k : Kˣ)
    (x : DeletedPermModule K c) :
    deletedPermWeight K c ((k : K) • x) = deletedPermWeight K c x := by
  dsimp [deletedPermWeight]
  congr 1
  ext n
  constructor
  · rintro ⟨f, hf_mk, hf_card⟩
    refine ⟨(k⁻¹ : Kˣ).1 • f, ?_, ?_⟩
    · rw [Submodule.Quotient.mk_smul, hf_mk, smul_smul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, one_smul]
    · rw [← hf_card]
      congr 1; ext i; simp [Units.ne_zero]
  · rintro ⟨f, hf_mk, hf_card⟩
    refine ⟨(k : K) • f, ?_, ?_⟩
    · rw [Submodule.Quotient.mk_smul, hf_mk]
    · rw [← hf_card]
      congr 1; ext i; simp [k.ne_zero]

private lemma deletedPermWeight_perm {K : Type*} [Field K] [DecidableEq K] {c : ℕ}
    (τ : Perm (Fin c)) (x : DeletedPermModule K c) :
    deletedPermWeight K c (deletedPermLinear K c τ x) = deletedPermWeight K c x := by
  dsimp [deletedPermWeight]
  congr 1
  ext n
  constructor
  · rintro ⟨f, hf_mk, hf_card⟩
    refine ⟨sumZeroPermLinear K c τ⁻¹ f, ?_, ?_⟩
    · have h1 : deletedPermLinear K c τ⁻¹ (Submodule.Quotient.mk f : DeletedPermModule K c) =
          Submodule.Quotient.mk (sumZeroPermLinear K c τ⁻¹ f) := rfl
      have h2 : deletedPermLinear K c τ⁻¹ (deletedPermLinear K c τ x) =
          deletedPermLinear K c (τ⁻¹ * τ) x := by
        rw [map_mul]; rfl
      rw [← h1, hf_mk, h2, inv_mul_cancel, map_one]; rfl
    · rw [← hf_card]
      refine Finset.card_bij (fun i _ => τ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        simpa [sumZeroPermLinear] using hi
      · intro i₁ _ i₂ _ h; exact τ.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨τ⁻¹ j, ?_, by simp⟩
        simpa [sumZeroPermLinear] using hj
  · rintro ⟨f, hf_mk, hf_card⟩
    refine ⟨sumZeroPermLinear K c τ f, ?_, ?_⟩
    · have h1 : deletedPermLinear K c τ (Submodule.Quotient.mk f : DeletedPermModule K c) =
          Submodule.Quotient.mk (sumZeroPermLinear K c τ f) := rfl
      rw [← h1, hf_mk]
    · rw [← hf_card]
      refine Finset.card_bij (fun i _ => τ⁻¹ i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h; exact τ⁻¹.injective h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨τ j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
        simpa [sumZeroPermLinear] using hj

private lemma deletedPermWeight_eq_card_of_le {K : Type*} [Field K] [DecidableEq K] {c : ℕ}
    (f : sumZeroSubmodule K c) (k : ℕ)
    (hcard : (Finset.univ.filter fun i : Fin c => f.1 i ≠ 0).card = k) (hkc : 2 * k < c) :
    deletedPermWeight K c (Submodule.Quotient.mk f) = k := by
  dsimp [deletedPermWeight]
  apply le_antisymm
  · exact Nat.sInf_le ⟨f, rfl, hcard⟩
  · apply le_csInf
    · exact ⟨k, f, rfl, hcard⟩
    rintro n ⟨g, hg_mk, hg_card⟩
    have hdiff : (Submodule.Quotient.mk (g - f) : DeletedPermModule K c) = 0 := by
      rw [Submodule.Quotient.mk_sub, hg_mk, sub_self]
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hdiff
    obtain ⟨r, hr⟩ := hdiff
    by_cases hr0 : r = 0
    · have hgf : g.1 = f.1 := funext fun i => sub_eq_zero.1 (by simpa [hr0] using congrFun hr i)
      rw [← hg_card, ← hcard, hgf]
    · let S_f := Finset.univ.filter fun i : Fin c => f.1 i ≠ 0
      have hsub : Finset.univ \ S_f ⊆ Finset.univ.filter fun i : Fin c => g.1 i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S_f, Finset.mem_filter, not_not] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hgi : g.1 i - f.1 i = r := congrFun hr i
        rw [hi, sub_zero] at hgi
        rw [hgi]; exact hr0
      have hcard_sdiff : (Finset.univ \ S_f).card = c - k := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_fin]
        dsimp [S_f] at *
        rw [hcard]
      have hle := Finset.card_le_card hsub
      rw [hcard_sdiff, hg_card] at hle
      omega

private lemma deletedPermWeight_mk_e {K : Type*} [Field K] [DecidableEq K] {c : ℕ} (hc5 : 5 ≤ c)
    {i j : Fin c} (hij : i ≠ j) :
    deletedPermWeight K c (mk_e K c i j) = 2 := by
  have hfilt : (Finset.univ.filter fun k : Fin c => (vecE K c i j).1 k ≠ 0) = {i, j} := by
    ext k
    rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton, vecE]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [hij.symm]
      · simp [hki, hkj]
  exact deletedPermWeight_eq_card_of_le (vecE K c i j) 2
    (by rw [hfilt, Finset.card_pair hij]) (by omega)

private lemma gammaL_prime_is_GLV {p d : ℕ} [Fact p.Prime] (g : Perm (Fin d → GaloisField p 1))
    (hg : g ∈ GammaL (GaloisField p 1) (Fin d → GaloisField p 1)) :
    g ∈ GLV (GaloisField p 1) (Fin d → GaloisField p 1) := by
  rw [gammaL_basePrime_eq_GLV] at hg
  exact hg

private lemma deletedPerm_M_perm_data {p d c : ℕ} [Fact p.Prime] (hc7 : 7 ≤ c)
    {M : Subgroup (Perm (Fin d → GaloisField p 1))} (hM : M ≤ GammaL (GaloisField p 1) (Fin d → GaloisField p 1))
    {S_mat : Subgroup (Perm (Fin d → GaloisField p 1))} (hS_le : S_mat ≤ M)
    (hS_norm : (S_mat.subgroupOf M).Normal)
    (φ : S_mat ≃* alternatingGroup (Fin c))
    (eV : (Fin d → GaloisField p 1) ≃ₗ[GaloisField p 1] DeletedPermModule (GaloisField p 1) c)
    (heV : ∀ (s : S_mat) (u : Fin d → GaloisField p 1),
      eV (s.1 u) = deletedPermLinear (GaloisField p 1) c (φ s : Perm (Fin c)) (eV u))
    (g : M) :
    ∃ (u : (GaloisField p 1)ˣ) (τ : Perm (Fin c)), ∀ x : DeletedPermModule (GaloisField p 1) c,
      eV (g.1 (eV.symm x)) = (u : GaloisField p 1) • deletedPermLinear (GaloisField p 1) c τ x := by
  let K := GaloisField p 1
  let V := Fin d → K
  have hg_GL : g.1 ∈ GLV K V := gammaL_prime_is_GLV g.1 (hM g.2)
  obtain ⟨L_g, hLg_eq⟩ := hg_GL
  let L : DeletedPermModule K c ≃ₗ[K] DeletedPermModule K c := eV.symm.trans (L_g.trans eV)
  have hnorm : ∀ τ : alternatingGroup (Fin c), ∃ τ' : alternatingGroup (Fin c),
      L.toLinearMap.comp ((deletedPermLinear K c (τ : Perm (Fin c))).toLinearMap.comp L.symm.toLinearMap) =
        (deletedPermLinear K c (τ' : Perm (Fin c))).toLinearMap := by
    intro τ
    let s : S_mat := φ.symm τ
    have hsM : s.1 ∈ M := hS_le s.2
    have hconj_in : g * ⟨s.1, hsM⟩ * g⁻¹ ∈ S_mat.subgroupOf M :=
      hS_norm.conj_mem ⟨s.1, hsM⟩ (Subgroup.mem_subgroupOf.2 s.2) g
    let s' : S_mat := ⟨(g * ⟨s.1, hsM⟩ * g⁻¹ : M).1, Subgroup.mem_subgroupOf.1 hconj_in⟩
    refine ⟨φ s', LinearMap.ext fun x => ?_⟩
    have hLg_val : ∀ v : V, L_g v = g.1 v := fun v => congrFun (congrArg DFunLike.coe hLg_eq) v
    have hLg_symm : ∀ v : V, L_g.symm v = g.1⁻¹ v := fun v => by
      apply L_g.injective
      rw [L_g.apply_symm_apply, hLg_val, perm_apply_inv_self]
    have h1 := heV s (g.1⁻¹ (eV.symm x))
    rw [φ.apply_symm_apply] at h1
    have h2 : g.1 (s.1 (g.1⁻¹ (eV.symm x))) = s'.1 (eV.symm x) := by
      simp [s', Subgroup.coe_mul, Subgroup.coe_inv, Perm.mul_apply]
    have h3 := heV s' (eV.symm x)
    simp only [LinearEquiv.apply_symm_apply] at h3
    calc L (deletedPermLinear K c (τ : Perm (Fin c)) (L.symm x))
        = eV (g.1 (eV.symm (deletedPermLinear K c (τ : Perm (Fin c)) (eV (g.1⁻¹ (eV.symm x)))))) := by
          simp [L, hLg_val, hLg_symm]
      _ = eV (g.1 (s.1 (g.1⁻¹ (eV.symm x)))) := by rw [← h1, eV.symm_apply_apply]
      _ = eV (s'.1 (eV.symm x)) := by rw [h2]
      _ = deletedPermLinear K c (φ s' : Perm (Fin c)) x := h3
  obtain ⟨u, τ, hL⟩ := deletedPerm_normalizer_hom hc7 L hnorm
  refine ⟨u, τ, fun x => ?_⟩
  have hLg_val : ∀ v : V, L_g v = g.1 v := fun v => congrFun (congrArg DFunLike.coe hLg_eq) v
  simpa [L, hLg_val] using hL x

private lemma not_isPreprimitive_PG_of_ClassS {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (hLit : Liebeck1985ClassS)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H)
    (M : Subgroup (Perm (Fin d → GaloisField p e)))
    (hG₀_M : (H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
      (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype ≤ M)
    (hS : IsAschbacherClassS p e d M) :
    ¬ IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH
  have hM_sub : M ≤ GammaL K V := hS.2.2.1
  rcases hLit p e d M he (by omega) hS with hlt | ⟨he1, c, hc5, hcd, S_mat, hS_le, hS_norm, φ, eV, heV⟩
  · exfalso
    have hH_le_M : H ≤ (M.subgroupOf (GammaL K V)).map (projHom K V) := by
      rw [← hlift.2]
      refine Subgroup.map_mono (fun g hg => ?_)
      exact hG₀_M (Subgroup.mem_subgroupOf.1 hg)
    have hcard_H_lt : Nat.card H < (p ^ e) ^ (3 * d) :=
      (Subgroup.card_le_of_le hH_le_M).trans_lt hlt
    have hcardK : Fintype.card K = p ^ e :=
      Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))
    have hPG_ge : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ K V) := by
      rw [← hcardK]; exact card_PG_ge (by omega)
    have hbound : Nat.card H ≤ Nat.card (ℙ K V) ^ 8 := by
      calc Nat.card H ≤ (p ^ e) ^ (3 * d) := hcard_H_lt.le
        _ ≤ (p ^ e) ^ (8 * (d - 1)) :=
          Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) (by omega)
        _ = ((p ^ e) ^ (d - 1)) ^ 8 := by rw [← pow_mul (p ^ e), mul_comm 8]
        _ ≤ Nat.card (ℙ K V) ^ 8 := Nat.pow_le_pow_left hPG_ge 8
    exact absurd hcard (not_lt_of_ge hbound)
  · subst he1
    have hc10 : 10 ≤ c := by rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    let S_wt2 : Set (ℙ K V) := {P : ℙ K V | deletedPermWeight K c (eV P.rep) = 2}
    have hS_inv : ∀ π ∈ H, ∀ P ∈ S_wt2, π P ∈ S_wt2 := by
      intro π hπH P hP
      obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
      have hgM : g.1 ∈ M := hG₀_M hgG₀
      obtain ⟨u, τ, hL⟩ := deletedPerm_M_perm_data (by omega) hM_sub (hS_le.trans inf_le_left)
        hS_norm φ eV heV ⟨g.1, hgM⟩
      obtain ⟨k, hk⟩ := projPerm_rep_smul g P
      change deletedPermWeight K c (eV (projHom K V g P).rep) = 2
      rw [hk, map_smul]
      have hgP : eV (g.1 P.rep) = (u : K) • deletedPermLinear K c τ (eV P.rep) := by
        simpa using hL (eV P.rep)
      rw [hgP, smul_smul, ← Units.val_mul, deletedPermWeight_smul, deletedPermWeight_perm]
      exact hP
    have h01 : (⟨0, by omega⟩ : Fin c) ≠ ⟨1, by omega⟩ := fun h => by
      simp [Fin.ext_iff] at h
    let v₁ : V := eV.symm (mk_e K c ⟨0, by omega⟩ ⟨1, by omega⟩)
    have hv₁0 : v₁ ≠ 0 := fun h0 => mk_e_ne_zero (by omega) h01
      (by simpa [v₁] using congrArg eV h0)
    have hp₁_mem : Projectivization.mk K v₁ hv₁0 ∈ S_wt2 := by
      obtain ⟨k, hk⟩ := rep_mk_smul (K := K) v₁ hv₁0
      change deletedPermWeight K c (eV (Projectivization.mk K v₁ hv₁0).rep) = 2
      rw [hk, map_smul, deletedPermWeight_smul]
      simp only [v₁, LinearEquiv.apply_symm_apply]
      exact deletedPermWeight_mk_e (by omega) h01
    let f₂ : sumZeroSubmodule K c :=
      vecE K c ⟨0, by omega⟩ ⟨1, by omega⟩ + vecE K c ⟨2, by omega⟩ ⟨3, by omega⟩
    let w_del : DeletedPermModule K c := Submodule.Quotient.mk f₂
    have hf₂_card : (Finset.univ.filter fun i : Fin c => f₂.1 i ≠ 0).card = 4 := by
      have hfilt : (Finset.univ.filter fun i : Fin c => f₂.1 i ≠ 0) =
          {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, f₂, AddSubmonoid.coe_add, Submodule.coe_toAddSubmonoid,
          Pi.add_apply, vecE]
        by_cases h0 : i.1 = 0
        · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
          rw [hi0]; simp [Fin.ext_iff]
        · by_cases h1 : i.1 = 1
          · have hi1 : i = ⟨1, by omega⟩ := Fin.ext h1
            rw [hi1]; simp [Fin.ext_iff]
          · by_cases h2 : i.1 = 2
            · have hi2 : i = ⟨2, by omega⟩ := Fin.ext h2
              rw [hi2]; simp [Fin.ext_iff]
            · by_cases h3 : i.1 = 3
              · have hi3 : i = ⟨3, by omega⟩ := Fin.ext h3
                rw [hi3]; simp [Fin.ext_iff]
              · simp [Fin.ext_iff, h0, h1, h2, h3]
      rw [hfilt]
      rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
        Finset.card_pair (fun h => by simp [Fin.ext_iff] at h)]
    have hw_wt4 : deletedPermWeight K c w_del = 4 :=
      deletedPermWeight_eq_card_of_le f₂ 4 hf₂_card (by omega)
    let v₂ : V := eV.symm w_del
    have hv₂0 : v₂ ≠ 0 := fun h0 => by
      have h1 : w_del = 0 := by simpa [v₂] using congrArg eV h0
      have hwt0 : deletedPermWeight K c w_del = 0 := by
        rw [h1]
        exact deletedPermWeight_eq_card_of_le (0 : sumZeroSubmodule K c) 0 (by simp) (by omega)
      omega
    have hp₂_nmem : Projectivization.mk K v₂ hv₂0 ∉ S_wt2 := by
      obtain ⟨k, hk⟩ := rep_mk_smul (K := K) v₂ hv₂0
      change deletedPermWeight K c (eV (Projectivization.mk K v₂ hv₂0).rep) ≠ 2
      rw [hk, map_smul, deletedPermWeight_smul]
      simp only [v₂, LinearEquiv.apply_symm_apply, hw_wt4]
      norm_num
    exact not_isPreprimitive_of_preserves_subset S_wt2 ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

private lemma deletedPerm_orth_wt_pair (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (c : ℕ) (hc26 : 26 ≤ c) (Q' : QuadraticForm K (DeletedPermModule K c))
    (hQ'_inv : ∀ τ : alternatingGroup (Fin c), ∀ x : DeletedPermModule K c,
      Q' (deletedPermLinear K c τ x) = Q' x) :
    ∃ v₀ w_sum : DeletedPermModule K c, v₀ ≠ 0 ∧ w_sum ≠ 0 ∧
      Q' v₀ = 0 ∧ Q' w_sum = 0 ∧ deletedPermWeight K c w_sum ≠ deletedPermWeight K c v₀ := by
  let B' : LinearMap.BilinForm K (DeletedPermModule K c) := QuadraticMap.polarBilin Q'
  have hB'_inv : ∀ τ : alternatingGroup (Fin c), ∀ x y : DeletedPermModule K c,
      B' (deletedPermLinear K c τ x) (deletedPermLinear K c τ y) = B' x y := fun τ x y => by
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      ← map_add (deletedPermLinear K c τ), hQ'_inv τ, hQ'_inv τ, hQ'_inv τ]
  have hB'_disj : ∀ (i₀ i₁ j₀ j₁ : Fin c),
      i₀ ≠ i₁ → i₀ ≠ j₀ → i₀ ≠ j₁ → i₁ ≠ j₀ → i₁ ≠ j₁ → j₀ ≠ j₁ →
      B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) = 0 := by
    intro i₀ i₁ j₀ j₁ hi₀₁ hi₀j₀ hi₀j₁ hi₁j₀ hi₁j₁ hj₀₁
    let S₄ : Finset (Fin c) := {i₀, i₁, j₀, j₁}
    have hS₄ : S₄.card ≤ 4 := by
      calc S₄.card ≤ ({i₁, j₀, j₁} : Finset (Fin c)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({j₀, j₁} : Finset (Fin c)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ 2 + 1 + 1 := by grw [Finset.card_le_two]
        _ = 4 := by norm_num
    obtain ⟨k, _, hkS₄⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Fintype.card_fin]; omega : S₄.card < Fintype.card (Fin c))
    let S₅ : Finset (Fin c) := insert k S₄
    have hS₅ : S₅.card ≤ 5 := (Finset.card_insert_le k S₄).trans (by omega)
    obtain ⟨l, _, hlS₅⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (by rw [Fintype.card_fin]; omega : S₅.card < Fintype.card (Fin c))
    simp only [S₄, S₅, Finset.mem_insert, Finset.mem_singleton, not_or] at hkS₄ hlS₅
    rcases hkS₄ with ⟨hki₀, hki₁, hkj₀, hkj₁⟩
    rcases hlS₅ with ⟨hlk, hli₀, hli₁, hlj₀, hlj₁⟩
    let τ₁ : Perm (Fin c) := Equiv.swap j₁ k * Equiv.swap k l
    have hτ₁_sign : τ₁ ∈ alternatingGroup (Fin c) := by
      rw [Perm.mem_alternatingGroup]
      simp [τ₁, Perm.sign_swap (Ne.symm hkj₁), Perm.sign_swap (Ne.symm hlk)]
    have hτ₁_i₀ : τ₁ i₀ = i₀ := by
      simp [τ₁, Equiv.swap_apply_of_ne_of_ne, Ne.symm hki₀, Ne.symm hli₀, hi₀j₁]
    have hτ₁_i₁ : τ₁ i₁ = i₁ := by
      simp [τ₁, Equiv.swap_apply_of_ne_of_ne, Ne.symm hki₁, Ne.symm hli₁, hi₁j₁]
    have hτ₁_j₀ : τ₁ j₀ = j₀ := by
      simp [τ₁, Equiv.swap_apply_of_ne_of_ne, Ne.symm hkj₀, Ne.symm hlj₀, hj₀₁]
    have hτ₁_j₁ : τ₁ j₁ = k := by
      simp [τ₁, Equiv.swap_apply_of_ne_of_ne (Ne.symm hkj₁) (Ne.symm hlj₁)]
    let τ₂ : Perm (Fin c) := Equiv.swap j₀ j₁ * Equiv.swap j₁ k
    have hτ₂_sign : τ₂ ∈ alternatingGroup (Fin c) := by
      rw [Perm.mem_alternatingGroup]
      simp [τ₂, Perm.sign_swap hj₀₁, Perm.sign_swap (Ne.symm hkj₁)]
    have hτ₂_i₀ : τ₂ i₀ = i₀ := by
      simp [τ₂, Equiv.swap_apply_of_ne_of_ne, hi₀j₀, hi₀j₁, Ne.symm hki₀]
    have hτ₂_i₁ : τ₂ i₁ = i₁ := by
      simp [τ₂, Equiv.swap_apply_of_ne_of_ne, hi₁j₀, hi₁j₁, Ne.symm hki₁]
    have hτ₂_j₀ : τ₂ j₀ = j₁ := by
      simp [τ₂, Equiv.swap_apply_of_ne_of_ne hj₀₁ (Ne.symm hkj₀)]
    have hτ₂_j₁ : τ₂ j₁ = k := by
      dsimp [τ₂]
      simp only [Perm.mul_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hkj₀ hkj₁
    have h1 : B' (mk_e K c i₀ i₁) (mk_e K c j₀ k) = B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) := by
      have h := hB'_inv ⟨τ₁, hτ₁_sign⟩ (mk_e K c i₀ i₁) (mk_e K c j₀ j₁)
      simpa only [deletedPermLinear_mk_e, hτ₁_i₀, hτ₁_i₁, hτ₁_j₀, hτ₁_j₁] using h
    have h2 : B' (mk_e K c i₀ i₁) (mk_e K c j₁ k) = B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) := by
      have h := hB'_inv ⟨τ₂, hτ₂_sign⟩ (mk_e K c i₀ i₁) (mk_e K c j₀ j₁)
      simpa only [deletedPermLinear_mk_e, hτ₂_i₀, hτ₂_i₁, hτ₂_j₀, hτ₂_j₁] using h
    have hsum : B' (mk_e K c i₀ i₁) (mk_e K c j₀ k) =
        B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) + B' (mk_e K c i₀ i₁) (mk_e K c j₁ k) := by
      rw [← map_add, mk_e_add_mk_e]
    rw [h1, h2] at hsum
    have h0 : B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) + B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) =
        B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) := hsum.symm
    exact add_left_cancel (by simpa using h0 :
      B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) + B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) =
        B' (mk_e K c i₀ i₁) (mk_e K c j₀ j₁) + 0)
  let p₀ : Fin 3 → DeletedPermModule K c := fun m =>
    mk_e K c ⟨2 * m.1, by omega⟩ ⟨2 * m.1 + 1, by omega⟩
  have hp₀_li : LinearIndependent K p₀ := by
    rw [Fintype.linearIndependent_iff]
    intro r hr m
    let f : sumZeroSubmodule K c :=
      ∑ n : Fin 3, r n • vecE K c ⟨2 * n.1, by omega⟩ ⟨2 * n.1 + 1, by omega⟩
    have hf_mk : (Submodule.Quotient.mk f : DeletedPermModule K c) = 0 := by
      have h1 : (Submodule.Quotient.mk f : DeletedPermModule K c) = ∑ n : Fin 3, r n • p₀ n := by
        dsimp [f, p₀]
        rw [Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul]
        rfl
      exact h1.trans hr
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype] at hf_mk
    obtain ⟨k_c, hk_c⟩ := hf_mk
    have h_eval : ∀ j : Fin c, f.1 j =
        ∑ n : Fin 3, r n * ((if j = ⟨2 * n.1, by omega⟩ then (1 : K) else 0) -
          (if j = ⟨2 * n.1 + 1, by omega⟩ then 1 else 0)) := fun j => by
      dsimp [f]
      simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul, Pi.smul_apply,
        smul_eq_mul, vecE]
    have hk0 : k_c = 0 := by
      have h6 := congrFun hk_c ⟨6, by omega⟩
      rw [h_eval ⟨6, by omega⟩] at h6
      have hzero : ∀ n : Fin 3,
          (if (⟨6, by omega⟩ : Fin c) = ⟨2 * n.1, by omega⟩ then (1 : K) else 0) -
            (if (⟨6, by omega⟩ : Fin c) = ⟨2 * n.1 + 1, by omega⟩ then 1 else 0) = 0 := by
        intro n; fin_cases n <;> simp [Fin.ext_iff]
      simp only [hzero, mul_zero, Finset.sum_const_zero] at h6
      exact h6.symm
    have hm := congrFun hk_c ⟨2 * m.1, by omega⟩
    rw [hk0, h_eval ⟨2 * m.1, by omega⟩] at hm
    have hsingle : ∀ n : Fin 3,
        (if (⟨2 * m.1, by omega⟩ : Fin c) = ⟨2 * n.1, by omega⟩ then (1 : K) else 0) -
          (if (⟨2 * m.1, by omega⟩ : Fin c) = ⟨2 * n.1 + 1, by omega⟩ then 1 else 0) =
        if n = m then 1 else 0 := by
      intro n
      fin_cases m <;> fin_cases n <;> simp [Fin.ext_iff]
    simp only [hsingle, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hm
    exact hm
  let U₀ : Submodule K (DeletedPermModule K c) := Submodule.span K (Set.range p₀)
  have hU₀_dim : 3 ≤ Module.finrank K U₀ := by
    have h1 := finrank_span_eq_card hp₀_li
    rw [Fintype.card_fin] at h1
    exact h1.ge
  let Q_U₀ : QuadraticForm K U₀ := Q'.comp U₀.subtype
  haveI : Module.Finite K U₀ := Module.Finite.of_injective U₀.subtype Subtype.coe_injective
  obtain ⟨v₀_sub, hv₀_ne, hQ'v₀⟩ := exists_ne_zero_quadratic_eq_zero Q_U₀ hU₀_dim
  let v₀ : DeletedPermModule K c := v₀_sub.1
  have hv₀U : v₀ ∈ U₀ := v₀_sub.2
  have hv₀0 : v₀ ≠ 0 := fun h => hv₀_ne (Subtype.ext h)
  have hQ'v₀' : Q' v₀ = 0 := hQ'v₀
  let τ_sh : Perm (Fin c) :=
    Equiv.swap ⟨0, by omega⟩ ⟨6, by omega⟩ *
    Equiv.swap ⟨1, by omega⟩ ⟨7, by omega⟩ *
    Equiv.swap ⟨2, by omega⟩ ⟨8, by omega⟩ *
    Equiv.swap ⟨3, by omega⟩ ⟨9, by omega⟩ *
    Equiv.swap ⟨4, by omega⟩ ⟨10, by omega⟩ *
    Equiv.swap ⟨5, by omega⟩ ⟨11, by omega⟩
  have hτ_sh_sign : τ_sh ∈ alternatingGroup (Fin c) := by
    rw [Perm.mem_alternatingGroup]
    simp [τ_sh, Perm.sign_swap, Fin.ext_iff]
  have hτ_sh_lt6 : ∀ m : ℕ, (hm : m < 6) →
      τ_sh ⟨m, by omega⟩ = ⟨m + 6, by omega⟩ := by
    intro m hm
    interval_cases m <;> simp [τ_sh, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
  let v₁ : DeletedPermModule K c := deletedPermLinear K c τ_sh v₀
  have hQ'v₁ : Q' v₁ = 0 := by rw [← hQ'v₀']; exact hQ'_inv ⟨τ_sh, hτ_sh_sign⟩ v₀
  have hB'v₀v₁ : B' v₀ v₁ = 0 := by
    have hall : ∀ x ∈ Submodule.span K (Set.range p₀),
        ∀ y ∈ Submodule.span K (Set.range p₀),
          B' x (deletedPermLinear K c τ_sh y) = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨m, rfl⟩ := hm
        intro y hy
        induction hy using Submodule.span_induction with
        | mem _ hn =>
          obtain ⟨n, rfl⟩ := hn
          rw [deletedPermLinear_mk_e, hτ_sh_lt6 (2 * n.1) (by omega),
            hτ_sh_lt6 (2 * n.1 + 1) (by omega)]
          exact hB'_disj _ _ _ _
            (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)
            (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)
            (by simp only [ne_eq, Fin.ext_iff]; omega) (by simp only [ne_eq, Fin.ext_iff]; omega)
        | zero => simp
        | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb, add_zero]
        | smul r a _ iha => rw [map_smul, map_smul, smul_eq_mul, iha, mul_zero]
      | zero => intro y _; simp
      | add a b _ _ iha ihb =>
        intro y hy; rw [map_add, LinearMap.add_apply, iha y hy, ihb y hy, add_zero]
      | smul r a _ iha =>
        intro y hy; rw [map_smul, LinearMap.smul_apply, smul_eq_mul, iha y hy, mul_zero]
    exact hall v₀ hv₀U v₀ hv₀U
  have hQ'sum : Q' (v₀ + v₁) = 0 := by
    rw [QuadraticMap.map_add Q', ← QuadraticMap.polarBilin_apply_apply, hQ'v₀', hQ'v₁,
      hB'v₀v₁, add_zero, add_zero]
  have hv₀_rep : ∃ f₀ : sumZeroSubmodule K c,
      (Submodule.Quotient.mk f₀ : DeletedPermModule K c) = v₀ ∧
      ∀ i : Fin c, f₀.1 i ≠ 0 → i.1 < 6 := by
    have hall : ∀ x ∈ Submodule.span K (Set.range p₀), ∃ f₀ : sumZeroSubmodule K c,
        (Submodule.Quotient.mk f₀ : DeletedPermModule K c) = x ∧
        ∀ i : Fin c, f₀.1 i ≠ 0 → i.1 < 6 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨m, rfl⟩ := hm
        refine ⟨vecE K c ⟨2 * m.1, by omega⟩ ⟨2 * m.1 + 1, by omega⟩, rfl, fun i hi => ?_⟩
        dsimp [vecE] at hi
        by_cases h1 : i = ⟨2 * m.1, by omega⟩
        · rw [h1]; change 2 * m.1 < 6; omega
        · by_cases h2 : i = ⟨2 * m.1 + 1, by omega⟩
          · rw [h2]; change 2 * m.1 + 1 < 6; omega
          · simp [h1, h2] at hi
      | zero => exact ⟨0, rfl, fun _ hi => absurd rfl hi⟩
      | add a b _ _ iha ihb =>
        obtain ⟨fa, hfa_mk, hfa_supp⟩ := iha
        obtain ⟨fb, hfb_mk, hfb_supp⟩ := ihb
        refine ⟨fa + fb, by rw [Submodule.Quotient.mk_add, hfa_mk, hfb_mk], fun i hi => ?_⟩
        by_cases ha : fa.1 i = 0
        · exact hfb_supp i fun hb => hi (by simp [ha, hb])
        · exact hfa_supp i ha
      | smul r a _ iha =>
        obtain ⟨fa, hfa_mk, hfa_supp⟩ := iha
        refine ⟨r • fa, by rw [Submodule.Quotient.mk_smul, hfa_mk], fun i hi => ?_⟩
        exact hfa_supp i fun ha => hi (by simp [ha])
    exact hall v₀ hv₀U
  obtain ⟨f₀, hf₀_mk, hf₀_supp⟩ := hv₀_rep
  let f₁ : sumZeroSubmodule K c := sumZeroPermLinear K c τ_sh f₀
  have hf₁_mk : (Submodule.Quotient.mk f₁ : DeletedPermModule K c) = v₁ := by
    dsimp [v₁, f₁]
    rw [← hf₀_mk]
    rfl
  have hf₁_supp : ∀ i : Fin c, f₁.1 i ≠ 0 → 6 ≤ i.1 ∧ i.1 < 12 := by
    intro i hi
    have h1 : f₁.1 i = f₀.1 (τ_sh⁻¹ i) := rfl
    have hlt6 := hf₀_supp (τ_sh⁻¹ i) (by rwa [← h1])
    have hτinv : τ_sh (τ_sh⁻¹ i) = i := τ_sh.apply_symm_apply i
    have hval := congrArg Fin.val (hτ_sh_lt6 (τ_sh⁻¹ i).1 hlt6)
    rw [hτinv] at hval
    change i.1 = (τ_sh⁻¹ i).1 + 6 at hval
    omega
  have hf₀f₁_disj : Disjoint (Finset.univ.filter fun i : Fin c => f₀.1 i ≠ 0)
      (Finset.univ.filter fun i : Fin c => f₁.1 i ≠ 0) := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀ hi₁
    have h1 := hf₀_supp i hi₀
    have h2 := hf₁_supp i hi₁
    omega
  have hf₀_le6 : (Finset.univ.filter fun i : Fin c => f₀.1 i ≠ 0).card ≤ 6 := by
    let S6 : Finset (Fin c) :=
      {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}
    have hsub : (Finset.univ.filter fun i : Fin c => f₀.1 i ≠ 0) ⊆ S6 := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hlt := hf₀_supp i hi
      interval_cases hi1 : i.1 <;> simp [S6, Fin.ext_iff, hi1]
    have hS6 : S6.card ≤ 6 := by
      calc S6.card ≤ ({⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} :
            Finset (Fin c)).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({⟨2, by omega⟩, ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} :
            Finset (Fin c)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} :
            Finset (Fin c)).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ ≤ ({⟨4, by omega⟩, ⟨5, by omega⟩} :
            Finset (Fin c)).card + 1 + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1
        _ ≤ 2 + 1 + 1 + 1 + 1 := by grw [Finset.card_le_two]
        _ = 6 := by norm_num
    exact (Finset.card_le_card hsub).trans hS6
  let k₀ := (Finset.univ.filter fun i : Fin c => f₀.1 i ≠ 0).card
  have hk₀_pos : 1 ≤ k₀ := by
    dsimp [k₀]
    rw [Finset.one_le_card]
    by_contra h
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff,
      Finset.mem_univ, not_not, true_implies] at h
    have hf₀0 : f₀ = 0 := Subtype.ext (funext h)
    exact hv₀0 (by rw [← hf₀_mk, hf₀0]; rfl)
  have hwt_v₀ : deletedPermWeight K c v₀ = k₀ := by
    rw [← hf₀_mk]
    exact deletedPermWeight_eq_card_of_le f₀ k₀ rfl (by omega)
  have hwt_v₁ : deletedPermWeight K c v₁ = deletedPermWeight K c v₀ :=
    deletedPermWeight_perm τ_sh v₀
  have hf₁_card : (Finset.univ.filter fun i : Fin c => f₁.1 i ≠ 0).card = k₀ := by
    have h1 : deletedPermWeight K c v₁ = (Finset.univ.filter fun i : Fin c => f₁.1 i ≠ 0).card := by
      have hf₁_le6 : (Finset.univ.filter fun i : Fin c => f₁.1 i ≠ 0).card ≤ 6 := by
        have hcard_eq : (Finset.univ.filter fun i : Fin c => f₁.1 i ≠ 0).card = k₀ := by
          refine Finset.card_bij (fun i _ => τ_sh⁻¹ i) ?_ ?_ ?_
          · intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hi
          · intro i₁ _ i₂ _ h; exact τ_sh⁻¹.injective h
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            refine ⟨τ_sh j, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            simpa [f₁, sumZeroPermLinear] using hj
        omega
      rw [← hf₁_mk]
      exact deletedPermWeight_eq_card_of_le f₁ _ rfl (by omega)
    omega
  have hf_sum_card : (Finset.univ.filter fun i : Fin c => (f₀ + f₁).1 i ≠ 0).card = 2 * k₀ := by
    have hunion : (Finset.univ.filter fun i : Fin c => (f₀ + f₁).1 i ≠ 0) =
        (Finset.univ.filter fun i : Fin c => f₀.1 i ≠ 0) ∪
        (Finset.univ.filter fun i : Fin c => f₁.1 i ≠ 0) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Submodule.coe_add, Pi.add_apply]
      constructor
      · intro hne
        by_cases h0 : f₀.1 i = 0
        · exact Or.inr fun h1 => hne (by rw [h0, h1, add_zero])
        · exact Or.inl h0
      · rintro (h0 | h1)
        · have h10 : f₁.1 i = 0 := by
            by_contra h1ne
            have hlt := hf₀_supp i h0
            have hge := hf₁_supp i h1ne
            omega
          rwa [h10, add_zero]
        · have h00 : f₀.1 i = 0 := by
            by_contra h0ne
            have hlt := hf₀_supp i h0ne
            have hge := hf₁_supp i h1
            omega
          rwa [h00, zero_add]
    rw [hunion, Finset.card_union_of_disjoint hf₀f₁_disj]
    change k₀ + (Finset.univ.filter fun i : Fin c => f₁.1 i ≠ 0).card = 2 * k₀
    rw [hf₁_card]; omega
  have hwt_sum : deletedPermWeight K c (v₀ + v₁) = 2 * deletedPermWeight K c v₀ := by
    have hmk : (Submodule.Quotient.mk (f₀ + f₁) : DeletedPermModule K c) = v₀ + v₁ := by
      rw [Submodule.Quotient.mk_add, hf₀_mk, hf₁_mk]
    rw [← hmk, deletedPermWeight_eq_card_of_le (f₀ + f₁) (2 * k₀) hf_sum_card (by omega), hwt_v₀]
  have hv₀v₁0 : v₀ + v₁ ≠ 0 := fun h0 => by
    have hwt0 : deletedPermWeight K c (v₀ + v₁) = 0 := by
      rw [h0]
      exact deletedPermWeight_eq_card_of_le (0 : sumZeroSubmodule K c) 0 (by simp) (by omega)
    have h1 := hwt_sum
    rw [hwt0] at h1
    omega
  refine ⟨v₀, v₀ + v₁, hv₀0, hv₀v₁0, hQ'v₀', hQ'sum, ?_⟩
  rw [hwt_sum, hwt_v₀]
  omega

private lemma not_isPreprimitive_orth_of_ClassS {p e d : ℕ} [Fact p.Prime]
    [Nontrivial (Fin d → GaloisField p e)] (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (hLit : Liebeck1985ClassS)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    {H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e)))}
    (hH : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    {H_S : Subgroup (Perm {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})}
    (hH_S : (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1))
    (hcard : Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ^ 8 <
      Nat.card H)
    (M : Subgroup (Perm (Fin d → GaloisField p e)))
    (hG₀_M : (H.comap (projHom (GaloisField p e) (Fin d → GaloisField p e))).map
      (GammaL (GaloisField p e) (Fin d → GaloisField p e)).subtype ≤ M)
    (hM_O : M ≤ GammaOV (GaloisField p e) (Fin d → GaloisField p e) Q)
    (hS : IsAschbacherClassS p e d M) :
    ¬ IsPreprimitive H_S {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  let S_pts := {P : ℙ K V // Q P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH_le_PG
  have hM_sub : M ≤ GammaL K V := hS.2.2.1
  rcases hLit p e d M he (by omega) hS with hlt | ⟨he1, c, hc5, hcd, S_mat, hS_le, hS_norm, φ, eV, heV⟩
  · exfalso
    have hH_le_M : H ≤ (M.subgroupOf (GammaL K V)).map (projHom K V) := by
      rw [← hlift.2]
      exact Subgroup.map_mono (fun g hg => hG₀_M (Subgroup.mem_subgroupOf.1 hg))
    have hcard_H_lt : Nat.card H < (p ^ e) ^ (3 * d) :=
      (Subgroup.card_le_of_le hH_le_M).trans_lt hlt
    have hS_ge := card_S_orth_ge (p := p) (e := e) (d := d) he (by omega) Q hQ
    have hbound : Nat.card H ≤ Nat.card S_pts ^ 8 := by
      calc Nat.card H ≤ (p ^ e) ^ (3 * d) := hcard_H_lt.le
        _ ≤ (p ^ e) ^ (8 * (d - 2)) :=
          Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) (by omega)
        _ = ((p ^ e) ^ (d - 2)) ^ 8 := by rw [← pow_mul (p ^ e), mul_comm 8]
        _ ≤ Nat.card S_pts ^ 8 := Nat.pow_le_pow_left hS_ge 8
    exact absurd hcard (not_lt_of_ge hbound)
  · subst he1
    have hc_bounds : d + 1 ≤ c ∧ c ≤ d + 2 := by rcases hcd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    have hc10 : 10 ≤ c := by omega
    by_cases hd24 : d ≤ 24
    · exfalso
      let M_proj := (M.subgroupOf (GammaL K V)).map (projHom K V)
      have hperm_of_proj : ∀ π : M_proj, ∃ τ : Perm (Fin c),
          ∃ (g : M) (u : Kˣ), projHom K V ⟨g.1, hM_sub g.2⟩ = π.1 ∧
            ∀ x, eV (g.1 (eV.symm x)) = (u : K) • deletedPermLinear K c τ x := by
        rintro ⟨π, hπM⟩
        obtain ⟨⟨g, hg⟩, hgM, rfl⟩ := hπM
        obtain ⟨u, τ, hL⟩ := deletedPerm_M_perm_data (by omega) hM_sub (hS_le.trans inf_le_left)
          hS_norm φ eV heV ⟨g, hgM⟩
        exact ⟨τ, ⟨g, hgM⟩, u, rfl, hL⟩
      let ψ_inj : M_proj → Perm (Fin c) := fun π => (hperm_of_proj π).choose
      have hψ_inj : Function.Injective ψ_inj := by
        intro π₁ π₂ hτ
        obtain ⟨g₁, u₁, hπ₁, hL₁⟩ := (hperm_of_proj π₁).choose_spec
        obtain ⟨g₂, u₂, hπ₂, hL₂⟩ := (hperm_of_proj π₂).choose_spec
        have hτ' : (hperm_of_proj π₁).choose = (hperm_of_proj π₂).choose := hτ
        rw [hτ'] at hL₁
        have hg_rel : ∀ v : V, g₁.1 v = ((u₁ * u₂⁻¹ : Kˣ) : K) • g₂.1 v := by
          intro v
          have h1 := hL₁ (eV v)
          have h2 := hL₂ (eV v)
          simp only [LinearEquiv.symm_apply_apply] at h1 h2
          have h3 : eV (g₁.1 v) = eV (((u₁ * u₂⁻¹ : Kˣ) : K) • g₂.1 v) := by
            rw [map_smul, h1, h2, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
          exact eV.injective h3
        let g₁g : GammaL K V := ⟨g₁.1, hM_sub g₁.2⟩
        let g₂g : GammaL K V := ⟨g₂.1, hM_sub g₂.2⟩
        have hgam_eq : g₁g = scalarHom K V (u₁ * u₂⁻¹) * g₂g :=
          Subtype.ext (Equiv.ext hg_rel)
        have hproj_eq : projHom K V g₁g = projHom K V g₂g := by
          rw [hgam_eq, map_mul, @projHom_scalarHom K V _ _ _ _, one_mul]
        exact Subtype.ext (hπ₁.symm.trans (hproj_eq.trans hπ₂))
      have hH_le_M : H ≤ (M.subgroupOf (GammaL K V)).map (projHom K V) := by
        rw [← hlift.2]
        exact Subgroup.map_mono (fun g hg => hG₀_M (Subgroup.mem_subgroupOf.1 hg))
      have hcard_H_le : Nat.card H ≤ c.factorial := by
        have h1 : Nat.card H ≤ Nat.card M_proj := Subgroup.card_le_of_le hH_le_M
        have h2 : Nat.card M_proj ≤ Nat.card (Perm (Fin c)) :=
          Nat.card_le_card_of_injective ψ_inj hψ_inj
        have h2' : Nat.card M_proj ≤ c.factorial := by
          rwa [Nat.card_perm, Nat.card_fin] at h2
        exact h1.trans h2'
      have hfact_lt : c.factorial < 2 ^ (8 * (d - 2)) :=
        (Nat.factorial_le hc_bounds.2).trans_lt (factorial_add_two_lt_pow hd9 hd24)
      have hS_ge := card_S_orth_ge (p := p) (e := 1) (d := d) (by omega) (by omega) Q hQ
      have hp2 : 2 ≤ p := (Fact.out (p := Nat.Prime p)).two_le
      have hbound : Nat.card H < Nat.card S_pts ^ 8 := by
        calc Nat.card H ≤ c.factorial := hcard_H_le
          _ < 2 ^ (8 * (d - 2)) := hfact_lt
          _ ≤ (p ^ 1) ^ (8 * (d - 2)) := Nat.pow_le_pow_left (by simpa using hp2) _
          _ = ((p ^ 1) ^ (d - 2)) ^ 8 := by rw [← pow_mul (p ^ 1), mul_comm 8]
          _ ≤ Nat.card S_pts ^ 8 := Nat.pow_le_pow_left hS_ge 8
      exact absurd hcard (not_lt_of_ge hbound.le)
    · have hd25 : 25 ≤ d := by omega
      have hc26 : 26 ≤ c := by omega
      have hQ_nzero : ∃ x₀ : V, Q x₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        have hpol0 : ∀ x y : V, QuadraticMap.polarBilin Q x y = 0 := fun x y => by
          rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hall (x + y), hall x,
            hall y, sub_zero, sub_zero]
        obtain ⟨x, hx0⟩ := exists_ne (0 : V)
        obtain ⟨y, hy⟩ : ∃ y : V, QuadraticMap.polarBilin Q x y ≠ 0 := by
          by_contra h; push Not at h; exact hx0 (hQ.1 x h)
        exact hy (hpol0 x y)
      obtain ⟨x₀, hx₀⟩ := hQ_nzero
      have hS_mult_one : ∀ s : S_mat, ∀ v : V, Q (s.1 v) = Q v := by
        have hsub_aut : Subsingleton (K ≃+* K) := by
          haveI : Finite (K ≃+* K) := Finite.of_injective _ DFunLike.coe_injective
          haveI : Fintype (K ≃+* K) := Fintype.ofFinite _
          exact Fintype.card_le_one_iff_subsingleton.1
            (by rw [Fintype.card_eq_nat_card]; exact (card_ringAut_galoisField p one_ne_zero).le)
        have hmult_ex : ∀ s : S_mat, ∃ μ : Kˣ, ∀ v : V, Q (s.1 v) = (μ : K) * Q v := fun s => by
          obtain ⟨_, τ, μ, hμ0, _, hQ_map⟩ := hM_O (hS_le.trans inf_le_left s.2)
          have hτ_id : τ = RingEquiv.refl K := Subsingleton.elim τ (RingEquiv.refl K)
          refine ⟨Units.mk0 μ hμ0, fun v => ?_⟩
          have h1 := hQ_map v
          rwa [hτ_id, RingEquiv.refl_apply] at h1
        let μ_hom : S_mat →* Kˣ :=
          { toFun := fun s => (hmult_ex s).choose
            map_one' := by
              have h1 := (hmult_ex 1).choose_spec x₀
              change Q x₀ = ((hmult_ex 1).choose : K) * Q x₀ at h1
              exact Units.ext ((mul_right_cancel₀ hx₀ (by simpa using h1)).symm)
            map_mul' := fun a b => by
              have hab := (hmult_ex (a * b)).choose_spec x₀
              have ha := (hmult_ex a).choose_spec (b.1 x₀)
              have hb := (hmult_ex b).choose_spec x₀
              have h_eq : ((hmult_ex (a * b)).choose : K) * Q x₀ =
                  ((hmult_ex a).choose : K) * ((hmult_ex b).choose : K) * Q x₀ := by
                calc ((hmult_ex (a * b)).choose : K) * Q x₀ = Q ((a * b).1 x₀) := hab.symm
                  _ = Q (a.1 (b.1 x₀)) := rfl
                  _ = ((hmult_ex a).choose : K) * Q (b.1 x₀) := ha
                  _ = ((hmult_ex a).choose : K) * ((hmult_ex b).choose : K) * Q x₀ := by rw [hb, mul_assoc]
              exact Units.ext (mul_right_cancel₀ hx₀ h_eq) }
        intro s v
        let ψ : alternatingGroup (Fin c) →* Kˣ := μ_hom.comp φ.symm.toMonoidHom
        have hμ1 : μ_hom s = 1 := by
          have hker : commutator (alternatingGroup (Fin c)) ≤ ψ.ker :=
            Subgroup.commutator_le.2 fun a _ b _ => by
              rw [MonoidHom.mem_ker, commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv]
              calc ψ a * ψ b * (ψ a)⁻¹ * (ψ b)⁻¹
                  = (ψ b * ψ a) * (ψ a)⁻¹ * (ψ b)⁻¹ := by rw [mul_comm (ψ a) (ψ b)]
                _ = (ψ b * (ψ a * (ψ a)⁻¹)) * (ψ b)⁻¹ := by rw [mul_assoc (ψ b)]
                _ = 1 := by rw [mul_inv_cancel, mul_one, mul_inv_cancel]
          rw [commutator_def, commutator_alternating_eq_top (by omega)] at hker
          have h1 : ψ (φ s) = 1 := hker (Subgroup.mem_top (φ s))
          simpa [ψ] using h1
        have hspec := (hmult_ex s).choose_spec v
        have hμval : ((hmult_ex s).choose : K) = 1 := congrArg Units.val hμ1
        rwa [hμval, one_mul] at hspec
      let Q' : QuadraticForm K (DeletedPermModule K c) := Q.comp eV.symm.toLinearMap
      have hQ'_inv : ∀ τ : alternatingGroup (Fin c), ∀ x : DeletedPermModule K c,
          Q' (deletedPermLinear K c τ x) = Q' x := fun τ x => by
        let s : S_mat := φ.symm τ
        have h1 : eV (s.1 (eV.symm x)) = deletedPermLinear K c τ x := by
          have h := heV s (eV.symm x)
          rw [eV.apply_symm_apply, φ.apply_symm_apply] at h
          exact h
        change Q (eV.symm (deletedPermLinear K c τ x)) = Q (eV.symm x)
        rw [← h1, eV.symm_apply_apply]
        exact hS_mult_one s (eV.symm x)
      obtain ⟨v₀, w_sum, hv₀0, hw_sum0, hQ'v₀, hQ'w_sum, hwt_ne⟩ :=
        deletedPerm_orth_wt_pair K c hc26 Q' hQ'_inv
      let S_wt : Set S_pts := {P : S_pts | deletedPermWeight K c (eV P.1.rep) = deletedPermWeight K c v₀}
      have hS_inv : ∀ πs ∈ H_S, ∀ P ∈ S_wt, πs P ∈ S_wt := by
        intro πs hπs P hP
        obtain ⟨π, hπH, hπ_eq⟩ := hH_S.2 πs hπs
        obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
        have hgM : g.1 ∈ M := hG₀_M hgG₀
        obtain ⟨u, τ, hL⟩ := deletedPerm_M_perm_data (by omega) hM_sub (hS_le.trans inf_le_left)
          hS_norm φ eV heV ⟨g.1, hgM⟩
        obtain ⟨k, hk⟩ := projPerm_rep_smul g P.1
        change deletedPermWeight K c (eV (πs P).1.rep) = deletedPermWeight K c v₀
        rw [hπ_eq P, hk, map_smul]
        have hgP : eV (g.1 P.1.rep) = (u : K) • deletedPermLinear K c τ (eV P.1.rep) := by
          simpa using hL (eV P.1.rep)
        rw [hgP, smul_smul, ← Units.val_mul, deletedPermWeight_smul, deletedPermWeight_perm]
        exact hP
      let u₁ : V := eV.symm v₀
      have hu₁0 : u₁ ≠ 0 := fun h0 => hv₀0 (by simpa [u₁] using congrArg eV h0)
      have hQu₁ : Q u₁ = 0 := hQ'v₀
      have hQu₁' : Q (Projectivization.mk K u₁ hu₁0).rep = 0 := by
        obtain ⟨k, hk⟩ := rep_mk_smul (K := K) u₁ hu₁0
        rw [hk, QuadraticMap.map_smul, smul_eq_mul, hQu₁, mul_zero]
      have hp₁_mem : (⟨Projectivization.mk K u₁ hu₁0, hQu₁'⟩ : S_pts) ∈ S_wt := by
        obtain ⟨k, hk⟩ := rep_mk_smul (K := K) u₁ hu₁0
        change deletedPermWeight K c (eV (Projectivization.mk K u₁ hu₁0).rep) = deletedPermWeight K c v₀
        rw [hk, map_smul, deletedPermWeight_smul]
        simp [u₁]
      let u₂ : V := eV.symm w_sum
      have hu₂0 : u₂ ≠ 0 := fun h0 => hw_sum0 (by simpa [u₂] using congrArg eV h0)
      have hQu₂ : Q u₂ = 0 := hQ'w_sum
      have hQu₂' : Q (Projectivization.mk K u₂ hu₂0).rep = 0 := by
        obtain ⟨k, hk⟩ := rep_mk_smul (K := K) u₂ hu₂0
        rw [hk, QuadraticMap.map_smul, smul_eq_mul, hQu₂, mul_zero]
      have hp₂_nmem : (⟨Projectivization.mk K u₂ hu₂0, hQu₂'⟩ : S_pts) ∉ S_wt := by
        obtain ⟨k, hk⟩ := rep_mk_smul (K := K) u₂ hu₂0
        change deletedPermWeight K c (eV (Projectivization.mk K u₂ hu₂0).rep) ≠ deletedPermWeight K c v₀
        rw [hk, map_smul, deletedPermWeight_smul]
        simpa [u₂] using hwt_ne
      exact not_isPreprimitive_of_preserves_subset S_wt ⟨_, hp₁_mem⟩ ⟨_, hp₂_nmem⟩ hS_inv

/-- Projective `PSp` certification: if `H ≤ PΓSp(V, B)` (`d ≥ 9`) acts primitively on
`ℙ(V)` with `|H| > |ℙ(V)|^8`, then `PSp(V, B) ≤ H` or `H` preserves a `C₃` field extension. -/
theorem psp_cert_of_aschbacher (hPrimLit : PrimitiveLiterature)
    (p : ℕ) [Fact p.Prime] (e d : ℕ)
    (B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e))
    (he : 1 ≤ e) (hd9 : 9 ≤ d) (hAlt : B.IsAlt) (hNd : B.Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B)
    (hprim : IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H) :
    PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H ∨ PreservesC3FieldExt H := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (GammaSp_le_GammaL B) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hG₀_Sp : G₀ ≤ GammaSp K V B := lift_le_of_proj_le (by rw [Module.finrank_fin_fun]; omega)
    (GammaSp_le_GammaL B) (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact scalarHom_mem_GammaSp B c) hH
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH_le_PG
  by_cases hSp : Sp K V B ≤ G₀
  · left
    intro π hπ
    obtain ⟨g, hg, rfl⟩ := mem_projImage_map (M := Sp K V B)
      (fun _ h => GLV_le_GammaL K V (Sp_le_GLV K V B h)) hπ
    have hgG₀ : g.1 ∈ G₀ := hSp hg
    exact hlift.2 ▸ Subgroup.mem_map_of_mem (projHom K V) hgG₀
  · have hAsch := hPrimLit.aschbacher.2.1 p e d B G₀ he (by omega) hAlt hNd hG₀_Sp hSp
    rcases hAsch with hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨_, hC8⟩ | ⟨M, hG₀_M, _, hS⟩
    · exfalso
      exact not_isPreprimitive_of_C1_PG (fun g hg => GammaSp_le_GammaL B (hG₀_Sp hg)) hlift.2 hC1 hprim
    · exfalso
      obtain ⟨l, W, hl2, hWne, hdim, _, hdisj, _, hperm⟩ := hC2
      exact not_isPreprimitive_of_C2_PG (fun g hg => GammaSp_le_GammaL B (hG₀_Sp hg)) hlift.2
        l W hl2 hWne hdim hdisj hperm hprim
    · right
      obtain ⟨K', _, _, _, _, _, r, hr, hdeg, hG₀_L', _⟩ := hC3
      exact preservesC3FieldExt_or_card_contra he hd9 hH_le_PG K' hr hdeg hG₀_L' hcard
    · exfalso; exact not_isPreprimitive_of_C4_PG (by rw [Module.finrank_fin_fun]; omega) hH_le_PG hC4 hprim
    · exfalso; exact not_isPreprimitive_of_C5_PG (by rw [Module.finrank_fin_fun]; omega) hH_le_PG hC5 hprim
    · exfalso
      have hPG_ge : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ K V) := by
        rw [← Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))]; exact card_PG_ge (by omega)
      have h1 : (p ^ e) ^ (d - 2) ≤ Nat.card (ℙ K V) :=
        (Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) (by omega)).trans hPG_ge
      have h2 := card_C6_contra he hd9 hH_le_PG hC6
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left h1 8)))
    · exfalso
      have hPG_ge : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ K V) := by
        rw [← Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))]; exact card_PG_ge (by omega)
      have h1 : (p ^ e) ^ (d - 2) ≤ Nat.card (ℙ K V) :=
        (Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) (by omega)).trans hPG_ge
      have h2 := card_C7_contra he hd9 hH_le_PG hC7
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left h1 8)))
    · exfalso
      obtain ⟨Q, hQ_pol, hG₀_O⟩ := hC8
      have hH_O : H ≤ PGammaO K V Q := by
        rw [PGammaO, projImage_eq_map (GammaOV K V Q) (fun _ h => h.1)]
        intro π hπH
        obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
        exact ⟨g, hG₀_O hgG₀, rfl⟩
      exact not_isPreprimitive_PG_of_GammaOV (by omega) Q (hQ_pol ▸ hNd) hH_O hprim
    · exfalso
      exact not_isPreprimitive_PG_of_ClassS he hd9 hPrimLit.liebeckClassS hH_le_PG hcard M hG₀_M hS hprim

/-- Projective `PSL` certification: if `H ≤ PΓL(V)` (`d ≥ 9`) acts primitively on `ℙ(V)` with
`|H| > |ℙ(V)|^8`, then `PSL(V) ≤ H`, `H` preserves a `C₃` field extension, or `d` is even and
`PSp(V, B) ≤ H ≤ PΓSp(V, B)`. -/
theorem psl_cert_of_aschbacher (hPrimLit : PrimitiveLiterature)
    (p : ℕ) [Fact p.Prime] (e d : ℕ) (he : 1 ≤ e) (hd9 : 9 ≤ d)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaL (GaloisField p e) (Fin d → GaloisField p e))
    (hprim : IsPreprimitive H (ℙ (GaloisField p e) (Fin d → GaloisField p e)))
    (hcard : Nat.card (ℙ (GaloisField p e) (Fin d → GaloisField p e)) ^ 8 < Nat.card H) :
    PSL (GaloisField p e) (Fin d → GaloisField p e) ≤ H ∨
    PreservesC3FieldExt H ∨
    (Even d ∧ ∃ B : LinearMap.BilinForm (GaloisField p e) (Fin d → GaloisField p e),
      B.IsAlt ∧ B.Nondegenerate ∧
      PSp (GaloisField p e) (Fin d → GaloisField p e) B ≤ H ∧
      H ≤ PGammaSp (GaloisField p e) (Fin d → GaloisField p e) B) := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH
  by_cases hSL : SLV K V ≤ G₀
  · left
    rw [PSL_eq_map]
    rintro _ ⟨g, hgSL, rfl⟩
    have hgG₀ : g.1 ∈ G₀ := hSL hgSL
    exact hlift.2 ▸ Subgroup.mem_map_of_mem (projHom K V) hgG₀
  · have hAsch := hPrimLit.aschbacher.1 p e d G₀ he (by omega)
      (by rintro g ⟨⟨g, hg⟩, -, rfl⟩; exact hg) hSL
    rcases hAsch with hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | hC8 | ⟨M, hG₀_M, hS⟩
    · exfalso
      exact not_isPreprimitive_of_C1_PG (by rintro g ⟨⟨g, hg⟩, -, rfl⟩; exact hg) hlift.2 hC1 hprim
    · exfalso
      obtain ⟨l, W, hl2, hWne, hdim, _, hdisj, hperm⟩ := hC2
      exact not_isPreprimitive_of_C2_PG (by rintro g ⟨⟨g, hg⟩, -, rfl⟩; exact hg) hlift.2
        l W hl2 hWne hdim hdisj hperm hprim
    · right; left
      obtain ⟨K', _, _, _, _, _, r, hr, hdeg, hG₀_L'⟩ := hC3
      exact preservesC3FieldExt_or_card_contra he hd9 hH K' hr hdeg hG₀_L' hcard
    · exfalso; exact not_isPreprimitive_of_C4_PG (by rw [Module.finrank_fin_fun]; omega) hH hC4 hprim
    · exfalso; exact not_isPreprimitive_of_C5_PG (by rw [Module.finrank_fin_fun]; omega) hH hC5 hprim
    · exfalso
      have hPG_ge : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ K V) := by
        rw [← Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))]; exact card_PG_ge (by omega)
      have h1 : (p ^ e) ^ (d - 2) ≤ Nat.card (ℙ K V) :=
        (Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) (by omega)).trans hPG_ge
      have h2 := card_C6_contra he hd9 hH hC6
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left h1 8)))
    · exfalso
      have hPG_ge : (p ^ e) ^ (d - 1) ≤ Nat.card (ℙ K V) := by
        rw [← Fintype.card_eq_nat_card.trans (GaloisField.card p e (by omega))]; exact card_PG_ge (by omega)
      have h1 : (p ^ e) ^ (d - 2) ≤ Nat.card (ℙ K V) :=
        (Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) (by omega)).trans hPG_ge
      have h2 := card_C7_contra he hd9 hH hC7
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left h1 8)))
    · rcases hC8 with ⟨hEven, B, hAlt, hNd, hG₀_Sp⟩ | ⟨f, σ, B, rfl, hσ, hne, hB, hG₀_U⟩ | ⟨Q, hQ, hG₀_O⟩
      · have hH_Sp : H ≤ PGammaSp K V B := by
          rw [PGammaSp, projImage_eq_map _ (GammaSp_le_GammaL B)]
          intro π hπH
          obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
          exact ⟨g, hG₀_Sp hgG₀, rfl⟩
        rcases psp_cert_of_aschbacher hPrimLit p e d B he hd9 hAlt hNd H hH_Sp hprim hcard with
          hPSp | hC3
        · exact Or.inr (Or.inr ⟨hEven, B, hAlt, hNd, hPSp, hH_Sp⟩)
        · exact Or.inr (Or.inl hC3)
      · exfalso
        have hH_U : H ≤ PGammaU K V B := by
          rw [PGammaU, projImage_eq_map (GammaUV K V B) (fun _ h => h.1)]
          intro π hπH
          obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
          exact ⟨g, hG₀_U hgG₀, rfl⟩
        exact not_isPreprimitive_PG_of_GammaUV (by omega) σ hσ hne B hB hH_U hprim
      · exfalso
        have hH_O : H ≤ PGammaO K V Q := by
          rw [PGammaO, projImage_eq_map (GammaOV K V Q) (fun _ h => h.1)]
          intro π hπH
          obtain ⟨g, hgG₀, rfl⟩ := (hlift.2 ▸ hπH : π ∈ (G₀.subgroupOf (GammaL K V)).map (projHom K V))
          exact ⟨g, hG₀_O hgG₀, rfl⟩
        exact not_isPreprimitive_PG_of_GammaOV (by omega) Q hQ hH_O hprim
    · exfalso
      exact not_isPreprimitive_PG_of_ClassS he hd9 hPrimLit.liebeckClassS hH hcard M hG₀_M hS hprim

/-- Polar `PSU` certification: if `H ≤ PΓU(V, B)` (`d ≥ 9`) acts primitively on its orbit
`S_pts` of isotropic projective points with `|H| > |S_pts|^8`, then `PSU(V, B) ≤ H`. -/
theorem psu_cert_of_aschbacher (hPrimLit : PrimitiveLiterature)
    (p : ℕ) [Fact p.Prime] (f d : ℕ)
    (σ : GaloisField p (2 * f) ≃+* GaloisField p (2 * f))
    (B : (Fin d → GaloisField p (2 * f)) → (Fin d → GaloisField p (2 * f)) → GaloisField p (2 * f))
    (hf : 1 ≤ f) (hd9 : 9 ≤ d) (hσ : σ.symm = σ) (hne : σ ≠ RingEquiv.refl _)
    (hB : IsHermitianForm σ B)
    (H : Subgroup (Perm (ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)))))
    (hH : H ≤ PGammaU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B)
    (hinvS : ∀ π ∈ H, ∀ P : {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0},
      B (π P.1).rep (π P.1).rep = 0)
    (hprimS : ∃ H_S : Subgroup (Perm {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0}),
      (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1) ∧
      IsPreprimitive H_S {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0})
    (hcard : Nat.card {P : ℙ (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) // B P.rep P.rep = 0} ^ 8 <
      Nat.card H) :
    PSU (GaloisField p (2 * f)) (Fin d → GaloisField p (2 * f)) B ≤ H := by
  classical
  let K := GaloisField p (2 * f)
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let S_pts := {P : ℙ K V // B P.rep P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨H_S, hH_S1, hH_S2, hprim⟩ := hprimS
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaUV K V B) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hG₀_U : G₀ ≤ GammaUV K V B := lift_le_of_proj_le (by rw [Module.finrank_fin_fun]; omega)
    (M := GammaUV K V B) (fun _ h => h.1)
    (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact scalarHom_mem_GammaUV hB c) hH
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH_le_PG
  by_cases hSU : SUV K V B ≤ G₀
  · intro π hπ
    obtain ⟨g, hg, rfl⟩ := mem_projImage_map (M := SUV K V B)
      (fun _ h => GLV_le_GammaL K V (SLV_le_GLV K V h.2)) hπ
    have hgG₀ : g.1 ∈ G₀ := hSU hg
    exact hlift.2 ▸ Subgroup.mem_map_of_mem (projHom K V) hgG₀
  · exfalso
    have hS_ge : (p ^ (2 * f)) ^ (d - 2) ≤ Nat.card S_pts := by
      have h1 := card_S_unitary_ge (p := p) (f := f) (d := d) hf (by omega) σ hσ hne B hB
      have h2 : (p ^ (2 * f)) ^ (d - 2) ≤ (p ^ f) ^ (2 * d - 3) := by
        rw [← pow_mul, ← pow_mul]
        have hexp : 2 * f * (d - 2) ≤ f * (2 * d - 3) := by
          have hd23 : 2 * (d - 2) ≤ 2 * d - 3 := by omega
          calc 2 * f * (d - 2) = f * (2 * (d - 2)) := by ring
            _ ≤ f * (2 * d - 3) := Nat.mul_le_mul_left f hd23
        exact Nat.pow_le_pow_right (Fact.out (p := Nat.Prime p)).pos hexp
      exact h2.trans h1
    have hAsch := hPrimLit.aschbacher.2.2.1 p f d σ B G₀ hf (by omega) hσ hne hB hG₀_U hSU
    rcases hAsch with hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨M, hG₀_M, _, hS⟩
    · exact not_isPreprimitive_of_C1_hermitian hσ hne hB (by rw [Module.finrank_fin_fun]; omega)
        hG₀_U hlift.2 hinvS hH_S2 hC1 hprim
    · exact not_isPreprimitive_of_C2Form_hermitian hσ hne hB (by rw [Module.finrank_fin_fun]; omega)
        (fun g hg => (hG₀_U hg).1) hlift.2 hinvS hH_S2 hC2 hprim
    · exact not_isPreprimitive_of_C3U hf hd9 σ hσ hne B hB hH ⟨hH_S1, hH_S2⟩ hcard hC3 hprim
    · exact not_isPreprimitive_of_C4U (by rw [Module.finrank_fin_fun]; omega) hσ hne hB hH
        ⟨hH_S1, hH_S2⟩ hC4 hprim
    · exact not_isPreprimitive_of_C5U hf hd9 σ hσ hne B hB hH ⟨hH_S1, hH_S2⟩ hC5 hprim
    · have h2 := card_C6_contra (p := p) (e := 2 * f) (d := d) (by omega) hd9 hH_le_PG hC6
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left hS_ge 8)))
    · have h2 := card_C7_contra (p := p) (e := 2 * f) (d := d) (by omega) hd9 hH_le_PG hC7
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left hS_ge 8)))
    · rcases hPrimLit.liebeckClassS p (2 * f) d M (by omega) (by omega) hS with
        hlt | ⟨he1, _⟩
      · have hH_le_M : H ≤ (M.subgroupOf (GammaL K V)).map (projHom K V) := by
          rw [← hlift.2]
          exact Subgroup.map_mono (fun g hg => hG₀_M (Subgroup.mem_subgroupOf.1 hg))
        have hcard_H_lt : Nat.card H < (p ^ (2 * f)) ^ (3 * d) :=
          (Subgroup.card_le_of_le hH_le_M).trans_lt hlt
        have hbound : Nat.card H ≤ Nat.card S_pts ^ 8 := by
          calc Nat.card H ≤ (p ^ (2 * f)) ^ (3 * d) := hcard_H_lt.le
            _ ≤ (p ^ (2 * f)) ^ (8 * (d - 2)) :=
              Nat.pow_le_pow_right (Nat.pow_pos (Fact.out (p := Nat.Prime p)).pos) (by omega)
            _ = ((p ^ (2 * f)) ^ (d - 2)) ^ 8 := by rw [← pow_mul (p ^ (2 * f)), mul_comm 8]
            _ ≤ Nat.card S_pts ^ 8 := Nat.pow_le_pow_left hS_ge 8
        exact absurd hcard (not_lt_of_ge hbound)
      · omega

/-- Polar `PΩ` certification: if `H ≤ PΓO(V, Q)` (`d ≥ 9`) acts primitively on its orbit
`S_pts` of singular projective points with `|H| > |S_pts|^8`, then `PΩ(V, Q) ≤ H`. -/
theorem pomega_cert_of_aschbacher (hPrimLit : PrimitiveLiterature)
    (p : ℕ) [Fact p.Prime] (e d : ℕ)
    (Q : QuadraticForm (GaloisField p e) (Fin d → GaloisField p e))
    (he : 1 ≤ e) (hd9 : 9 ≤ d) (hQ : (QuadraticMap.polarBilin Q).Nondegenerate)
    (H : Subgroup (Perm (ℙ (GaloisField p e) (Fin d → GaloisField p e))))
    (hH : H ≤ PGammaO (GaloisField p e) (Fin d → GaloisField p e) Q)
    (hinvS : ∀ π ∈ H, ∀ P : {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0},
      Q (π P.1).rep = 0)
    (hprimS : ∃ H_S : Subgroup (Perm {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0}),
      (∀ π ∈ H, ∃ πs ∈ H_S, ∀ P, (πs P).1 = π P.1) ∧
      (∀ πs ∈ H_S, ∃ π ∈ H, ∀ P, (πs P).1 = π P.1) ∧
      IsPreprimitive H_S {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0})
    (hcard : Nat.card {P : ℙ (GaloisField p e) (Fin d → GaloisField p e) // Q P.rep = 0} ^ 8 <
      Nat.card H) :
    POmega (GaloisField p e) (Fin d → GaloisField p e) Q ≤ H := by
  classical
  let K := GaloisField p e
  let V := Fin d → K
  haveI : Fintype K := Fintype.ofFinite K
  haveI : Nontrivial V := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero (congrFun h ⟨0, by omega⟩)⟩⟩
  let S_pts := {P : ℙ K V // Q P.rep = 0}
  let G₀ := (H.comap (projHom K V)).map (GammaL K V).subtype
  obtain ⟨H_S, hH_S1, hH_S2, hprim⟩ := hprimS
  have hH_le_PG : H ≤ PGammaL K V := fun x hx => by
    obtain ⟨g, _, rfl⟩ := mem_projImage_map (M := GammaOV K V Q) (fun _ h => h.1) (hH hx)
    rw [@PGammaL_eq_range K V _ _ _]
    exact ⟨g, rfl⟩
  have hG₀_O : G₀ ≤ GammaOV K V Q := lift_le_of_proj_le (by rw [Module.finrank_fin_fun]; omega)
    (M := GammaOV K V Q) (fun _ h => h.1)
    (by rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩; exact scalarHom_mem_GammaOV Q c) hH
  have hlift := lift_PGammaL_card_and_proj (by rw [Module.finrank_fin_fun]; omega) hH_le_PG
  by_cases hOm : OmegaV K V Q ≤ G₀
  · intro π hπ
    obtain ⟨g, hg, rfl⟩ := mem_projImage_map (M := OmegaV K V Q)
      (fun _ h => GLV_le_GammaL K V (OmegaV_le_GLV K V Q h)) hπ
    have hgG₀ : g.1 ∈ G₀ := hOm hg
    exact hlift.2 ▸ Subgroup.mem_map_of_mem (projHom K V) hgG₀
  · exfalso
    have hS_ge := card_S_orth_ge (p := p) (e := e) (d := d) he (by omega) Q hQ
    have hAsch := hPrimLit.aschbacher.2.2.2 p e d Q G₀ he (by omega) hQ hG₀_O hOm
    rcases hAsch with hC1 | hC2 | hC3 | hC4 | hC5 | hC6 | hC7 | ⟨M, hG₀_M, hM_O, hS⟩
    · exact not_isPreprimitive_of_C1_quadratic Q hQ (by rw [Module.finrank_fin_fun]; omega)
        hG₀_O hlift.2 hinvS hH_S2 hC1 hprim
    · exact not_isPreprimitive_of_C2Form_quadratic hd9 Q hH hinvS ⟨hH_S1, hH_S2⟩ hC2 hprim
    · exact not_isPreprimitive_of_C3O he hd9 Q hQ hH ⟨hH_S1, hH_S2⟩ hcard hC3 hprim
    · exact not_isPreprimitive_of_C4O (by rw [Module.finrank_fin_fun]; omega) hQ hH
        ⟨hH_S1, hH_S2⟩ hC4 hprim
    · exact not_isPreprimitive_of_C5O he hd9 Q hQ hH ⟨hH_S1, hH_S2⟩ hC5 hprim
    · have h2 := card_C6_contra he hd9 hH_le_PG hC6
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left hS_ge 8)))
    · have h2 := card_C7_contra he hd9 hH_le_PG hC7
      exact absurd hcard (not_lt_of_ge (h2.trans (Nat.pow_le_pow_left hS_ge 8)))
    · exact not_isPreprimitive_orth_of_ClassS he hd9 hPrimLit.liebeckClassS Q hQ hH
        ⟨hH_S1, hH_S2⟩ hcard M hG₀_M hM_O hS hprim

/-- Complete constructive proof of `AschbacherClassical1984` from `PrimitiveLiterature`. -/
theorem aschbacherClassical_proved (hPrimLit : PrimitiveLiterature) :
    AschbacherClassical1984 :=
  ⟨fha_prime_of_aschbacher hPrimLit,
   fun p _ e d he hd9 H hH hprim hcard =>
     psl_cert_of_aschbacher hPrimLit p e d he hd9 H hH hprim hcard,
   fun p _ e d B he hd9 hAlt hNd H hH hprim hcard =>
     psp_cert_of_aschbacher hPrimLit p e d B he hd9 hAlt hNd H hH hprim hcard,
   fun p _ f d σ B hf hd9 hσ hne hB H hH hinvS hprimS hcard =>
     psu_cert_of_aschbacher hPrimLit p f d σ B hf hd9 hσ hne hB H hH hinvS hprimS hcard,
   fun p _ e d Q he hd9 hQ H hH hinvS hprimS hcard =>
     pomega_cert_of_aschbacher hPrimLit p e d Q he hd9 hQ H hH hinvS hprimS hcard⟩

end PolarAndProjCert

end GaloisGroups.E2E.Primitive

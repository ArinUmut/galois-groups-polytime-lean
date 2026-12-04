import Mathlib
import GaloisGroups.E2E.Primitive.PolyTools
import GaloisGroups.E2E.Primitive.WreathLift.GroupHelpers
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Main.GroupOrder

/-!
# Giant-Core Tree Foundations: `P^*` class, strict `RootTree`, potential `Φ`, and arithmetic bounds

This module formalizes the group-theoretic, combinatorial, and potential foundations of
`GiantCoreTree` (`O2_GiantCoreTree.md` §§1–2) without CFSG and without Jordan–Hölder:

1. `IsSubnormal` and `InPStar` (every subnormal subgroup is perfect), with elementary closure
   theorems (subsingleton, nonabelian simple / `A_d` for `d ≥ 5`, `MulEquiv`, surjective homs,
   subnormal subgroups, group extensions, hom kernel/range, filtrations, vanishing of abelian
   characters, and containment in `derivedSeries H m`).
2. Strict rooted block trees `RootTree n`, `TreeMapsTo`, `autTree`, `fixKer`, computable
   `topPermOfTree`, `topHom`, and Subcase III.2 strict subtree transport.
3. Exact power-of-2 tree potential `phi` and `treePotential`, universal bounds (Lemma 2.1),
   subgroup monotonicity (Lemma 2.2), conjugation invariance, `1/4` root-refinement drops
   (Lemma 2.3), Case II small-degree and Praeger–Saxl bounds, Subcase III.2 ambient bound,
   and circuit-size / bit-height inductive inequalities (Theorem 2.4 Parts 4–5).
4. Bridges `isGiant_iff_card_ge` and `isPreprimitive_of_findBlockSystemP_none` connecting
   computable BSGS tests (`groupOrderP`, `findBlockSystemP`) to `IsGiant` and `IsPreprimitive`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive

open Equiv MulAction Finset BigOperators
open GaloisGroups GaloisGroups.E2E

/-! ## 1. `IsSubnormal`, `InPStar`, and `O2_GiantCoreTree.md` Lemma 1.2 -/

section PStarClass

/-- Inductive subnormality predicate on subgroups of a group `G`: `⊤` is subnormal, and a subgroup
normal inside a subnormal subgroup is subnormal. -/
inductive IsSubnormal {G : Type*} [Group G] : Subgroup G → Prop
  | top : IsSubnormal ⊤
  | normal_of {N M : Subgroup G} (hM : IsSubnormal M) (hNM : N ≤ M)
      (hnorm : ∀ m ∈ M, ∀ n ∈ N, m * n * m⁻¹ ∈ N) : IsSubnormal N

/-- The class `P^*` of groups whose subnormal subgroups are all perfect (`⁅N, N⁆ = N`). -/
def InPStar (G : Type*) [Group G] : Prop :=
  ∀ N : Subgroup G, IsSubnormal N → ⁅N, N⁆ = N

theorem isSubnormal_of_normal {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] :
    IsSubnormal N :=
  IsSubnormal.normal_of IsSubnormal.top le_top fun m _ n hn => hN.conj_mem n hn m

theorem isSubnormal_trans {G : Type*} [Group G] {M : Subgroup G} (hM : IsSubnormal M)
    {K : Subgroup M} (hK : IsSubnormal K) : IsSubnormal (K.map M.subtype) := by
  induction hK with
  | top =>
    have htop : (⊤ : Subgroup M).map M.subtype = M := by ext x; simp
    rwa [htop]
  | @normal_of N₁ N₂ _ hle hnorm ih =>
    refine IsSubnormal.normal_of ih (Subgroup.map_mono hle) ?_
    rintro m ⟨m', hm', rfl⟩ n ⟨n', hn', rfl⟩
    refine ⟨m' * n' * m'⁻¹, hnorm m' hm' n' hn', ?_⟩
    simp [map_mul, map_inv]

theorem isSubnormal_comap {G H : Type*} [Group G] [Group H] (f : G →* H)
    {N : Subgroup H} (hN : IsSubnormal N) : IsSubnormal (N.comap f) := by
  induction hN with
  | top => simpa using IsSubnormal.top
  | @normal_of N₁ N₂ _ hle hnorm ih =>
    refine IsSubnormal.normal_of ih (Subgroup.comap_mono hle) fun m hm n hn => ?_
    change f (m * n * m⁻¹) ∈ N₁
    rw [map_mul, map_mul, map_inv]
    exact hnorm (f m) hm (f n) hn

theorem isSubnormal_map_of_surjective {G H : Type*} [Group G] [Group H] {f : G →* H}
    (hf : Function.Surjective f) {N : Subgroup G} (hN : IsSubnormal N) :
    IsSubnormal (N.map f) := by
  induction hN with
  | top =>
    have htop : (⊤ : Subgroup G).map f = ⊤ := by
      ext y; simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, iff_true]; exact hf y
    rw [htop]; exact IsSubnormal.top
  | @normal_of N₁ N₂ _ hle hnorm ih =>
    refine IsSubnormal.normal_of ih (Subgroup.map_mono hle) ?_
    rintro _ ⟨m, hm, rfl⟩ _ ⟨n, hn, rfl⟩
    exact ⟨m * n * m⁻¹, hnorm m hm n hn, by simp [map_mul, map_inv]⟩

theorem inPStar_subsingleton {G : Type*} [Group G] [Subsingleton G] : InPStar G := by
  intro N _
  ext x; simp [Subsingleton.elim x 1]

theorem inPStar_of_isSimple_perfect {G : Type*} [Group G] [IsSimpleGroup G]
    (hperf : ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤) : InPStar G := by
  have htrich : ∀ N : Subgroup G, IsSubnormal N → N = ⊥ ∨ N = ⊤ := by
    intro N hN
    induction hN with
    | top => right; rfl
    | @normal_of N₁ N₂ _ hle hnorm ih =>
      rcases ih with rfl | rfl
      · left; exact le_bot_iff.1 hle
      · have : N₁.Normal := ⟨fun n hn g => hnorm g (Subgroup.mem_top g) n hn⟩
        exact IsSimpleGroup.eq_bot_or_eq_top_of_normal N₁
  intro N hN
  rcases htrich N hN with rfl | rfl
  · simp
  · exact hperf

theorem inPStar_alternatingGroup {d : ℕ} (h5 : 5 ≤ d) : InPStar (alternatingGroup (Fin d)) := by
  have hcard : 5 ≤ Nat.card (Fin d) := by simpa using h5
  have : IsSimpleGroup (alternatingGroup (Fin d)) := alternatingGroup.isSimpleGroup hcard
  exact inPStar_of_isSimple_perfect (commutator_alternatingGroup_eq_top hcard)

theorem inPStar_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    (h1 : InPStar G₁) : InPStar G₂ := by
  intro N hN
  have hK : IsSubnormal (N.comap e.toMonoidHom) := isSubnormal_comap e.toMonoidHom hN
  have hperf := h1 _ hK
  have hmap : (N.comap e.toMonoidHom).map e.toMonoidHom = N := by
    ext y; simp only [Subgroup.mem_map, Subgroup.mem_comap]
    exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ⟨e.symm y, by simpa using hy, by simp⟩⟩
  rw [← hmap, ← Subgroup.map_commutator, hperf]

theorem inPStar_of_surjective {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (hG : InPStar G) : InPStar H := by
  intro N hN
  have hK : IsSubnormal (N.comap f) := isSubnormal_comap f hN
  have hperf := hG _ hK
  have hmap : (N.comap f).map f = N := by
    ext y; simp only [Subgroup.mem_map, Subgroup.mem_comap]
    refine ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx, fun hy => ?_⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨x, hy, rfl⟩
  rw [← hmap, ← Subgroup.map_commutator, hperf]

theorem inPStar_of_isSubnormal {G : Type*} [Group G] {M : Subgroup G}
    (hG : InPStar G) (hM : IsSubnormal M) : InPStar M := by
  intro K hK
  have hperf := hG (K.map M.subtype) (isSubnormal_trans hM hK)
  apply Subgroup.map_injective M.subtype_injective
  rw [Subgroup.map_commutator, hperf]

/-- **Extension closure of `P^*`** (Lemma 1.2, proved without Jordan–Hölder). -/
theorem inPStar_of_extension {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (hN : InPStar N) (hQ : InPStar (G ⧸ N)) : InPStar G := by
  intro H hH
  apply le_antisymm
  · rw [Subgroup.commutator_le]
    intro x hx y hy
    simp only [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
  · intro h hh
    let q : G →* G ⧸ N := QuotientGroup.mk' N
    have hq_surj : Function.Surjective q := QuotientGroup.mk'_surjective N
    have hHq := hQ (H.map q) (isSubnormal_map_of_surjective hq_surj hH)
    rw [← Subgroup.map_commutator] at hHq
    have hmem_map : q h ∈ (⁅H, H⁆ : Subgroup G).map q := hHq ▸ ⟨h, hh, rfl⟩
    obtain ⟨c, hc, hqc⟩ := hmem_map
    have hcH : c ∈ H := by
      have hle : ⁅H, H⁆ ≤ H := by
        rw [Subgroup.commutator_le]; intro x hx y hy
        simp only [commutatorElement_def]
        exact H.mul_mem (H.mul_mem (H.mul_mem hx hy) (H.inv_mem hx)) (H.inv_mem hy)
      exact hle hc
    have hcinv_h_N : c⁻¹ * h ∈ N := by
      have h1 : q (c⁻¹ * h) = 1 := by rw [map_mul, map_inv, hqc, inv_mul_cancel]
      exact (QuotientGroup.eq_one_iff _).1 h1
    have hcinv_h_H : c⁻¹ * h ∈ H := H.mul_mem (H.inv_mem hcH) hh
    -- `H.subgroupOf N` is subnormal in `N`, so `⁅H.subgroupOf N, H.subgroupOf N⁆ = H.subgroupOf N`
    have hHN_sub : IsSubnormal (H.comap N.subtype) := isSubnormal_comap N.subtype hH
    have hHN_perf : ⁅H.comap N.subtype, H.comap N.subtype⁆ = H.comap N.subtype := hN _ hHN_sub
    have hHN_in : (⟨c⁻¹ * h, hcinv_h_N⟩ : N) ∈ ⁅H.comap N.subtype, H.comap N.subtype⁆ :=
      hHN_perf.symm ▸ hcinv_h_H
    have hmap_in : c⁻¹ * h ∈ (⁅H.comap N.subtype, H.comap N.subtype⁆).map N.subtype :=
      ⟨⟨c⁻¹ * h, hcinv_h_N⟩, hHN_in, rfl⟩
    rw [Subgroup.map_commutator] at hmap_in
    have hle_H : (H.comap N.subtype).map N.subtype ≤ H := by
      rintro x ⟨y, hy, rfl⟩; exact hy
    have hcinv_comm : c⁻¹ * h ∈ ⁅H, H⁆ := (Subgroup.commutator_mono hle_H hle_H) hmap_in
    have heq : h = c * (c⁻¹ * h) := by group
    rw [heq]
    exact ⁅H, H⁆.mul_mem hc hcinv_comm

theorem inPStar_of_hom_ker_range {G H : Type*} [Group G] [Group H] (f : G →* H)
    (hker : InPStar f.ker) (hrng : InPStar f.range) : InPStar G :=
  inPStar_of_extension f.ker hker (inPStar_of_mulEquiv (QuotientGroup.quotientKerEquivRange f).symm hrng)

theorem inPStar_perfect {G : Type*} [Group G] (hG : InPStar G) :
    ⁅(⊤ : Subgroup G), (⊤ : Subgroup G)⁆ = ⊤ :=
  hG ⊤ IsSubnormal.top

/-- Every `U ∈ P^*` with `U ≤ H` lies in `χ.ker` for every homomorphism `χ : H →* A` into an
abelian group `A` (`O2_GiantCoreTree.md` Lemma 1.2). -/
theorem inPStar_le_ker_of_commGroup {H A : Type*} [Group H] [CommGroup A]
    (U : Subgroup H) (hU : InPStar U) (χ : H →* A) : U ≤ χ.ker := by
  intro u hu
  change χ u = 1
  let ψ : U →* A := χ.comp U.subtype
  have hcomm : (⁅(⊤ : Subgroup U), (⊤ : Subgroup U)⁆ : Subgroup U) ≤ ψ.ker := by
    rw [Subgroup.commutator_le]
    intro x _ y _
    change ψ (x * y * x⁻¹ * y⁻¹) = 1
    simp [map_mul, map_inv]
  have htop : (⊤ : Subgroup U) ≤ ψ.ker := (inPStar_perfect hU) ▸ hcomm
  exact htop (Subgroup.mem_top ⟨u, hu⟩)

/-- Every `U ∈ P^*` with `U ≤ H` lies in every term of the derived series of `H`. -/
theorem inPStar_le_derivedSeries {H : Type*} [Group H] (U : Subgroup H) (hU : InPStar U) :
    ∀ m : ℕ, U ≤ Subgroup.derivedSeries H m
  | 0 => le_top
  | m + 1 => by
    have hle := inPStar_le_derivedSeries U hU m
    rw [Subgroup.derivedSeries_succ]
    have hperfU : ⁅U, U⁆ = U := by
      have htop : (⊤ : Subgroup U).map U.subtype = U := by ext x; simp
      rw [← htop, ← Subgroup.map_commutator, inPStar_perfect hU]
    rw [← hperfU]
    exact Subgroup.commutator_mono hle hle

/-- **General filtration theorem for `P^*`** (covers both Case I reverse filtration and Subcase III.1
kernel filtration): if `K ⊴ H` and `K = J 0 ≤ J 1 ≤ ⋯ ≤ J k = H` with each `J i ⊴ J (i + 1)` and
`J (i + 1) / J i ∈ P^*`, then `H / K ∈ P^*`. -/
theorem inPStar_quot_of_filtration {G : Type*} [Group G] {H K : Subgroup G}
    (_hKH : K ≤ H) (hKnorm : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K)
    (k : ℕ) (J : ℕ → Subgroup G)
    (hJ0 : J 0 = K) (hJk : J k = H)
    (hJle : ∀ i < k, J i ≤ J (i + 1))
    (hJnorm : ∀ i < k, ∀ m ∈ J (i + 1), ∀ j ∈ J i, m * j * m⁻¹ ∈ J i)
    (hJquot : ∀ i < k, ∃ (Q : Type*) (_ : Group Q) (φ : J (i + 1) →* Q),
      φ.ker = (J i).subgroupOf (J (i + 1)) ∧ InPStar φ.range) :
    haveI : (K.subgroupOf H).Normal := ⟨fun x hx h => hKnorm h.1 h.2 x.1 hx⟩
    InPStar (H ⧸ K.subgroupOf H) := by
  have hJ_le_H : ∀ i ≤ k, J i ≤ H := by
    intro i hi
    induction hdiff : k - i generalizing i with
    | zero =>
      have : i = k := by omega
      subst this; exact hJk.le
    | succ d ih =>
      have hik : i < k := by omega
      exact (hJle i hik).trans (ih (i + 1) (by omega) (by omega))
  have hK_le_J : ∀ i ≤ k, K ≤ J i := by
    intro i hi
    induction i with
    | zero => exact hJ0.symm.le
    | succ i ih => exact (ih (by omega)).trans (hJle i (by omega))
  have hKnorm_J : ∀ i (hi : i ≤ k), (K.subgroupOf (J i)).Normal :=
    fun i hi => ⟨fun x hx h => hKnorm h.1 (hJ_le_H i hi h.2) x.1 hx⟩
  have hstep : ∀ i (hi : i ≤ k),
      letI : (K.subgroupOf (J i)).Normal := hKnorm_J i hi
      InPStar ((J i) ⧸ K.subgroupOf (J i)) := by
    intro i
    induction i with
    | zero =>
      intro hi0
      have : (K.subgroupOf (J 0)).Normal := hKnorm_J 0 hi0
      have : Subsingleton ((J 0) ⧸ K.subgroupOf (J 0)) := by
        refine ⟨fun a b => ?_⟩
        induction a using QuotientGroup.induction_on with | H x =>
        induction b using QuotientGroup.induction_on with | H y =>
        rw [QuotientGroup.eq]
        change (x⁻¹ * y : G) ∈ K
        have hx : x.1 ∈ K := hJ0 ▸ x.2
        have hy : y.1 ∈ K := hJ0 ▸ y.2
        exact K.mul_mem (K.inv_mem hx) hy
      exact inPStar_subsingleton
    | succ i ih =>
      intro hi
      have hik : i < k := by omega
      have hKi : (K.subgroupOf (J i)).Normal := hKnorm_J i (by omega)
      have hKi1 : (K.subgroupOf (J (i + 1))).Normal := hKnorm_J (i + 1) hi
      have hIH : InPStar ((J i) ⧸ K.subgroupOf (J i)) := ih (by omega)
      obtain ⟨Q, hGrpQ, φ, hker, hrng⟩ := hJquot i hik
      -- `φ` kills `K.subgroupOf (J (i + 1))` since `K ≤ J i`
      have hKleker : K.subgroupOf (J (i + 1)) ≤ φ.ker := by
        rw [hker]; intro x hx; exact hK_le_J i (by omega) hx
      let ψ : (J (i + 1) ⧸ K.subgroupOf (J (i + 1))) →* Q :=
        QuotientGroup.lift (K.subgroupOf (J (i + 1))) φ hKleker
      have hψ_rng : ψ.range = φ.range := by
        ext y; constructor
        · rintro ⟨z, rfl⟩
          induction z using QuotientGroup.induction_on with | H x => exact ⟨x, rfl⟩
        · rintro ⟨x, rfl⟩; exact ⟨QuotientGroup.mk x, rfl⟩
      have hψ_rng_pstar : InPStar ψ.range := by
        exact inPStar_of_mulEquiv (MulEquiv.subgroupCongr hψ_rng.symm) hrng
      -- Show `ψ.ker` is isomorphic to `(J i) ⧸ K.subgroupOf (J i)`
      let incl : J i →* J (i + 1) ⧸ K.subgroupOf (J (i + 1)) :=
        (QuotientGroup.mk' (K.subgroupOf (J (i + 1)))).comp (Subgroup.inclusion (hJle i hik))
      have hincl_ker : incl.ker = K.subgroupOf (J i) := by
        ext x
        simp only [MonoidHom.mem_ker, incl, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, Subgroup.coe_inclusion]
      have hincl_rng : incl.range = ψ.ker := by
        ext z
        induction z using QuotientGroup.induction_on with | H x =>
        constructor
        · rintro ⟨y, hy⟩
          have hy' : QuotientGroup.mk (Subgroup.inclusion (hJle i hik) y) =
              (QuotientGroup.mk x : J (i + 1) ⧸ K.subgroupOf (J (i + 1))) := hy
          have hxy : y.1⁻¹ * x.1 ∈ K := by
            simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 hy'
          change x ∈ φ.ker
          rw [hker]
          have : x.1 = y.1 * (y.1⁻¹ * x.1) := by group
          change x.1 ∈ J i
          rw [this]
          exact (J i).mul_mem y.2 (hK_le_J i (by omega) hxy)
        · intro hz
          have hxker : x ∈ φ.ker := hz
          rw [hker] at hxker
          exact ⟨⟨x.1, hxker⟩, rfl⟩
      let eKer : (J i ⧸ K.subgroupOf (J i)) ≃* ψ.ker :=
        (QuotientGroup.quotientMulEquivOfEq hincl_ker.symm).trans
          ((QuotientGroup.quotientKerEquivRange incl).trans (MulEquiv.subgroupCongr hincl_rng))
      exact inPStar_of_hom_ker_range ψ (inPStar_of_mulEquiv eKer hIH) hψ_rng_pstar
  have : (K.subgroupOf (J k)).Normal := hKnorm_J k le_rfl
  have : (K.subgroupOf H).Normal := ⟨fun x hx h => hKnorm h.1 h.2 x.1 hx⟩
  have hFinal : InPStar ((J k) ⧸ K.subgroupOf (J k)) := hstep k le_rfl
  let eH : J k ≃* H := MulEquiv.subgroupCongr hJk
  let eTop : (J k ⧸ K.subgroupOf (J k)) ≃* (H ⧸ K.subgroupOf H) :=
    QuotientGroup.congr (K.subgroupOf (J k)) (K.subgroupOf H) eH (by
      ext x
      simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, eH]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hx; exact ⟨⟨x.1, hJk.symm ▸ x.2⟩, hx, rfl⟩)
  exact inPStar_of_mulEquiv eTop hFinal

/-- Case I reverse-filtration step (`O2_GiantCoreTree.md` Theorem 2.4 Part 1). -/
theorem caseI_reverse_filtration_normal
    {H N Q : Type*} [Group H] [Group N] [Group Q]
    (M_prev : Subgroup H) (M_i M_d : Subgroup M_prev)
    (π : M_prev →* N) (U : Subgroup N) (rest : M_prev →* Q)
    (hMd_le : M_d ≤ M_i)
    (hker_in_Md : ∀ g : M_prev, g ∈ M_i → rest g = 1 → g ∈ M_d)
    (hπ_surj : ∀ u ∈ U, ∃ g ∈ M_i, π g = u) :
    let J : Subgroup M_prev := M_d ⊓ rest.ker
    J = M_i ⊓ rest.ker ∧
      (∀ m ∈ M_i, ∀ j ∈ J, m * j * m⁻¹ ∈ J) ∧
      (∀ u ∈ U, ∀ y ∈ J.map π, u * y * u⁻¹ ∈ J.map π) := by
  intro J
  have hJ_eq : J = M_i ⊓ rest.ker := by
    apply le_antisymm (inf_le_inf_right _ hMd_le)
    intro g ⟨hgMi, hgker⟩
    exact ⟨hker_in_Md g hgMi (MonoidHom.mem_ker.mp hgker), hgker⟩
  have hJ_norm : ∀ m ∈ M_i, ∀ j ∈ J, m * j * m⁻¹ ∈ J := by
    intro m hm j hj
    rw [hJ_eq] at hj ⊢
    rcases hj with ⟨hjMi, hjker⟩
    have hj1 : rest j = 1 := MonoidHom.mem_ker.mp hjker
    refine ⟨M_i.mul_mem (M_i.mul_mem hm hjMi) (M_i.inv_mem hm), ?_⟩
    change rest (m * j * m⁻¹) = 1
    simp [map_mul, map_inv, hj1]
  have hmap_norm : ∀ u ∈ U, ∀ y ∈ J.map π, u * y * u⁻¹ ∈ J.map π := by
    intro u hu y hy
    rcases hπ_surj u hu with ⟨m, hm, rfl⟩
    rcases hy with ⟨j, hj, rfl⟩
    exact ⟨m * j * m⁻¹, hJ_norm m hm j hj, by simp [map_mul, map_inv]⟩
  exact ⟨hJ_eq, hJ_norm, hmap_norm⟩

/-- Subcase III.2 termination index bound (`O2_GiantCoreTree.md` Theorem 2.4):
`[HB1 : U0] ≤ [H : W]` whenever `W ⊓ HB1 ≤ U0 ≤ HB1` and `[W : W ⊓ HB1] ≤ [H : HB1]`. -/
theorem subcaseIII2_index_ge_m {H : Type*} [Group H] [Finite H]
    (W HB1 U0 : Subgroup H) (hU0_le : U0 ≤ HB1) (hW_cap : W ⊓ HB1 ≤ U0)
    (hW_orbit : (W ⊓ HB1).relIndex W ≤ HB1.index) :
    U0.relIndex HB1 ≤ W.index := by
  have h1 : (W ⊓ HB1).index = W.index * (W ⊓ HB1).relIndex W := by
    have hmul := Subgroup.relIndex_mul_index (show W ⊓ HB1 ≤ W from inf_le_left)
    linarith [mul_comm W.index ((W ⊓ HB1).relIndex W)]
  have h2 : (W ⊓ HB1).index = HB1.index * (W ⊓ HB1).relIndex HB1 := by
    have hmul := Subgroup.relIndex_mul_index (show W ⊓ HB1 ≤ HB1 from inf_le_right)
    linarith [mul_comm HB1.index ((W ⊓ HB1).relIndex HB1)]
  have h3 : U0.relIndex HB1 ≤ (W ⊓ HB1).relIndex HB1 := by
    have hmul := Subgroup.relIndex_mul_relIndex (W ⊓ HB1) U0 HB1 hW_cap hU0_le
    have hpos : 0 < (W ⊓ HB1).relIndex U0 := by
      rw [Subgroup.relIndex]
      exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    calc U0.relIndex HB1
        = 1 * U0.relIndex HB1 := (one_mul _).symm
      _ ≤ (W ⊓ HB1).relIndex U0 * U0.relIndex HB1 := Nat.mul_le_mul_right _ hpos
      _ = (W ⊓ HB1).relIndex HB1 := hmul
  have hprod : HB1.index * U0.relIndex HB1 ≤ W.index * HB1.index := by
    calc HB1.index * U0.relIndex HB1
        ≤ HB1.index * (W ⊓ HB1).relIndex HB1 := Nat.mul_le_mul_left _ h3
      _ = (W ⊓ HB1).index := h2.symm
      _ = W.index * (W ⊓ HB1).relIndex W := h1
      _ ≤ W.index * HB1.index := Nat.mul_le_mul_left _ hW_orbit
  have hHB1_pos : 0 < HB1.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  rw [mul_comm W.index HB1.index] at hprod
  exact Nat.le_of_mul_le_mul_left hprod hHB1_pos

end PStarClass

/-! ## 2. Strict rooted block trees (`RootTree n`), `autTree`, `topHom`, and `treePotential` -/

section RootTrees

/-- Rooted block tree on leaves in `Fin n`. Every internal node has a list of child subtrees. -/
inductive RootTree (n : ℕ) : Type
  | leaf (x : Fin n) : RootTree n
  | node (children : List (RootTree n)) : RootTree n

mutual
/-- Ordered list of leaves of a `RootTree n`. -/
def RootTree.leaves {n : ℕ} : RootTree n → List (Fin n)
  | .leaf x => [x]
  | .node cs => RootTree.leavesList cs

/-- Concatenated leaves of a list of subtrees. -/
def RootTree.leavesList {n : ℕ} : List (RootTree n) → List (Fin n)
  | [] => []
  | c :: cs => c.leaves ++ RootTree.leavesList cs
end

mutual
/-- Transport a `RootTree n` by a permutation `g : Perm (Fin n)`. -/
def RootTree.map {n : ℕ} (g : Perm (Fin n)) : RootTree n → RootTree n
  | .leaf x => .leaf (g x)
  | .node cs => .node (RootTree.mapList g cs)

/-- Transport a list of subtrees by `g`. -/
def RootTree.mapList {n : ℕ} (g : Perm (Fin n)) : List (RootTree n) → List (RootTree n)
  | [] => []
  | c :: cs => c.map g :: RootTree.mapList g cs
end

/-- Star tree on a list `S` of leaves: a single leaf if `|S| = 1`, else a root with leaf children. -/
def RootTree.star {n : ℕ} (S : List (Fin n)) : RootTree n :=
  match S with
  | [x] => .leaf x
  | _ => .node (S.map .leaf)

/-- Computable induced permutation on the children of a node `cs` via `induceOnBlocks`. -/
def topPermOfTree {n : ℕ} (cs : List (RootTree n)) (g : Perm (Fin n)) : Perm (Fin cs.length) :=
  (finCongr (List.length_map _)).permCongr (induceOnBlocks (cs.map RootTree.leaves) g)

/-- info: GaloisGroups.E2E.Primitive.RootTree.leaves is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.RootTree.leaves

/-- info: GaloisGroups.E2E.Primitive.RootTree.map is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.RootTree.map

/-- info: GaloisGroups.E2E.Primitive.RootTree.star is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.RootTree.star

/-- info: GaloisGroups.E2E.Primitive.topPermOfTree is computable -/
#guard_msgs in
#assert_computable GaloisGroups.E2E.Primitive.topPermOfTree

theorem RootTree.leavesList_eq_flatMap {n : ℕ} (cs : List (RootTree n)) :
    RootTree.leavesList cs = cs.flatMap RootTree.leaves := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [RootTree.leavesList, ih]

theorem RootTree.mapList_eq_map {n : ℕ} (g : Perm (Fin n)) (cs : List (RootTree n)) :
    RootTree.mapList g cs = cs.map (RootTree.map g) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [RootTree.mapList, ih]

mutual
theorem RootTree.leaves_map {n : ℕ} (g : Perm (Fin n)) :
    ∀ T : RootTree n, (T.map g).leaves = T.leaves.map g
  | .leaf _ => rfl
  | .node cs => RootTree.leavesList_mapList g cs

theorem RootTree.leavesList_mapList {n : ℕ} (g : Perm (Fin n)) :
    ∀ cs : List (RootTree n),
      RootTree.leavesList (RootTree.mapList g cs) = (RootTree.leavesList cs).map g
  | [] => rfl
  | c :: cs => by
      simp only [RootTree.mapList, RootTree.leavesList, List.map_append]
      rw [RootTree.leaves_map g c, RootTree.leavesList_mapList g cs]
end

/-- Validity of a `RootTree n`: every internal node has `≥ 2` children, all children are valid,
and the leaf list has no duplicates. -/
inductive RootTree.Valid {n : ℕ} : RootTree n → Prop
  | leaf (x : Fin n) : RootTree.Valid (.leaf x)
  | node {cs : List (RootTree n)} (h2 : 2 ≤ cs.length)
      (hch : ∀ c ∈ cs, c.Valid) (hnd : (RootTree.node cs).leaves.Nodup) :
      RootTree.Valid (.node cs)

theorem RootTree.leaves_ne_nil_of_valid {n : ℕ} {T : RootTree n} (hV : T.Valid) :
    T.leaves ≠ [] := by
  induction hV with
  | leaf x => simp [RootTree.leaves]
  | @node cs h2 _ _ ih =>
    cases cs with
    | nil => simp at h2
    | cons c tl =>
      simp only [RootTree.leaves, RootTree.leavesList, ne_eq, List.append_eq_nil_iff, not_and]
      intro hc
      exact absurd hc (ih c (by simp))

theorem RootTree.leaves_length_pos_of_valid {n : ℕ} {T : RootTree n} (hV : T.Valid) :
    1 ≤ T.leaves.length :=
  List.length_pos_of_ne_nil (RootTree.leaves_ne_nil_of_valid hV)

theorem RootTree.leaves_nodup_of_valid {n : ℕ} {T : RootTree n} (hV : T.Valid) :
    T.leaves.Nodup := by
  cases hV with
  | leaf x => simp [RootTree.leaves]
  | node _ _ hnd => exact hnd

theorem RootTree.valid_map {n : ℕ} (g : Perm (Fin n)) {T : RootTree n} (hV : T.Valid) :
    (T.map g).Valid := by
  induction hV with
  | leaf x => exact RootTree.Valid.leaf (g x)
  | @node cs h2 _ hnd ih =>
    refine RootTree.Valid.node ?_ ?_ ?_
    · simpa [RootTree.mapList_eq_map] using h2
    · intro c' hc'
      rw [RootTree.mapList_eq_map] at hc'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
      exact ih c hc
    · rw [show RootTree.node (RootTree.mapList g cs) = (RootTree.node cs).map g from rfl,
        RootTree.leaves_map]
      exact hnd.map g.injective

theorem RootTree.valid_star {n : ℕ} {S : List (Fin n)} (hne : S ≠ []) (hnd : S.Nodup) :
    (RootTree.star S).Valid := by
  cases S with
  | nil => exact absurd rfl hne
  | cons x tl =>
    cases tl with
    | nil => exact RootTree.Valid.leaf x
    | cons y tl' =>
      refine RootTree.Valid.node (by simp) (fun c hc => ?_) ?_
      · obtain ⟨z, -, rfl⟩ := List.mem_map.1 hc; exact RootTree.Valid.leaf z
      · have hl : (RootTree.node ((x :: y :: tl').map RootTree.leaf)).leaves = x :: y :: tl' := by
          simp [RootTree.leaves, RootTree.leavesList_eq_flatMap, List.flatMap_map]
        rw [hl]; exact hnd

theorem RootTree.leaves_star {n : ℕ} (S : List (Fin n)) : (RootTree.star S).leaves = S := by
  cases S with
  | nil => rfl
  | cons x tl =>
    cases tl with
    | nil => rfl
    | cons y tl' => simp [RootTree.star, RootTree.leaves, RootTree.leavesList_eq_flatMap, List.flatMap_map]

/-- Inductive strict tree-isomorphism relation: `g` maps `T₁` strictly onto `T₂`. -/
inductive TreeMapsTo {n : ℕ} (g : Perm (Fin n)) : RootTree n → RootTree n → Prop
  | leaf {x y : Fin n} (h : g x = y) : TreeMapsTo g (.leaf x) (.leaf y)
  | node {cs₁ cs₂ : List (RootTree n)} (hlen : cs₁.length = cs₂.length)
      (τ : Perm (Fin cs₁.length))
      (hτ : ∀ i : Fin cs₁.length, TreeMapsTo g cs₁[i] cs₂[finCongr hlen (τ i)]) :
      TreeMapsTo g (.node cs₁) (.node cs₂)

theorem treeMapsTo_refl {n : ℕ} (T : RootTree n) : TreeMapsTo 1 T T := by
  match T with
  | .leaf x => exact TreeMapsTo.leaf rfl
  | .node cs =>
    refine TreeMapsTo.node rfl 1 fun i => ?_
    exact treeMapsTo_refl cs[i]
termination_by sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem i.2)
  simp_wf; omega

theorem treeMapsTo_comp {n : ℕ} {g₁ g₂ : Perm (Fin n)} {T₁ T₂ T₃ : RootTree n}
    (h1 : TreeMapsTo g₁ T₁ T₂) (h2 : TreeMapsTo g₂ T₂ T₃) :
    TreeMapsTo (g₂ * g₁) T₁ T₃ := by
  induction h1 generalizing T₃ with
  | @leaf x y hxy =>
    cases h2 with
    | leaf hyz => exact TreeMapsTo.leaf (by simp [Perm.mul_apply, hxy, hyz])
  | @node cs₁ cs₂ hl1 τ₁ _ ih =>
    cases h2 with
    | @node _ cs₃ hl2 τ₂ hτ₂ =>
      refine TreeMapsTo.node (hl1.trans hl2) (τ₁.trans ((finCongr hl1).symm.permCongr τ₂)) fun i => ?_
      have hi2 := hτ₂ (finCongr hl1 (τ₁ i))
      have hfin : finCongr hl2 (τ₂ (finCongr hl1 (τ₁ i))) =
          finCongr (hl1.trans hl2) ((τ₁.trans ((finCongr hl1).symm.permCongr τ₂)) i) := by
        ext; simp [Equiv.permCongr_apply]
      have hcs : cs₃[finCongr hl2 (τ₂ (finCongr hl1 (τ₁ i)))] =
          cs₃[finCongr (hl1.trans hl2) ((τ₁.trans ((finCongr hl1).symm.permCongr τ₂)) i)] :=
        congrArg (fun idx : Fin cs₃.length => cs₃[idx]) hfin
      rw [← hcs]
      exact ih i hi2

theorem treeMapsTo_symm {n : ℕ} {g : Perm (Fin n)} {T₁ T₂ : RootTree n}
    (h : TreeMapsTo g T₁ T₂) : TreeMapsTo g⁻¹ T₂ T₁ := by
  induction h with
  | leaf hxy => exact TreeMapsTo.leaf (Perm.inv_eq_iff_eq.2 hxy.symm)
  | @node cs₁ cs₂ hl τ _ ih =>
    refine TreeMapsTo.node hl.symm ((finCongr hl).permCongr τ⁻¹) fun j => ?_
    have h1 := ih (τ⁻¹ (finCongr hl.symm j))
    have hfin : finCongr hl (τ (τ⁻¹ (finCongr hl.symm j))) = j := by simp
    have hcs2 : cs₂[finCongr hl (τ (τ⁻¹ (finCongr hl.symm j)))] = cs₂[j] :=
      congrArg (fun idx : Fin cs₂.length => cs₂[idx]) hfin
    rw [hcs2] at h1
    have hfin2 : finCongr hl.symm ((finCongr hl).permCongr τ⁻¹ j) = τ⁻¹ (finCongr hl.symm j) := by
      ext; simp [Equiv.permCongr_apply]
    have hcs1 : cs₁[finCongr hl.symm ((finCongr hl).permCongr τ⁻¹ j)] = cs₁[τ⁻¹ (finCongr hl.symm j)] :=
      congrArg (fun idx : Fin cs₁.length => cs₁[idx]) hfin2
    rw [hcs1]
    exact h1

theorem treeMapsTo_map {n : ℕ} (g : Perm (Fin n)) (T : RootTree n) :
    TreeMapsTo g T (T.map g) := by
  match T with
  | .leaf x => exact TreeMapsTo.leaf rfl
  | .node cs =>
    refine TreeMapsTo.node (by simp [RootTree.mapList_eq_map]) 1 fun i => ?_
    simp only [Perm.one_apply, RootTree.mapList_eq_map, Fin.getElem_fin, finCongr_apply,
      Fin.val_cast, List.getElem_map]
    exact treeMapsTo_map g cs[i]
termination_by sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem i.2)
  simp_wf; omega

theorem treeMapsTo_leaves_iff {n : ℕ} {g : Perm (Fin n)} {T₁ T₂ : RootTree n}
    (h : TreeMapsTo g T₁ T₂) (x : Fin n) : x ∈ T₁.leaves ↔ g x ∈ T₂.leaves := by
  induction h with
  | @leaf a b hab =>
    simp only [RootTree.leaves, List.mem_singleton]
    exact ⟨fun hx => hx ▸ hab, fun hgx => g.injective (hgx.trans hab.symm)⟩
  | @node cs₁ cs₂ hl τ _ ih =>
    simp only [RootTree.leaves, RootTree.leavesList_eq_flatMap, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hxc⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hc
      refine ⟨cs₂[finCongr hl (τ ⟨i, hi⟩)], List.getElem_mem _, ?_⟩
      exact (ih ⟨i, hi⟩).1 hxc
    · rintro ⟨c₂, hc₂, hgxc₂⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hc₂
      let i : Fin cs₁.length := τ⁻¹ (finCongr hl.symm ⟨j, hj⟩)
      have hfin : finCongr hl (τ i) = ⟨j, hj⟩ := by simp [i]
      have hcs2 : cs₂[finCongr hl (τ i)] = cs₂[j] :=
        congrArg (fun idx : Fin cs₂.length => cs₂[idx]) hfin
      have hsub := ih i
      rw [hcs2] at hsub
      exact ⟨cs₁[i], List.getElem_mem _, hsub.2 hgxc₂⟩

/-- Strict tree automorphism group `Aut(T) ≤ Perm (Fin n)`. -/
def autTree {n : ℕ} (T : RootTree n) : Subgroup (Perm (Fin n)) where
  carrier := {g | TreeMapsTo g T T}
  one_mem' := treeMapsTo_refl T
  mul_mem' := fun h1 h2 => treeMapsTo_comp h2 h1
  inv_mem' := fun h => treeMapsTo_symm h

/-- Subgroup `A ≤ Aut(T)` strictly preserves `T`. -/
def InAutTree {n : ℕ} (A : Subgroup (Perm (Fin n))) (T : RootTree n) : Prop :=
  A ≤ autTree T

/-- Pointwise fixer of `T.leaves` in `Perm (Fin n)`. -/
def fixKer {n : ℕ} (T : RootTree n) : Subgroup (Perm (Fin n)) where
  carrier := {g | ∀ x ∈ T.leaves, g x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun h1 h2 x hx => by simp [Perm.mul_apply, h2 x hx, h1 x hx]
  inv_mem' := fun h x hx => Perm.inv_eq_iff_eq.2 (h x hx).symm

theorem fixKer_le_autTree {n : ℕ} (T : RootTree n) : fixKer T ≤ autTree T := by
  intro g hg
  match T with
  | .leaf x => exact TreeMapsTo.leaf (hg x (by simp [RootTree.leaves]))
  | .node cs =>
    refine TreeMapsTo.node rfl 1 fun i => ?_
    exact fixKer_le_autTree cs[i] fun x hx =>
      hg x (by rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]; exact List.mem_flatMap.2 ⟨cs[i], List.getElem_mem _, hx⟩)
termination_by sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem (List.getElem_mem i.2)
  simp_wf; omega

theorem fixKer_normal_in_autTree {n : ℕ} (T : RootTree n) (g : Perm (Fin n))
    (hg : g ∈ autTree T) (k : Perm (Fin n)) (hk : k ∈ fixKer T) :
    g * k * g⁻¹ ∈ fixKer T := by
  intro x hx
  have hgx : g⁻¹ x ∈ T.leaves := (treeMapsTo_leaves_iff (treeMapsTo_symm hg) x).1 hx
  simp only [Perm.mul_apply, hk _ hgx]
  exact Equiv.apply_symm_apply g x

/-- Distinct children of a valid internal node have disjoint leaf sets. -/
theorem RootTree.leaves_disjoint_of_valid {n : ℕ} {cs : List (RootTree n)}
    (hnd : (RootTree.node cs).leaves.Nodup) {i j : Fin cs.length} (hij : i ≠ j)
    {x : Fin n} (hi : x ∈ cs[i].leaves) (hj : x ∈ cs[j].leaves) : False := by
  have haux : ∀ (l : List (RootTree n)), (RootTree.leavesList l).Nodup →
      ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a ≠ b →
        x ∈ l[a].leaves → x ∈ l[b].leaves → False := by
    intro l
    induction l with
    | nil => intro _ _ _ ha; simp at ha
    | cons c tl ih =>
      intro hl a b ha hb hab hxa hxb
      simp only [RootTree.leavesList, List.nodup_append] at hl
      cases a with
      | zero =>
        cases b with
        | zero => exact hab rfl
        | succ b' =>
          have hb' : b' < tl.length := by simp at hb; omega
          have hxb' : x ∈ RootTree.leavesList tl := by
            rw [RootTree.leavesList_eq_flatMap]
            exact List.mem_flatMap.2 ⟨tl[b']'hb', List.getElem_mem hb', hxb⟩
          exact hl.2.2 x hxa x hxb' rfl
      | succ a' =>
        cases b with
        | zero =>
          have ha' : a' < tl.length := by simp at ha; omega
          have hxa' : x ∈ RootTree.leavesList tl := by
            rw [RootTree.leavesList_eq_flatMap]
            exact List.mem_flatMap.2 ⟨tl[a']'ha', List.getElem_mem ha', hxa⟩
          exact hl.2.2 x hxb x hxa' rfl
        | succ b' =>
          exact ih hl.2.1 a' b' (by simpa using ha) (by simpa using hb) (by omega) hxa hxb
  exact haux cs hnd i.1 j.1 i.2 j.2 (Fin.val_ne_of_ne hij) hi hj

/-- For a valid node `T = .node cs` and `g ∈ autTree T`, `topPermOfTree cs g` is the exact child
permutation witnessing `TreeMapsTo g T T`. -/
theorem topPermOfTree_spec {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {g : Perm (Fin n)} (hg : g ∈ autTree (.node cs)) :
    ∀ i : Fin cs.length, TreeMapsTo g cs[i] cs[topPermOfTree cs g i] := by
  cases hV with
  | node _ hch hnd =>
  cases hg with
  | node _ τ hτ =>
  have hdisj : ∀ (i j : Fin cs.length), i ≠ j → ∀ x, x ∈ cs[i].leaves → x ∈ cs[j].leaves → False :=
    fun i j hij _ hi hj => RootTree.leaves_disjoint_of_valid hnd hij hi hj
  have hne : ∀ i : Fin cs.length, cs[i].leaves ≠ [] := fun i =>
    RootTree.leaves_ne_nil_of_valid (hch cs[i] (List.getElem_mem _))
  have htop_eq : topPermOfTree cs g = τ := by
    let B := cs.map RootTree.leaves
    have hBlen : B.length = cs.length := List.length_map _
    let BA := B.toArray
    let mapArr : Array (Fin B.length) := Array.ofFn fun i : Fin B.length =>
      match (BA[i.1]'(by simp [BA])).head? with
      | none => i
      | some x => ((List.finRange B.length).find? fun j =>
          decide (g x ∈ BA[j.1]'(by simp [BA]))).getD i
    let mapIdx : Fin B.length → Fin B.length := fun i => mapArr[i.1]'(by simp [mapArr])
    let invArr : Array (Fin B.length) := Array.ofFn fun j : Fin B.length =>
      ((List.finRange B.length).find? fun (i : Fin B.length) =>
        decide ((mapIdx i).1 = j.1)).getD j
    let invIdx : Fin B.length → Fin B.length := fun j => invArr[j.1]'(by simp [invArr])
    have hmapIdx : ∀ i : Fin B.length, mapIdx i = finCongr hBlen.symm (τ (finCongr hBlen i)) := by
      intro i
      change mapArr[i.1]'(by simp [mapArr]) = _
      simp only [mapArr, Array.getElem_ofFn, BA, List.getElem_toArray]
      have hne_i : B[i.1] ≠ [] := by have := hne (finCongr hBlen i); simpa [B] using this
      cases hh : B[i.1].head? with
      | none => exact absurd (List.head?_eq_none_iff.1 hh) hne_i
      | some x₀ =>
        have hx₀ : x₀ ∈ cs[finCongr hBlen i].leaves := by
          have h1 : x₀ ∈ B[i.1] := List.mem_of_head? hh
          simpa [B] using h1
        have hgx₀ : g x₀ ∈ cs[τ (finCongr hBlen i)].leaves :=
          (treeMapsTo_leaves_iff (hτ (finCongr hBlen i)) x₀).1 hx₀
        cases hf : (List.finRange B.length).find? fun j : Fin B.length =>
            decide (g x₀ ∈ B[j.1]) with
        | none =>
          have hnone := List.find?_eq_none.1 hf (finCongr hBlen.symm (τ (finCongr hBlen i)))
            (List.mem_finRange _)
          have hmem : g x₀ ∈ B[(finCongr hBlen.symm (τ (finCongr hBlen i))).1] := by
            simpa [B] using hgx₀
          exact absurd hmem (by simpa using hnone)
        | some j =>
          have hj_dec := List.find?_some hf
          simp only [decide_eq_true_eq] at hj_dec
          have hj : g x₀ ∈ cs[finCongr hBlen j].leaves := by simpa [B] using hj_dec
          have heq : finCongr hBlen j = τ (finCongr hBlen i) := by
            by_contra hne'; exact hdisj _ _ hne' (g x₀) hj hgx₀
          dsimp only
          rw [hf, Option.getD_some]
          exact (finCongr hBlen).injective (by simpa using heq)
    have hinvIdx : ∀ j : Fin B.length, invIdx j = finCongr hBlen.symm (τ⁻¹ (finCongr hBlen j)) := by
      intro j
      change invArr[j.1]'(by simp [invArr]) = _
      simp only [invArr, Array.getElem_ofFn]
      let i₀ : Fin B.length := finCongr hBlen.symm (τ⁻¹ (finCongr hBlen j))
      have hi₀ : (mapIdx i₀).1 = j.1 := by rw [hmapIdx i₀]; simp [i₀]
      cases hf : (List.finRange B.length).find? fun i : Fin B.length =>
          decide ((mapIdx i).1 = j.1) with
      | none =>
        have hnone := List.find?_eq_none.1 hf i₀ (List.mem_finRange i₀)
        exact absurd hi₀ (by simpa using hnone)
      | some i =>
        have hi := List.find?_some hf
        simp only [decide_eq_true_eq] at hi
        rw [hmapIdx i] at hi
        have hfin : finCongr hBlen.symm (τ (finCongr hBlen i)) = j := Fin.ext hi
        have hi_eq : i = i₀ := by
          apply (finCongr hBlen).injective; apply τ.injective
          have := congrArg (finCongr hBlen) hfin; simpa [i₀] using this
        simpa [Option.getD_some, i₀] using hi_eq
    have hokL : ((List.finRange B.length).all fun i => decide ((invIdx (mapIdx i)).1 = i.1)) = true :=
      List.all_eq_true.2 fun i _ => by simp [hmapIdx, hinvIdx]
    have hokR : ((List.finRange B.length).all fun j => decide ((mapIdx (invIdx j)).1 = j.1)) = true :=
      List.all_eq_true.2 fun j _ => by simp [hmapIdx, hinvIdx]
    have hind : ∀ i : Fin B.length, induceOnBlocks B g i = mapIdx i := fun i => by
      dsimp only [induceOnBlocks]
      split_ifs with h
      · exact normPerm_apply _ i
      · exact absurd ⟨hokL, hokR⟩ h
    ext i
    simp only [topPermOfTree, Equiv.permCongr_apply, finCongr_apply, Fin.val_cast]
    have hi := congrArg Fin.val (hind (finCongr hBlen.symm i))
    rw [hmapIdx] at hi
    simpa [B] using hi
  intro i
  have hcs : cs[topPermOfTree cs g i] = cs[τ i] :=
    congrArg (fun idx : Fin cs.length => cs[idx]) (congrArg (fun p : Perm (Fin cs.length) => p i) htop_eq)
  rw [hcs]
  exact hτ i

theorem topPermOfTree_unique {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid)
    {g : Perm (Fin n)} {τ : Perm (Fin cs.length)}
    (hτ : ∀ i : Fin cs.length, TreeMapsTo g cs[i] cs[τ i]) :
    topPermOfTree cs g = τ := by
  have hg : g ∈ autTree (.node cs) := TreeMapsTo.node rfl τ hτ
  have hspec := topPermOfTree_spec hV hg
  cases hV with
  | node _ hch hnd =>
  ext i
  by_contra hne
  have hne' : topPermOfTree cs g i ≠ τ i := fun h => hne (congrArg Fin.val h)
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil cs[i].leaves
    (RootTree.leaves_ne_nil_of_valid (hch cs[i] (List.getElem_mem _)))
  have h1 : g x ∈ cs[topPermOfTree cs g i].leaves := (treeMapsTo_leaves_iff (hspec i) x).1 hx
  have h2 : g x ∈ cs[τ i].leaves := (treeMapsTo_leaves_iff (hτ i) x).1 hx
  exact RootTree.leaves_disjoint_of_valid hnd hne' h1 h2

/-- Group homomorphism `autTree (.node cs) →* Perm (Fin cs.length)` sending `g ↦ topPermOfTree cs g`. -/
noncomputable def topHom {n : ℕ} {cs : List (RootTree n)} (hV : (RootTree.node cs).Valid) :
    autTree (.node cs) →* Perm (Fin cs.length) where
  toFun g := topPermOfTree cs g.1
  map_one' := topPermOfTree_unique hV fun i => treeMapsTo_refl cs[i]
  map_mul' g₁ g₂ := topPermOfTree_unique hV fun i =>
    treeMapsTo_comp (topPermOfTree_spec hV g₂.2 i) (topPermOfTree_spec hV g₁.2 (topPermOfTree cs g₂.1 i))

/-- Subcase III.2 strict `W ≤ Aut(T')` transport theorem (`O2_GiantCoreTree.md` Theorem 2.4 Part 1):
if `g : Fin d → Perm (Fin n)` transports `cs[0]` to `cs[j]` (`T_j' = T₀'.map (g j)`), and every
`w ∈ W` satisfies `(g (τ_w j))⁻¹ * w * g j ∈ autTree T₀'`, then `W ≤ autTree (.node (List.ofFn T_j'))`. -/
theorem subcaseIII2_tree_transport {n d : ℕ} (T₀' : RootTree n)
    (g : Fin d → Perm (Fin n)) (W : Subgroup (Perm (Fin n)))
    (τ : Perm (Fin n) → Perm (Fin d))
    (hW : ∀ w ∈ W, ∀ j : Fin d, (g (τ w j))⁻¹ * w * g j ∈ autTree T₀') :
    InAutTree W (.node (List.ofFn fun j : Fin d => T₀'.map (g j))) := by
  intro w hw
  refine TreeMapsTo.node rfl ((finCongr (List.length_ofFn)).symm.permCongr (τ w)) fun i => ?_
  let j : Fin d := ⟨i.1, by simpa using i.2⟩
  have h1 : TreeMapsTo ((g (τ w j))⁻¹ * w * g j) T₀' T₀' := hW w hw j
  have h2 : TreeMapsTo (g j)⁻¹ (T₀'.map (g j)) T₀' := treeMapsTo_symm (treeMapsTo_map (g j) T₀')
  have h3 : TreeMapsTo (g (τ w j)) T₀' (T₀'.map (g (τ w j))) := treeMapsTo_map (g (τ w j)) T₀'
  have hcomp := treeMapsTo_comp (treeMapsTo_comp h2 h1) h3
  have hperm : g (τ w j) * ((g (τ w j))⁻¹ * w * g j * (g j)⁻¹) = w := by group
  rw [hperm] at hcomp
  have hj_cast : finCongr (List.length_ofFn) i = j := Fin.ext rfl
  simpa [j, hj_cast, Equiv.permCongr_apply] using hcomp

end RootTrees

/-! ## 3. Tree potential `phi`, `treePotential`, and arithmetic inequalities -/

section TreePotential

/-- Classification of an internal node's local action `H[v] ≤ S_d` for the potential `phi(H[v], d)`. -/
inductive NodeAction where
  | triv
  | fullSym
  | other
  deriving DecidableEq

/-- Exact integer potential `phi(G, d)` (powers of 2 for all `d ≥ 2`, `O2_GiantCoreTree.md` §2.1):
- `1` if `G = 1`;
- `(1/2) * 8^(d - 1) = 2^(3d - 4)` if `d ≥ 5` and `G = S_d`;
- `(1/4) * 8^(d - 1) = 2^(3d - 5)` otherwise. -/
def phi : NodeAction → ℕ → ℕ
  | .triv, _ => 1
  | .fullSym, d => if 5 ≤ d then 2 ^ (3 * d - 4) else 2 ^ (3 * d - 5)
  | .other, d => 2 ^ (3 * d - 5)

theorem phi_bounds (a : NodeAction) {d : ℕ} (hd : 2 ≤ d) :
    1 ≤ phi a d ∧ phi a d ≤ 8 ^ (d - 1) := by
  have h8 : 8 ^ (d - 1) = 2 ^ (3 * (d - 1)) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  cases a with
  | triv => exact ⟨le_rfl, Nat.one_le_pow _ _ (by norm_num)⟩
  | fullSym =>
    simp only [phi]; split_ifs with h5
    · exact ⟨Nat.one_le_pow _ _ (by norm_num), by rw [h8]; exact Nat.pow_le_pow_right (by norm_num) (by omega)⟩
    · exact ⟨Nat.one_le_pow _ _ (by norm_num), by rw [h8]; exact Nat.pow_le_pow_right (by norm_num) (by omega)⟩
  | other =>
    exact ⟨Nat.one_le_pow _ _ (by norm_num), by simp only [phi]; rw [h8]; exact Nat.pow_le_pow_right (by norm_num) (by omega)⟩

theorem phi_le_half_eight_pow (a : NodeAction) {d : ℕ} (hd : 2 ≤ d) :
    phi a d ≤ 2 ^ (3 * d - 4) := by
  cases a with
  | triv => exact Nat.one_le_pow _ _ (by norm_num)
  | fullSym =>
    simp only [phi]; split_ifs with h5
    · exact le_rfl
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  | other => simp only [phi]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

theorem phi_isTwoPow (a : NodeAction) (d : ℕ) : ∃ e : ℕ, phi a d = 2 ^ e := by
  cases a with
  | triv => exact ⟨0, rfl⟩
  | fullSym => simp only [phi]; split_ifs <;> exact ⟨_, rfl⟩
  | other => exact ⟨_, rfl⟩

/-- Local action classification of `A` on the children `cs` of a node. -/
noncomputable def nodeActionOf {n : ℕ} (A : Subgroup (Perm (Fin n)))
    (cs : List (RootTree n)) : NodeAction := by
  classical
  exact if ∀ g ∈ A, topPermOfTree cs g = 1 then .triv
    else if ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ then .fullSym
    else .other

theorem phi_nodeActionOf_mono {n : ℕ} {W A : Subgroup (Perm (Fin n))} (hWA : W ≤ A)
    (cs : List (RootTree n)) :
    phi (nodeActionOf W cs) cs.length ≤ phi (nodeActionOf A cs) cs.length := by
  unfold nodeActionOf
  by_cases hW1 : ∀ g ∈ W, topPermOfTree cs g = 1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hW1)]
    by_cases hA1 : ∀ g ∈ A, topPermOfTree cs g = 1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hA1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hA1)]
      by_cases hAfull : ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hAfull)]
        simp only [phi]; split_ifs <;> exact Nat.one_le_pow _ _ (by norm_num)
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hAfull)]
        exact Nat.one_le_pow _ _ (by norm_num)
  · have hA1 : ¬ ∀ g ∈ A, topPermOfTree cs g = 1 := fun h => hW1 fun g hg => h g (hWA hg)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hW1), ite_eq_right_of_eq_false _ _ (eq_false hA1)]
    by_cases hWfull : ∀ σ : Perm (Fin cs.length), ∃ g ∈ W, topPermOfTree cs g = σ
    · have hAfull : ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ := fun σ => by
        obtain ⟨g, hg, he⟩ := hWfull σ; exact ⟨g, hWA hg, he⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hWfull), ite_eq_left_of_eq_true _ _ (eq_true hAfull)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hWfull)]
      by_cases hAfull : ∀ σ : Perm (Fin cs.length), ∃ g ∈ A, topPermOfTree cs g = σ
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hAfull)]
        simp only [phi]; split_ifs with h5
        · exact Nat.pow_le_pow_right (by norm_num) (by omega)
        · exact le_rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hAfull)]

mutual
/-- Exact tree potential `Φ(A, T)` (`O2_GiantCoreTree.md` §2.1). -/
noncomputable def treePotential {n : ℕ} (A : Subgroup (Perm (Fin n))) : RootTree n → ℕ
  | .leaf _ => 1
  | .node cs => phi (nodeActionOf A cs) cs.length * treePotentialList A cs

/-- Product of child subtree potentials under their setwise stabilizers `A ⊓ autTree c`. -/
noncomputable def treePotentialList {n : ℕ} (A : Subgroup (Perm (Fin n))) :
    List (RootTree n) → ℕ
  | [] => 1
  | c :: cs => treePotential (A ⊓ autTree c) c * treePotentialList A cs
end

theorem treePotential_pos_and_le {n : ℕ} (A : Subgroup (Perm (Fin n))) {T : RootTree n}
    (hV : T.Valid) :
    1 ≤ treePotential A T ∧ treePotential A T ≤ 8 ^ (T.leaves.length - 1) := by
  induction hV generalizing A with
  | leaf _ => simp [treePotential, RootTree.leaves]
  | @node cs h2 hch _ ih =>
    have hphi := phi_bounds (nodeActionOf A cs) h2
    have hlist : ∀ (l : List (RootTree n)), (∀ c ∈ l, c ∈ cs) →
        1 ≤ treePotentialList A l ∧
        treePotentialList A l ≤ 8 ^ ((RootTree.leavesList l).length - l.length) ∧
        l.length ≤ (RootTree.leavesList l).length := by
      intro l
      induction l with
      | nil => intro _; simp [treePotentialList, RootTree.leavesList]
      | cons c tl ihL =>
        intro hl
        have hcmem : c ∈ cs := hl c (by simp)
        have hcV : c.Valid := hch c hcmem
        have hc := ih c hcmem (A ⊓ autTree c)
        have hcl := RootTree.leaves_length_pos_of_valid hcV
        obtain ⟨h1, h2', h3⟩ := ihL (fun x hx => hl x (by simp [hx]))
        refine ⟨Nat.mul_pos hc.1 h1, ?_, ?_⟩
        · calc treePotential (A ⊓ autTree c) c * treePotentialList A tl
              ≤ 8 ^ (c.leaves.length - 1) * 8 ^ ((RootTree.leavesList tl).length - tl.length) :=
                Nat.mul_le_mul hc.2 h2'
            _ = 8 ^ ((c.leaves.length - 1) + ((RootTree.leavesList tl).length - tl.length)) :=
                (pow_add 8 _ _).symm
            _ = 8 ^ ((RootTree.leavesList (c :: tl)).length - (c :: tl).length) := by
                congr 1; simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
        · simp only [RootTree.leavesList, List.length_append, List.length_cons]; omega
    obtain ⟨hl1, hl2, hllen⟩ := hlist cs (fun _ h => h)
    refine ⟨Nat.mul_pos hphi.1 hl1, ?_⟩
    calc phi (nodeActionOf A cs) cs.length * treePotentialList A cs
        ≤ 8 ^ (cs.length - 1) * 8 ^ ((RootTree.leavesList cs).length - cs.length) :=
          Nat.mul_le_mul hphi.2 hl2
      _ = 8 ^ ((cs.length - 1) + ((RootTree.leavesList cs).length - cs.length)) := (pow_add 8 _ _).symm
      _ = 8 ^ ((RootTree.node cs).leaves.length - 1) := by
          congr 1; simp only [RootTree.leaves]; omega

mutual
theorem treePotential_isTwoPow {n : ℕ} (A : Subgroup (Perm (Fin n))) :
    ∀ T : RootTree n, ∃ e : ℕ, treePotential A T = 2 ^ e
  | .leaf _ => ⟨0, rfl⟩
  | .node cs => by
      obtain ⟨e₁, he₁⟩ := phi_isTwoPow (nodeActionOf A cs) cs.length
      obtain ⟨e₂, he₂⟩ := treePotentialList_isTwoPow A cs
      exact ⟨e₁ + e₂, by simp [treePotential, he₁, he₂, pow_add]⟩

theorem treePotentialList_isTwoPow {n : ℕ} (A : Subgroup (Perm (Fin n))) :
    ∀ l : List (RootTree n), ∃ e : ℕ, treePotentialList A l = 2 ^ e
  | [] => ⟨0, rfl⟩
  | c :: tl => by
      obtain ⟨ec, hec⟩ := treePotential_isTwoPow (A ⊓ autTree c) c
      obtain ⟨et, het⟩ := treePotentialList_isTwoPow A tl
      exact ⟨ec + et, by simp [treePotentialList, hec, het, pow_add]⟩
end

mutual
/-- **Lemma 2.2 (Subgroup monotonicity):** `W ≤ A → Φ(W, T) ≤ Φ(A, T)` unconditionally. -/
theorem treePotential_mono {n : ℕ} {W A : Subgroup (Perm (Fin n))} (hWA : W ≤ A) :
    ∀ T : RootTree n, treePotential W T ≤ treePotential A T
  | .leaf _ => le_rfl
  | .node cs =>
      Nat.mul_le_mul (phi_nodeActionOf_mono hWA cs) (treePotentialList_mono hWA cs)

theorem treePotentialList_mono {n : ℕ} {W A : Subgroup (Perm (Fin n))} (hWA : W ≤ A) :
    ∀ l : List (RootTree n), treePotentialList W l ≤ treePotentialList A l
  | [] => le_rfl
  | c :: tl =>
      Nat.mul_le_mul (treePotential_mono (inf_le_inf_right _ hWA) c)
        (treePotentialList_mono hWA tl)
end

theorem treePotential_eq_one_of_le_fixKer {n : ℕ} {A : Subgroup (Perm (Fin n))} {T : RootTree n}
    (hV : T.Valid) (hfix : A ≤ fixKer T) : treePotential A T = 1 := by
  induction hV generalizing A with
  | leaf _ => rfl
  | @node cs h2 hch hnd ih =>
    have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node h2 hch hnd
    have htriv_cond : ∀ g ∈ A, topPermOfTree cs g = 1 := by
      intro g hg
      exact topPermOfTree_unique hVnode fun i =>
        fixKer_le_autTree cs[i] fun x hx =>
          hfix hg x (by rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
                        exact List.mem_flatMap.2 ⟨cs[i], List.getElem_mem _, hx⟩)
    have htriv : nodeActionOf A cs = .triv := by
      unfold nodeActionOf; exact ite_eq_left_of_eq_true _ _ (eq_true htriv_cond)
    have hlist : ∀ (l : List (RootTree n)), (∀ c ∈ l, c ∈ cs) → treePotentialList A l = 1 := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons c tl ihL =>
        intro hl
        have hcmem : c ∈ cs := hl c (by simp)
        have hc : treePotential (A ⊓ autTree c) c = 1 := ih c hcmem fun g hg x hx =>
          hfix hg.1 x (by rw [RootTree.leaves, RootTree.leavesList_eq_flatMap]
                          exact List.mem_flatMap.2 ⟨c, hcmem, hx⟩)
        have htl := ihL (fun x hx => hl x (by simp [hx]))
        simp [treePotentialList, hc, htl]
    simp [treePotential, htriv, phi, hlist cs (fun _ h => h)]

/-- **Conjugation invariance of `treePotential`**: transporting both `A` and `T` by `g : Perm (Fin n)`
preserves `Φ(A, T)`. -/
theorem treePotential_conj {n : ℕ} (A : Subgroup (Perm (Fin n))) (g : Perm (Fin n))
    {T : RootTree n} (hV : T.Valid) (hA : A ≤ autTree T) :
    treePotential (A.map (MulAut.conj g).toMonoidHom) (T.map g) = treePotential A T := by
  induction hV generalizing A with
  | leaf _ => rfl
  | @node cs h2 hch hnd ih =>
    have hVnode : (RootTree.node cs).Valid := RootTree.Valid.node h2 hch hnd
    have hVg : (RootTree.node (RootTree.mapList g cs)).Valid := RootTree.valid_map g hVnode
    have hlen : (RootTree.mapList g cs).length = cs.length := by simp [RootTree.mapList_eq_map]
    have htop_conj : ∀ a ∈ A, topPermOfTree (RootTree.mapList g cs) (g * a * g⁻¹) =
        (finCongr hlen).symm.permCongr (topPermOfTree cs a) := by
      intro a ha
      refine topPermOfTree_unique hVg fun i => ?_
      let j : Fin cs.length := finCongr hlen i
      have h1 : TreeMapsTo g⁻¹ (cs[j].map g) cs[j] := treeMapsTo_symm (treeMapsTo_map g cs[j])
      have h2' : TreeMapsTo a cs[j] cs[topPermOfTree cs a j] := topPermOfTree_spec hVnode (hA ha) j
      have h3 : TreeMapsTo g cs[topPermOfTree cs a j] (cs[topPermOfTree cs a j].map g) :=
        treeMapsTo_map g _
      have hcomp := treeMapsTo_comp (treeMapsTo_comp h1 h2') h3
      have hperm : g * (a * g⁻¹) = g * a * g⁻¹ := by group
      rw [hperm] at hcomp
      simpa [j, RootTree.mapList_eq_map, Equiv.permCongr_apply] using hcomp
    have hact_eq : nodeActionOf (A.map (MulAut.conj g).toMonoidHom) (RootTree.mapList g cs) =
        nodeActionOf A cs := by
      unfold nodeActionOf
      have hiff1 : (∀ x ∈ A.map (MulAut.conj g).toMonoidHom, topPermOfTree (RootTree.mapList g cs) x = 1) ↔
          (∀ a ∈ A, topPermOfTree cs a = 1) := by
        constructor
        · intro h a ha
          have h1 := h (g * a * g⁻¹) ⟨a, ha, rfl⟩
          rw [htop_conj a ha] at h1
          ext i
          have h1i := congrArg (fun p : Perm (Fin (RootTree.mapList g cs).length) =>
            p ((finCongr hlen).symm i)) h1
          exact congrArg Fin.val (by simpa [Equiv.permCongr_apply] using h1i)
        · rintro h _ ⟨a, ha, rfl⟩
          change topPermOfTree (RootTree.mapList g cs) (g * a * g⁻¹) = 1
          rw [htop_conj a ha, h a ha]
          ext i; simp [Equiv.permCongr_apply]
      have hiff2 : (∀ σ : Perm (Fin (RootTree.mapList g cs).length),
            ∃ x ∈ A.map (MulAut.conj g).toMonoidHom, topPermOfTree (RootTree.mapList g cs) x = σ) ↔
          (∀ σ : Perm (Fin cs.length), ∃ a ∈ A, topPermOfTree cs a = σ) := by
        constructor
        · intro h σ
          obtain ⟨_, ⟨a, ha, rfl⟩, htop⟩ := h ((finCongr hlen).symm.permCongr σ)
          change topPermOfTree (RootTree.mapList g cs) (g * a * g⁻¹) = _ at htop
          rw [htop_conj a ha] at htop
          exact ⟨a, ha, (finCongr hlen).symm.permCongr.injective htop⟩
        · intro h σ
          obtain ⟨a, ha, htop⟩ := h ((finCongr hlen).permCongr σ)
          refine ⟨g * a * g⁻¹, ⟨a, ha, rfl⟩, ?_⟩
          rw [htop_conj a ha, htop]; ext i; simp [Equiv.permCongr_apply]
      by_cases h1 : ∀ a ∈ A, topPermOfTree cs a = 1
      · have h1' := hiff1.2 h1
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1'), ite_eq_left_of_eq_true _ _ (eq_true h1)]
      · have h1' : ¬ ∀ x ∈ A.map (MulAut.conj g).toMonoidHom,
            topPermOfTree (RootTree.mapList g cs) x = 1 := fun hx => h1 (hiff1.1 hx)
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1'), ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases h2' : ∀ σ : Perm (Fin cs.length), ∃ a ∈ A, topPermOfTree cs a = σ
        · have h2'' := hiff2.2 h2'
          rw [ite_eq_left_of_eq_true _ _ (eq_true h2''), ite_eq_left_of_eq_true _ _ (eq_true h2')]
        · have h2'' : ¬ ∀ σ : Perm (Fin (RootTree.mapList g cs).length),
              ∃ x ∈ A.map (MulAut.conj g).toMonoidHom, topPermOfTree (RootTree.mapList g cs) x = σ :=
            fun hx => h2' (hiff2.1 hx)
          rw [ite_eq_right_of_eq_false _ _ (eq_false h2''), ite_eq_right_of_eq_false _ _ (eq_false h2')]
    have hlist : ∀ l : List (RootTree n), (∀ c ∈ l, c ∈ cs) →
        treePotentialList (A.map (MulAut.conj g).toMonoidHom) (RootTree.mapList g l) =
          treePotentialList A l := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons c tl ihL =>
        intro hl
        have hcmem : c ∈ cs := hl c (by simp)
        have hsub_eq : (A.map (MulAut.conj g).toMonoidHom) ⊓ autTree (c.map g) =
            (A ⊓ autTree c).map (MulAut.conj g).toMonoidHom := by
          ext x; constructor
          · rintro ⟨⟨a, ha, rfl⟩, hx⟩
            refine ⟨a, ⟨ha, ?_⟩, rfl⟩
            change TreeMapsTo a c c
            have h1 := treeMapsTo_map g c
            have h2' := treeMapsTo_symm (treeMapsTo_map g c)
            have hcomp := treeMapsTo_comp (treeMapsTo_comp h1 hx) h2'
            have hp : g⁻¹ * (g * a * g⁻¹ * g) = a := by group
            simpa [hp] using hcomp
          · rintro ⟨a, ⟨ha, hca⟩, rfl⟩
            refine ⟨⟨a, ha, rfl⟩, ?_⟩
            change TreeMapsTo (g * a * g⁻¹) (c.map g) (c.map g)
            have h1 := treeMapsTo_symm (treeMapsTo_map g c)
            have h2' := treeMapsTo_map g c
            have hcomp := treeMapsTo_comp (treeMapsTo_comp h1 hca) h2'
            have hp : g * (a * g⁻¹) = g * a * g⁻¹ := by group
            simpa [hp] using hcomp
        simp only [RootTree.mapList, treePotentialList, hsub_eq]
        rw [ih c hcmem (A ⊓ autTree c) inf_le_right,
            ihL (fun x hx => hl x (by simp [hx]))]
    simp only [RootTree.map, treePotential, hact_eq, hlen, hlist cs (fun _ h => h)]

/-- Lemma 2.3 (Intransitive root refinement drop `≤ 1/4`). -/
theorem root_refinement_intransitive_drop {d d₁ d₂ : ℕ}
    (hd : 3 ≤ d) (h1 : 1 ≤ d₁) (h2 : 1 ≤ d₂) (hsum : d₁ + d₂ = d) :
    let nodeBound := fun k : ℕ => if 2 ≤ k then 2 ^ (3 * k - 4) else 1
    4 * (nodeBound d₁ * nodeBound d₂) ≤ 2 ^ (3 * d - 5) := by
  intro nodeBound
  change 4 * ((if 2 ≤ d₁ then 2 ^ (3 * d₁ - 4) else 1) *
    (if 2 ≤ d₂ then 2 ^ (3 * d₂ - 4) else 1)) ≤ 2 ^ (3 * d - 5)
  by_cases hd1 : 2 ≤ d₁ <;> by_cases hd2 : 2 ≤ d₂
  · simp only [hd1, hd2, ↓reduceIte]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · simp only [hd1, hd2, ↓reduceIte, mul_one]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · simp only [hd1, hd2, ↓reduceIte, one_mul]
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · omega

/-- Lemma 2.3 (Imprimitive root refinement drop `≤ 1/4`). -/
theorem root_refinement_imprimitive_drop {b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k) :
    4 * (phi .fullSym k * (2 ^ (3 * b - 4)) ^ k) ≤ 2 ^ (3 * (b * k) - 5) := by
  simp only [phi]
  rw [← pow_mul]
  change 2 ^ 2 * ((if 5 ≤ k then 2 ^ (3 * k - 4) else 2 ^ (3 * k - 5)) *
    2 ^ ((3 * b - 4) * k)) ≤ 2 ^ (3 * (b * k) - 5)
  have hmul : (3 * b - 4) * k = 3 * (b * k) - 4 * k := by
    zify [show 4 ≤ 3 * b by omega, show 4 * k ≤ 3 * (b * k) by nlinarith]
    ring
  have hbk : 4 * k ≤ 3 * (b * k) := by nlinarith
  split_ifs with h5
  · rw [← pow_add, ← pow_add, hmul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · rw [← pow_add, ← pow_add, hmul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Case II small-degree conservation (`d ∈ {2, 3, 4}`): `d! ≤ 2^(3d - 5)`. -/
theorem caseII_small_deg_bound {d : ℕ} (hd2 : 2 ≤ d) (hd4 : d ≤ 4) :
    Nat.factorial d ≤ 2 ^ (3 * d - 5) := by
  interval_cases d <;> decide

/-- Case II Praeger–Saxl conservation (`d ≥ 5`): `4^d ≤ (1/4) * 8^(d - 1) = 2^(3d - 5)`. -/
theorem caseII_praeger_saxl_bound {d : ℕ} (hd : 5 ≤ d) :
    4 ^ d ≤ 2 ^ (3 * d - 5) := by
  rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Subcase III.2 Ambient Potential Invariant (`d ≥ 5`): `d < 2^(3d - 5)`. -/
theorem subcaseIII2_ambient_bound {d : ℕ} (hd : 5 ≤ d) :
    d < 2 ^ (3 * d - 5) :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- Case I circuit-size slack (`O2_GiantCoreTree.md` Theorem 2.4 Part 4). -/
theorem caseI_circuit_slack {ι : Type*} (s : Finset ι)
    (b D_blk : ι → ℕ) (r D : ℕ) (hr : 4 ≤ r) (hk : 2 ≤ s.card)
    (hb : ∀ i ∈ s, b i ≤ r - 2) (hDi : ∀ i ∈ s, 1 ≤ D_blk i)
    (hsum : ∑ i ∈ s, D_blk i ≤ D) :
    (∑ i ∈ s, 3 * (b i) ^ 2 * D_blk i) + 2 * (s.card - 1) ≤ 3 * r ^ 2 * D := by
  have hstep : ∀ i ∈ s, 3 * (b i) ^ 2 * D_blk i + 2 ≤ 3 * r ^ 2 * D_blk i := by
    intro i hi
    have hbi : b i + 2 ≤ r := by have := hb i hi; omega
    have hsq : (b i) ^ 2 + 4 * b i + 4 ≤ r ^ 2 := by nlinarith
    have hdi : 1 ≤ D_blk i := hDi i hi
    nlinarith
  have hsum_le := Finset.sum_le_sum hstep
  rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at hsum_le
  have hD_le := Nat.mul_le_mul_left (3 * r ^ 2) hsum
  omega

/-- Subcase III.2 circuit-size step (`O2_GiantCoreTree.md` Theorem 2.4 Part 4). -/
theorem subcaseIII2_circuit_bound {d b D₁ D_step : ℕ}
    (hd : 5 ≤ d) (hb : 2 ≤ b) (hD1 : 1 ≤ D₁) (hDstep : d * D₁ ≤ D_step) :
    d * (3 * b ^ 2 * D₁ + 2 * b + 1) + (2 * d - 1) + 2 ≤ 3 * (b * d) ^ 2 * D_step := by
  have hlin : d * (3 * b ^ 2 * D₁ + 2 * b + 1) + (2 * d - 1) + 2 ≤ 5 * d * b ^ 2 * D₁ := by
    have h1 : 2 * b + 1 + 3 ≤ 2 * b ^ 2 * D₁ := by nlinarith
    have h2 : (2 * d - 1) + 2 ≤ 3 * d := by omega
    nlinarith
  have hD1_le : D₁ ≤ D_step := le_trans (Nat.le_mul_of_pos_left D₁ (by omega)) hDstep
  have h5 : 5 * d * b ^ 2 * D₁ ≤ 3 * (b * d) ^ 2 * D_step := by
    calc 5 * d * b ^ 2 * D₁ = 5 * (d * b ^ 2 * D₁) := by ring
      _ ≤ (3 * d) * (d * b ^ 2 * D_step) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hD1_le)
      _ = 3 * (b * d) ^ 2 * D_step := by ring
  exact le_trans hlin h5

/-- Case I bit-height inductive step (`O2_GiantCoreTree.md` Theorem 2.4 Part 5). -/
theorem caseI_height_step {r k b B₀ D₁ D : ℕ}
    (hr : 4 ≤ r) (hk2 : 2 ≤ k) (hkr : 2 * k ≤ r)
    (hb : b ≤ r - 2) (hD : D₁ + 1 ≤ D) :
    10 * b ^ 2 * B₀ + 4 * b * D₁ + 3 * (r - 1) + (k - 1) ≤ 10 * r ^ 2 * B₀ + 4 * r * D := by
  have hbr : b ≤ r := by omega
  have h1 : 10 * b ^ 2 * B₀ ≤ 10 * r ^ 2 * B₀ :=
    Nat.mul_le_mul_right B₀ (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left hbr 2))
  have h2 : 4 * b * D₁ ≤ 4 * r * D₁ :=
    Nat.mul_le_mul_right D₁ (Nat.mul_le_mul_left 4 hbr)
  have h3 : 3 * (r - 1) + (k - 1) ≤ 4 * r := by omega
  have h4 : 4 * r * D₁ + 4 * r ≤ 4 * r * D := by
    calc 4 * r * D₁ + 4 * r = 4 * r * (D₁ + 1) := by ring
      _ ≤ 4 * r * D := Nat.mul_le_mul_left (4 * r) hD
  linarith

/-- Subcase III.2 bit-height bound for `z_W` (`O2_GiantCoreTree.md` Theorem 2.4 Part 5). -/
theorem subcaseIII2_height_zW {d b B₀ D₁ D_step : ℕ}
    (hd : 5 ≤ d) (hb : 2 ≤ b) (hB0 : 1 ≤ B₀) (hDstep : d * D₁ ≤ D_step) :
    5 * (d * (3 * (b * d) + (10 * b ^ 2 * B₀ + 4 * b * D₁ + 1) + 1)) ≤
      20 * (b * d) ^ 2 * B₀ + 4 * (b * d) * D_step := by
  have h1 : 5 * (d * (3 * (b * d) + 2)) ≤ 10 * (b * d) ^ 2 * B₀ := by
    have ha : 10 * d ≤ 5 * b * d ^ 2 := by
      calc 10 * d = 10 * d * 1 := by ring
        _ ≤ (5 * b) * d * d := Nat.mul_le_mul (Nat.mul_le_mul_right d (by omega)) (by omega)
        _ = 5 * b * d ^ 2 := by ring
    have hb20 : 20 * b * d ^ 2 ≤ 10 * (b * d) ^ 2 := by
      calc 20 * b * d ^ 2 = 20 * (b * d ^ 2) := by ring
        _ ≤ (10 * b) * (b * d ^ 2) := Nat.mul_le_mul_right _ (by omega)
        _ = 10 * (b * d) ^ 2 := by ring
    have hcoeff : 5 * (d * (3 * (b * d) + 2)) ≤ 10 * (b * d) ^ 2 := by
      calc 5 * (d * (3 * (b * d) + 2)) = 15 * b * d ^ 2 + 10 * d := by ring
        _ ≤ 15 * b * d ^ 2 + 5 * b * d ^ 2 := Nat.add_le_add_left ha _
        _ = 20 * b * d ^ 2 := by ring
        _ ≤ 10 * (b * d) ^ 2 := hb20
    exact (hcoeff.trans (by rw [mul_one])).trans (Nat.mul_le_mul_left _ hB0)
  have h2 : 5 * (d * (10 * b ^ 2 * B₀)) ≤ 10 * (b * d) ^ 2 * B₀ := by
    calc 5 * (d * (10 * b ^ 2 * B₀)) = 50 * (d * b ^ 2 * B₀) := by ring
      _ ≤ (10 * d) * (d * b ^ 2 * B₀) := Nat.mul_le_mul_right _ (by omega)
      _ = 10 * (b * d) ^ 2 * B₀ := by ring
  have h3 : 5 * (d * (4 * b * D₁)) ≤ 4 * (b * d) * D_step := by
    calc 5 * (d * (4 * b * D₁)) = 20 * (b * d * D₁) := by ring
      _ ≤ (4 * d) * (b * d * D₁) := Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (b * d) * (d * D₁) := by ring
      _ ≤ 4 * (b * d) * D_step := Nat.mul_le_mul_left _ hDstep
  linarith

end TreePotential

/-! ## 4. Bridges to `IsGiant` and `IsPreprimitive` -/

section Bridges

open scoped Pointwise

/-- Exact order criterion for giants (`d ≥ 2`): `A_d ≤ G ↔ d! ≤ 2 * |G|`. -/
theorem isGiant_iff_card_ge {d : ℕ} (hd : 2 ≤ d) (G : Subgroup (Perm (Fin d))) :
    IsGiant G ↔ d.factorial ≤ 2 * Nat.card G := by
  have : Nontrivial (Fin d) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  have hcardS : Nat.card (Perm (Fin d)) = d.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  have hidx := Subgroup.index_mul_card G
  rw [hcardS] at hidx
  constructor
  · intro hA
    have hcardA : 2 * Nat.card (alternatingGroup (Fin d)) = d.factorial := by
      have := _root_.two_mul_nat_card_alternatingGroup (α := Fin d)
      rwa [hcardS] at this
    have hle : Nat.card (alternatingGroup (Fin d)) ≤ Nat.card G :=
      Subgroup.card_le_of_le hA
    omega
  · intro hge
    have hpos : 0 < Nat.card G := Nat.card_pos
    have hidx_le : G.index ≤ 2 := by nlinarith
    exact Equiv.Perm.alternatingGroup_le_of_index_le_two hidx_le

/-- If `⟨gens⟩ ≤ Perm (Fin d)` (`d ≥ 2`) is transitive and `findBlockSystemP d gens` returns `none`,
then `⟨gens⟩` acts primitively on `Fin d` (`MulAction.IsPreprimitive`). -/
theorem isPreprimitive_of_findBlockSystemP_none {O : GOracle} {d : ℕ} (hd : 2 ≤ d)
    {gens : List (Perm (Fin d))}
    (htrans : ∀ x y : Fin d, ∃ g ∈ genGroup gens, g x = y)
    (hnone : (findBlockSystemP d gens).run O = none) :
    MulAction.IsPreprimitive (genGroup gens) (Fin d) := by
  classical
  have : MulAction.IsPretransitive (genGroup gens) (Fin d) :=
    ⟨fun x y => by obtain ⟨g, hg, hgx⟩ := htrans x y; exact ⟨⟨g, hg⟩, hgx⟩⟩
  refine ⟨fun {B} hB => ?_⟩
  by_contra hnt
  unfold MulAction.IsTrivialBlock at hnt
  rw [not_or] at hnt
  obtain ⟨hne_sub, hne_univ⟩ := hnt
  have hBne : B.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    subst hemp; exact hne_sub Set.subsingleton_empty
  obtain ⟨x₀, hx₀⟩ := hBne
  have hB_card_gt1 : 1 < B.toFinset.card := by
    by_contra hle; push Not at hle
    exact hne_sub fun a ha b hb =>
      Finset.card_le_one.1 hle a (Set.mem_toFinset.2 ha) b (Set.mem_toFinset.2 hb)
  have hB_card_lt : B.toFinset.card < d := by
    by_contra hge; push Not at hge
    have hcard_eq : B.toFinset.card = Fintype.card (Fin d) := by
      have hle := Finset.card_le_univ B.toFinset
      rw [Fintype.card_fin] at hle ⊢
      omega
    have htop : B.toFinset = Finset.univ := Finset.eq_univ_of_card _ hcard_eq
    apply hne_univ
    ext x; simp only [Set.mem_univ, iff_true]
    exact Set.mem_toFinset.1 (htop ▸ Finset.mem_univ x)
  -- Collect distinct translates `{g • B : g ∈ genGroup gens}` as a `List (List (Fin d))`
  let translates : Finset (Finset (Fin d)) :=
    Finset.univ.image fun g : genGroup gens => B.toFinset.image (fun x => g.1 x)
  let Blist : List (List (Fin d)) := translates.toList.map Finset.toList
  have hBlist_sys : IsBlockSystemOf Blist gens := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hmem : translates.toList[i.1]'(by simpa [Blist] using i.isLt) ∈ translates :=
        Finset.mem_toList.1 (List.getElem_mem _)
      obtain ⟨g, -, hg⟩ := Finset.mem_image.1 hmem
      intro hemp
      have h1 : (translates.toList[i.1]'(by simpa [Blist] using i.isLt)).toList = [] := by
        simpa [Blist] using hemp
      have h2 := Finset.toList_eq_nil.1 h1
      rw [← hg] at h2
      have : g.1 x₀ ∈ B.toFinset.image (fun x => g.1 x) :=
        Finset.mem_image.2 ⟨x₀, Set.mem_toFinset.2 hx₀, rfl⟩
      rw [h2] at this; simp at this
    · intro x
      obtain ⟨g, hg, hgx⟩ := htrans x₀ x
      let Sx : Finset (Fin d) := B.toFinset.image (fun y => g y)
      have hSx_mem : Sx ∈ translates := Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
      obtain ⟨i, hi, hSi⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hSx_mem)
      have hi' : i < Blist.length := by simpa [Blist] using hi
      refine ⟨⟨i, hi'⟩, ?_, fun j hj => ?_⟩
      · simp only [Fin.getElem_fin, Blist, List.getElem_map, Finset.mem_toList, hSi]
        exact Finset.mem_image.2 ⟨x₀, Set.mem_toFinset.2 hx₀, hgx⟩
      · have hj_mem : translates.toList[j.1]'(by simpa [Blist] using j.isLt) ∈ translates :=
          Finset.mem_toList.1 (List.getElem_mem _)
        obtain ⟨g₂, -, hg₂⟩ := Finset.mem_image.1 hj_mem
        have hx_in2 : x ∈ (g₂ • B : Set (Fin d)) := by
          have : x ∈ translates.toList[j.1]'(by simpa [Blist] using j.isLt) := by
            simpa [Blist] using hj
          rw [← hg₂] at this
          obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 this
          exact ⟨y, Set.mem_toFinset.1 hy, hyx⟩
        have hx_in1 : x ∈ ((⟨g, hg⟩ : genGroup gens) • B : Set (Fin d)) := ⟨x₀, hx₀, hgx⟩
        have hEqSet : (g₂ • B : Set (Fin d)) = ((⟨g, hg⟩ : genGroup gens) • B : Set (Fin d)) := by
          by_contra hne
          exact Set.disjoint_left.1 (hB hne) hx_in2 hx_in1
        have hEqFin : translates.toList[j.1]'(by simpa [Blist] using j.isLt) = Sx := by
          rw [← hg₂]
          ext z; simp only [Sx, Finset.mem_image, Set.mem_toFinset]
          change z ∈ (g₂ • B : Set (Fin d)) ↔ z ∈ ((⟨g, hg⟩ : genGroup gens) • B : Set (Fin d))
          rw [hEqSet]
        have hnd_tl := Finset.nodup_toList translates
        have hidx : (⟨j.1, by simpa [Blist] using j.isLt⟩ : Fin translates.toList.length) = ⟨i, hi⟩ :=
          (List.nodup_iff_injective_getElem.1 hnd_tl) (hEqFin.trans hSi.symm)
        exact Fin.ext (congrArg (Fin.val : Fin translates.toList.length → ℕ) hidx)
    · intro g hg i
      have hi_mem : translates.toList[i.1]'(by simpa [Blist] using i.isLt) ∈ translates :=
        Finset.mem_toList.1 (List.getElem_mem _)
      obtain ⟨g₁, -, hg₁⟩ := Finset.mem_image.1 hi_mem
      let S₂ : Finset (Fin d) := B.toFinset.image (fun y => (g * g₁.1) y)
      have hS₂_mem : S₂ ∈ translates :=
        Finset.mem_image.2 ⟨⟨g * g₁.1, (genGroup gens).mul_mem (mem_genGroup_of_mem hg) g₁.2⟩,
          Finset.mem_univ _, rfl⟩
      obtain ⟨j, hj, hSj⟩ := List.mem_iff_getElem.1 (Finset.mem_toList.2 hS₂_mem)
      refine ⟨⟨j, by simpa [Blist] using hj⟩, fun x hx => ?_⟩
      have hx' : x ∈ translates.toList[i.1]'(by simpa [Blist] using i.isLt) := by simpa [Blist] using hx
      rw [← hg₁] at hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx'
      simp only [Fin.getElem_fin, Blist, List.getElem_map, Finset.mem_toList, hSj]
      exact Finset.mem_image.2 ⟨y, hy, rfl⟩
  have hlen_gt1 : 1 < Blist.length := by
    have h1 : B.toFinset ∈ translates := Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp⟩
    obtain ⟨y, hy⟩ : ∃ y : Fin d, y ∉ B := by
      by_contra hall; push Not at hall; exact hne_univ (Set.eq_univ_of_forall hall)
    obtain ⟨g, hg, hgy⟩ := htrans x₀ y
    have h2 : B.toFinset.image (fun z => g z) ∈ translates :=
      Finset.mem_image.2 ⟨⟨g, hg⟩, Finset.mem_univ _, rfl⟩
    have hne12 : B.toFinset ≠ B.toFinset.image (fun z => g z) := by
      intro heq
      have hy_in : y ∈ B.toFinset.image (fun z => g z) :=
        Finset.mem_image.2 ⟨x₀, Set.mem_toFinset.2 hx₀, hgy⟩
      rw [← heq] at hy_in
      exact hy (Set.mem_toFinset.1 hy_in)
    have hcard_gt1 : 1 < translates.card := Finset.one_lt_card.2 ⟨_, h1, _, h2, hne12⟩
    simpa [Blist] using hcard_gt1
  have hlen_lt : Blist.length < d := by
    have hnd : ∀ b ∈ Blist, b.Nodup := by
      intro b hb; obtain ⟨S, -, rfl⟩ := List.mem_map.1 hb; exact Finset.nodup_toList S
    have hsum := sum_length_eq_of_isBlockSystemOf hBlist_sys hnd
    have hge2 : ∀ b ∈ Blist, 2 ≤ b.length := by
      intro b hb
      obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hb
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_toList.1 hS)
      rw [Finset.length_toList, Finset.card_image_of_injective _ g.1.injective]
      omega
    have hmul : 2 * Blist.length ≤ (Blist.map List.length).sum := by
      have aux : ∀ l : List (List (Fin d)), (∀ b ∈ l, 2 ≤ b.length) →
          2 * l.length ≤ (l.map List.length).sum := by
        intro l; induction l with
        | nil => intro _; simp
        | cons b tl ih =>
          intro h; have h1 := h b (by simp); have h2 := ih fun x hx => h x (by simp [hx])
          simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact aux Blist hge2
    omega
  obtain ⟨B', hrun', -⟩ := findBlockSystemP_complete O htrans hBlist_sys hlen_gt1 hlen_lt
  rw [hnone] at hrun'; cases hrun'

end Bridges

end GaloisGroups.E2E.Primitive

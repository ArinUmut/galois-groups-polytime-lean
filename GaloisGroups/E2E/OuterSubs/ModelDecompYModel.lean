import GaloisGroups.E2E.OuterSubs.ModelDecompL
import GaloisGroups.E2E.OuterSubs.DecompY
import GaloisGroups.E2E.Geometry.YOps8

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000

/-!
# Family (Y): explicit witnesses for the cyclic decomposition

`DecompY.lean` proves `GSp = ⟨Sp, z₁⟩` and `AΓSp = ⟨AffGSp, z₀⟩` with witnesses produced by the
abstract cyclic-quotient lemma `exists_eq_closure_ker`. For the list-level `ModelDecomp` the
witnesses must be the concrete list elements `permA (opDiagB c)` and `permA (opFrobY β)`. This file
identifies the model-level representatives of those elements:

* `dgPermS (fun _ => c)` is the constant scaling of the even coordinates; its multiplier is `c`,
  so for a generating `c` it generates `GSp` over `Sp` (`GSp_eq_closure_dgPermS`) and `AffGSp` over
  `ASp` (`AffGSp_eq_closure_dgPermS`);
* `frobPerm p g hg` is the Frobenius similitude; its image under `sig` is `frobAut K p`, which
  generates `Aut K`, so it generates `AΓSp` over `AffGSp` (`AGammaSp_eq_closure_frobPerm`).
-/

open Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry GaloisGroups.E2E.NumberTheoryProg

open scoped LinearAlgebra.Projectivization

section Model

variable {K : Type} [Field K] [Finite K] {m : ℕ}

/-- The constant scaling `dgPermS (fun _ => c)` is linear. -/
theorem dgPermS_const_mem_GLV [NeZero m] {c : K} (hc : c ≠ 0) :
    dgPermS (m := m) (fun _ => c) (fun _ => hc) ∈ GLV K (Fin m → K) := by
  let L : (Fin m → K) ≃ₗ[K] (Fin m → K) :=
    { toFun := dgv (fun _ => c)
      invFun := dgv (fun _ => c⁻¹)
      map_add' := dgv_add (fun _ => c)
      map_smul' := dgv_smul (fun _ => c)
      left_inv := by
        intro x
        funext j
        unfold dgv
        split_ifs with h
        · rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
        · simp
      right_inv := by
        intro x
        funext j
        unfold dgv
        split_ifs with h
        · rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
        · simp }
  refine ⟨L, ?_⟩
  exact Equiv.ext fun x => rfl

/-- The constant scaling `dgPermS (fun _ => c)` is a similitude of `Bg g` with multiplier `c`. -/
theorem dgPermS_const_mem_GammaSp {g : ℕ → K} {c : K} (hc : c ≠ 0) :
    dgPermS (m := m) (fun _ => c) (fun _ => hc) ∈
      GammaSp K (Fin m → K) (Bg (m := m) g) :=
  mem_GammaSp_iff.2 ⟨RingEquiv.refl K, c, hc, dgPermS_const_isSSim (m := m) g c hc⟩

/-- The constant scaling `dgPermS (fun _ => c)` is a linear similitude. -/
theorem dgPermS_const_mem_GSp [NeZero m] {g : ℕ → K} {c : K} (hc : c ≠ 0) :
    dgPermS (m := m) (fun _ => c) (fun _ => hc) ∈ GSp (K := K) (V := Fin m → K) (Bg g) :=
  ⟨dgPermS_const_mem_GammaSp (m := m) (g := g) hc,
    dgPermS_const_mem_GLV (m := m) hc⟩

/-- **The multiplier of the constant scaling is `c`.** -/
theorem mult_dgPermS_const [NeZero m] {g : ℕ → K} (hBn : (Bg (m := m) g).Nondegenerate)
    {c : K} (hc : c ≠ 0) :
    mult (⟨dgPermS (m := m) (fun _ => c) (fun _ => hc),
        dgPermS_const_mem_GSp (m := m) (g := g) hc⟩ :
      GSp (K := K) (V := Fin m → K) (Bg g)) = Units.mk0 c hc := by
  apply Units.ext
  exact mult_unique hBn (mult_spec _) (dgPermS_const_isSSim (m := m) g c hc).2.2

end Model

section Closure

variable {K : Type} [Field K] [Finite K] {m : ℕ} [NeZero m]

/-- **`GSp(Bg g) = ⟨Sp, dgPermS c⟩`** for a multiplier `c` generating `Kˣ`. -/
theorem GSp_eq_closure_dgPermS {g : ℕ → K} (hm : m % 2 = 0)
    (hg : ∀ a, g a ≠ 0) {c : K} (hc : c ≠ 0)
    (hgen : Subgroup.zpowers (Units.mk0 c hc) = ⊤) :
    GSp (K := K) (V := Fin m → K) (Bg (m := m) g) = Subgroup.closure
      ((Sp K (Fin m → K) (Bg (m := m) g) : Set (Perm (Fin m → K))) ∪
        {dgPermS (m := m) (fun _ => c) (fun _ => hc)}) := by
  classical
  have hBn : (Bg (m := m) g).Nondegenerate :=
    Bg_nondegenerate (m := m) g hm (fun a _ => hg a)
  have hmem : dgPermS (m := m) (fun _ => c) (fun _ => hc) ∈
      GSp (K := K) (V := Fin m → K) (Bg (m := m) g) :=
    dgPermS_const_mem_GSp (m := m) (g := g) hc
  have hmult : mult (⟨dgPermS (m := m) (fun _ => c) (fun _ => hc), hmem⟩ :
      GSp (K := K) (V := Fin m → K) (Bg (m := m) g)) = Units.mk0 c hc :=
    mult_dgPermS_const (m := m) hBn hc
  -- the multiplier range is all of `Kˣ`
  have hrange : (multHom hBn).range = ⊤ := by
    rw [eq_top_iff]
    intro u _
    refine MonoidHom.mem_range.2 ⟨⟨dgPermS (m := m) (fun _ => (u : K)) (fun _ => u.ne_zero),
      dgPermS_const_mem_GSp (m := m) (g := g) u.ne_zero⟩, ?_⟩
    show mult (⟨dgPermS (m := m) (fun _ => (u : K)) (fun _ => u.ne_zero),
      dgPermS_const_mem_GSp (m := m) (g := g) u.ne_zero⟩ :
        GSp (K := K) (V := Fin m → K) (Bg (m := m) g)) = u
    rw [mult_dgPermS_const (m := m) hBn u.ne_zero]
    exact Units.ext rfl
  have hz : ∀ y : Kˣ, y ∈ (multHom hBn).range →
      ∃ k : ℤ, y = (multHom hBn)
        ⟨dgPermS (m := m) (fun _ => c) (fun _ => hc), hmem⟩ ^ k := by
    intro y _
    have hy : y ∈ Subgroup.zpowers (Units.mk0 c hc) := by rw [hgen]; exact Subgroup.mem_top y
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hy
    refine ⟨k, ?_⟩
    rw [show (multHom hBn) ⟨dgPermS (m := m) (fun _ => c) (fun _ => hc), hmem⟩ =
      Units.mk0 c hc from hmult]
    exact hk.symm
  have htop := eq_closure_ker_of_zpowers (multHom hBn) hz
  rw [multHom_ker] at htop
  exact closure_subgroupOf_map_subtype (G := Perm (Fin m → K))
    (H := Sp K (Fin m → K) (Bg (m := m) g))
    (K := GSp (K := K) (V := Fin m → K) (Bg (m := m) g))
    (z := (⟨dgPermS (m := m) (fun _ => c) (fun _ => hc), hmem⟩ :
      GSp (K := K) (V := Fin m → K) (Bg (m := m) g)))
    (Sp_le_GSp (Bg (m := m) g)) htop

/-- **`AffGSp(Bg g) = ⟨ASp, dgPermS c⟩`** for a multiplier `c` generating `Kˣ`. -/
theorem AffGSp_eq_closure_dgPermS {g : ℕ → K} (hm : m % 2 = 0)
    (hg : ∀ a, g a ≠ 0) {c : K} (hc : c ≠ 0)
    (hgen : Subgroup.zpowers (Units.mk0 c hc) = ⊤) :
    AffGSp (K := K) (V := Fin m → K) (Bg (m := m) g) = Subgroup.closure
      ((ASp (K := K) (V := Fin m → K) (Bg (m := m) g) : Set (Perm (Fin m → K))) ∪
        {dgPermS (m := m) (fun _ => c) (fun _ => hc)}) := by
  have hz : dgPermS (m := m) (fun _ => c) (fun _ => hc) ∈
      GSp (K := K) (V := Fin m → K) (Bg (m := m) g) :=
    dgPermS_const_mem_GSp (m := m) (g := g) hc
  have hgen' := GSp_eq_closure_dgPermS (m := m) hm hg hc hgen
  refine le_antisymm ?_ ?_
  · rintro π ⟨g', hg', b, hb⟩
    have hπ : (π : Perm (Fin m → K)) = Equiv.addRight b * g' := Equiv.ext hb
    rw [hπ]
    have hg1 : g' ∈ Subgroup.closure ((Sp K (Fin m → K) (Bg (m := m) g) : Set _) ∪
        {dgPermS (m := m) (fun _ => c) (fun _ => hc)}) := by
      rw [← hgen']
      exact hg'
    have hmono : Subgroup.closure ((Sp K (Fin m → K) (Bg (m := m) g) : Set _) ∪
          {dgPermS (m := m) (fun _ => c) (fun _ => hc)}) ≤
        Subgroup.closure ((ASp (K := K) (V := Fin m → K) (Bg (m := m) g) : Set _) ∪
          {dgPermS (m := m) (fun _ => c) (fun _ => hc)}) := by
      refine Subgroup.closure_mono ?_
      rintro x (hx | hx)
      · exact Set.mem_union_left _
          (mem_affineImage_of_mem (Sp K (Fin m → K) (Bg (m := m) g)) _ hx)
      · exact Set.mem_union_right _ hx
    exact Subgroup.mul_mem _
      (Subgroup.subset_closure (Set.mem_union_left _
        (addRight_mem_affineImage (Sp K (Fin m → K) (Bg (m := m) g)) _ b)))
      (hmono hg1)
  · rw [Subgroup.closure_le]
    rintro x (hx | hx)
    · exact ASp_le_AffGSp (Bg (m := m) g) hx
    · rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact mem_affineImage_of_mem (GSp (K := K) (V := Fin m → K) (Bg (m := m) g)) _ hz

end Closure

section Automorphisms

variable {K : Type} [Field K] [Finite K] {m : ℕ} [NeZero m] [Nontrivial (Fin m → K)]

/-- The Frobenius similitude is an element of `AΓSp(Bg g)`. -/
theorem frobPerm_mem_AGammaSp {g : ℕ → K} (hg : ∀ a, g a ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    frobPerm (m := m) p g hg ∈ AGammaSp K (Bg (m := m) g) :=
  mem_affineImage_of_mem (GammaSp K (Fin m → K) (Bg (m := m) g)) _
    (mem_GammaSp_iff.2 ⟨frobAut K p, 1, one_ne_zero, frobPerm_isSSim (m := m) p g hg⟩)

/-- **The Frobenius similitude fixes `0`.** -/
theorem frobPerm_zero {g : ℕ → K} (hg : ∀ a, g a ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    frobPerm (m := m) p g hg 0 = 0 := by
  funext j
  simp [frobPerm_apply, coordAut, dgv]

/-- **`gammaSigma` of the Frobenius similitude is `frobAut K p`.** -/
theorem gammaSigma_frobPerm {g : ℕ → K} (hg : ∀ a, g a ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP K p]
    (hGL : frobPerm (m := m) p g hg ∈ GammaL K (Fin m → K)) :
    gammaSigma K (Fin m → K) ⟨frobPerm (m := m) p g hg, hGL⟩ = frobAut K p := by
  have hfix := frobPerm_zero (m := m) hg p
  have hlin : linPerm (frobPerm (m := m) p g hg) = frobPerm (m := m) p g hg := by
    ext x
    rw [linPerm_apply, hfix, sub_zero]
  let gl : GammaL K (Fin m → K) :=
    ⟨linPerm (frobPerm (m := m) p g hg), by rw [hlin]; exact hGL⟩
  have he : gl = ⟨frobPerm (m := m) p g hg, hGL⟩ := Subtype.ext hlin
  have hmain : gammaSigma K (Fin m → K) gl = frobAut K p := by
    refine sigma_unique (V := Fin m → K) (g := linPerm (frobPerm (m := m) p g hg))
      (σ := gammaSigma K (Fin m → K) gl) (τ := frobAut K p) ?_ ?_
    · intro c x
      exact gammaSigma_spec gl c x
    · intro c x
      rw [hlin]
      exact (frobPerm_isSSim (m := m) p g hg).2.1 c x
  rw [← he]
  exact hmain

/-- **`sig` of the Frobenius similitude is `frobAut K p`.** -/
theorem sig_frobPerm {g : ℕ → K} (hg : ∀ a, g a ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    sig (K := K) (V := Fin m → K) (Bg (m := m) g)
      ⟨frobPerm (m := m) p g hg, frobPerm_mem_AGammaSp (m := m) hg p⟩ = frobAut K p := by
  rw [sig_apply]
  have hfix := frobPerm_zero (m := m) hg p
  have hlin : linPerm (frobPerm (m := m) p g hg) = frobPerm (m := m) p g hg := by
    ext x
    rw [linPerm_apply, hfix, sub_zero]
  have he : (⟨linPerm (frobPerm (m := m) p g hg),
      (mem_AGammaL_iff.1 (AGammaSp_le_AGammaL (Bg (m := m) g)
        (frobPerm_mem_AGammaSp (m := m) hg p))).1⟩ : GammaL K (Fin m → K)) =
      ⟨frobPerm (m := m) p g hg,
        (GammaSp_le_GammaL (Bg (m := m) g)
          (mem_GammaSp_iff.2 ⟨frobAut K p, 1, one_ne_zero,
            frobPerm_isSSim (m := m) p g hg⟩))⟩ := Subtype.ext hlin
  rw [he]
  exact gammaSigma_frobPerm (m := m) (g := g) hg p _

/-- **`AΓSp(Bg g) = ⟨AffGSp, frobPerm⟩`.** -/
theorem AGammaSp_eq_closure_frobPerm {g : ℕ → K} (hg : ∀ a, g a ≠ 0)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    AGammaSp K (Bg (m := m) g) = Subgroup.closure
      ((AffGSp (K := K) (V := Fin m → K) (Bg (m := m) g) : Set (Perm (Fin m → K))) ∪
        {frobPerm (m := m) p g hg}) := by
  classical
  haveI hfin : Finite (RingAut K) :=
    Finite.of_injective (fun f : RingAut K => (f : K → K))
      (fun a b h => RingEquiv.ext (congrFun h))
  have hmem : frobPerm (m := m) p g hg ∈ AGammaSp K (Bg (m := m) g) :=
    frobPerm_mem_AGammaSp (m := m) hg p
  have hsig : sig (K := K) (V := Fin m → K) (Bg (m := m) g)
      ⟨frobPerm (m := m) p g hg, hmem⟩ = frobAut K p :=
    sig_frobPerm (m := m) hg p
  have hz : ∀ y : RingAut K,
      y ∈ (sig (K := K) (V := Fin m → K) (Bg (m := m) g)).range →
      ∃ k : ℤ, y = (sig (K := K) (V := Fin m → K) (Bg (m := m) g)
        ⟨frobPerm (m := m) p g hg, hmem⟩) ^ k := by
    intro y _
    obtain ⟨j, hj⟩ := ringAut_pow_frob K p y
    refine ⟨(j : ℤ), ?_⟩
    rw [hsig, zpow_natCast]
    exact RingEquiv.ext fun x => (hj x).trans (frobAut_pow_apply p j x).symm
  have htop := eq_closure_ker_of_zpowers (sig (K := K) (V := Fin m → K) (Bg (m := m) g)) hz
  rw [sig_ker] at htop
  exact closure_subgroupOf_map_subtype (G := Perm (Fin m → K))
    (H := AffGSp (K := K) (V := Fin m → K) (Bg (m := m) g))
    (K := AGammaSp K (Bg (m := m) g))
    (z := (⟨frobPerm (m := m) p g hg, hmem⟩ : AGammaSp K (Bg (m := m) g)))
    (AffGSp_le_AGammaSp (Bg (m := m) g)) htop

/-- **`AffGSp ⊴ AΓSp`.** -/
theorem AffGSp_normal_AGammaSp {g : ℕ → K} :
    ((AffGSp (K := K) (V := Fin m → K) (Bg (m := m) g)).subgroupOf
      (AGammaSp K (Bg (m := m) g))).Normal := by
  rw [← sig_ker]
  exact MonoidHom.normal_ker _

end Automorphisms

end GaloisGroups.E2E.OuterSubs

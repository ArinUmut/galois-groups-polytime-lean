import GaloisGroups.E2E.NumberTheoryProg.P12Galois

/-!
# Proposition 1.2, E.6–E.10 on the program's data: primitivity of `Gal(f)` and the read-off

Let `ξ i j` enumerate the roots of `g_i = A + y r_i X` (the program's enumeration), and let
`f ∈ ℤ[X]` have the `5^k` distinct roots `Φ_c(w) = Σ_i Σ_{j=1}^{2k} c^j ξ_{i,w_i}^j`, labelled by
`m < 5^k` through the base-5 digits `w = decode m`. Then (`prop12_main`):

* `Gal(f)` acts primitively on the roots of `f` (E.6–E.9, via `exists_blocks` and the repository's
  `isPrimitiveGal_of_blocks`);
* for any list `gens` generating `GalLab f ℓ_f`, the read-off top actions generate `GalLab h ℓ_h`
  (E.10): `genGroup (gens.map readoff) = GalLab h ℓ_h`.

* `PhiC`: `Φ_c` over `ℂ`; `decodeEquiv`.
* `IsPiOf B π ρ`: `π` is the product action of `ρ` on the labels; `isPiOf_mul`, `isPiOf_inv`,
  `isPiOf_one`, `readoff_of_isPiOf`.
-/

open Polynomial NumberField IntermediateField Equiv

namespace GaloisGroups.E2E.NumberTheoryProg

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheory

/-- `Φ_c(w) = Σ_i Σ_{j=1}^{d} c^j ξ_{i,w_i}^j` over `ℂ`. -/
noncomputable def PhiC {k : ℕ} (ξ : Fin k → Fin 5 → ℂ) (d c : ℕ) (w : Fin k → Fin 5) : ℂ :=
  ∑ i, ∑ j ∈ Finset.Icc 1 d, (c : ℂ) ^ j * (ξ i (w i)) ^ j

/-- The labels `Fin n ≃ [5]^k` for `n = 5^k`. -/
def decodeEquiv {k n : ℕ} (hn : n = 5 ^ k) : Fin n ≃ (Fin k → Fin 5) :=
  (finCongr hn).trans finFunctionFinEquiv.symm

theorem decodeEquiv_apply {k n : ℕ} (hn : n = 5 ^ k) (m : Fin n) :
    decodeEquiv hn m = decode hn m := rfl

section Pi

variable {G L : Type*} [Group G] [Field L] [MulSemiringAction G L] {k n : ℕ} (B : Blocks G L k)
  (hn : n = 5 ^ k)

/-- `π` is the product action of `ρ` on the labels. -/
def IsPiOf (π : Perm (Fin n)) (ρ : G) : Prop := ∀ m, decode hn (π m) = B.actFun ρ (decode hn m)

variable {B hn}

theorem isPiOf_one : IsPiOf B hn 1 1 := fun m => by simp [B.actFun_one]

theorem isPiOf_mul {π₁ π₂ : Perm (Fin n)} {ρ₁ ρ₂ : G} (h₁ : IsPiOf B hn π₁ ρ₁)
    (h₂ : IsPiOf B hn π₂ ρ₂) : IsPiOf B hn (π₁ * π₂) (ρ₁ * ρ₂) := fun m => by
  rw [Perm.mul_apply, h₁, h₂, B.actFun_mul]

theorem isPiOf_inv {π : Perm (Fin n)} {ρ : G} (h : IsPiOf B hn π ρ) : IsPiOf B hn π⁻¹ ρ⁻¹ := by
  intro m
  have := h (π⁻¹ m)
  have e : π (π⁻¹ m) = m := by simp
  rw [e] at this
  rw [this, ← B.actFun_mul, inv_mul_cancel, B.actFun_one]

theorem tau_inv (ρ : G) : B.τ ρ⁻¹ = (B.τ ρ)⁻¹ := by
  have := B.tau_mul ρ⁻¹ ρ
  rw [inv_mul_cancel, B.tau_one] at this
  exact eq_inv_of_mul_eq_one_left this.symm

theorem readoff_of_isPiOf {π : Perm (Fin n)} {ρ : G} (h : IsPiOf B hn π ρ) :
    readoff k n π = B.τ ρ := by
  refine readoff_eq hn π (B.τ ρ) (fun i => B.s ρ i) (fun i => B.s ρ⁻¹ i)
    (fun m => ?_) (fun m => ?_)
  · rw [h m]; rfl
  · rw [isPiOf_inv h m]
    funext l
    simp only [Blocks.actFun, actOf, tau_inv]

/-- The product action of `ρ` as a permutation of the labels. -/
def piOf (ρ : G) : Perm (Fin n) where
  toFun m := (decodeEquiv hn).symm (B.actFun ρ (decodeEquiv hn m))
  invFun m := (decodeEquiv hn).symm (B.actFun ρ⁻¹ (decodeEquiv hn m))
  left_inv m := by simp [← B.actFun_mul, B.actFun_one]
  right_inv m := by simp [← B.actFun_mul, B.actFun_one]

theorem isPiOf_piOf (ρ : G) : IsPiOf B hn (piOf (B := B) (hn := hn) ρ) ρ := fun m => by
  change decodeEquiv hn ((decodeEquiv hn).symm _) = _
  rw [Equiv.apply_symm_apply]; rfl

end Pi

section Main

variable {h : ℤ[X]} (ℓ : Labelling h) (Q : QuinticData h) {N : ℤ[X]}

set_option maxHeartbeats 1600000 in
/-- **Proposition 1.2 on the program's data (E.6–E.10).** -/
theorem prop12_main (hh : h.Monic) (hirr : Irreducible h) (hk : 1 ≤ h.natDegree)
    (hN : N.map (Int.castRingHom ℂ) = ∏ i, gC ℓ Q i)
    (ξ : Fin h.natDegree → Fin 5 → ℂ) (hξ : ∀ i j, (gC ℓ Q i).IsRoot (ξ i j))
    (hξi : ∀ i, Function.Injective (ξ i)) (c : ℕ) (f : ℤ[X])
    (hn : f.natDegree = 5 ^ h.natDegree)
    (hf : f.map (Int.castRingHom ℂ) =
      ∏ m : Fin f.natDegree, (X - C (PhiC ξ (2 * h.natDegree) c (decode hn m))))
    (hinj : Function.Injective fun m : Fin f.natDegree => PhiC ξ (2 * h.natDegree) c (decode hn m))
    (ℓf : Labelling f) (hℓf : ∀ m, (ℓf m : ℂ) = PhiC ξ (2 * h.natDegree) c (decode hn m)) :
    IsPrimitiveGal f ∧ ∀ gens : List (Perm (Fin f.natDegree)), genGroup gens = GalLab f ℓf →
      genGroup (gens.map (readoff h.natDegree f.natDegree)) = GalLab h ℓ := by
  classical
  obtain ⟨B, i₀, hBξ, hτr, htop, hcoord, hinert⟩ := exists_blocks ℓ Q hh hirr hk hN ξ hξ hξi
  have hPhi : ∀ w, ((B.Phi (2 * h.natDegree) c w : Lf N) : ℂ) = PhiC ξ (2 * h.natDegree) c w := by
    intro w
    simp only [Blocks.Phi, PhiC]
    push_cast
    simp only [hBξ]
  have hPhiinj : Function.Injective (B.Phi (2 * h.natDegree) c) := by
    intro w w' hw
    have e : PhiC ξ (2 * h.natDegree) c w = PhiC ξ (2 * h.natDegree) c w' := by rw [← hPhi, ← hPhi, hw]
    obtain ⟨m, rfl⟩ := (decodeEquiv hn).surjective w
    obtain ⟨m', rfl⟩ := (decodeEquiv hn).surjective w'
    rw [decodeEquiv_apply, decodeEquiv_apply] at e ⊢
    have hm : m = m' := hinj e
    rw [hm]
  have hfL : (fQ f).map (algebraMap ℚ (Lf N)) = ∏ w, (X - C (B.Phi (2 * h.natDegree) c w)) := by
    apply Polynomial.map_injective ((Lf N).val : Lf N →+* ℂ) (RingHom.injective _)
    have e1 : ((fQ f).map (algebraMap ℚ (Lf N))).map ((Lf N).val : Lf N →+* ℂ) =
        f.map (Int.castRingHom ℂ) := by
      rw [Polynomial.map_map, fQ, Polynomial.map_map]; congr 1
    rw [e1, hf, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    refine Fintype.prod_equiv (decodeEquiv hn) _ _ fun m => ?_
    congr 2
    exact (hPhi _).symm
  have hprim : IsPrimitiveGal f :=
    isPrimitiveGal_of_blocks B (2 * h.natDegree) c hfL hPhiinj i₀ htop (fun a _ => hcoord a) hinert
  refine ⟨hprim, fun gens hgens => ?_⟩
  -- the roots in `L`
  have hmemf : ∀ m, (ℓf m : ℂ) ∈ Lf N := fun m => by
    rw [hℓf, ← hPhi]; exact (B.Phi (2 * h.natDegree) c (decode hn m)).2
  have hℓfL : ∀ m, (⟨ℓf m, hmemf m⟩ : Lf N) = B.Phi (2 * h.natDegree) c (decode hn m) := fun m =>
    Subtype.ext (by rw [hℓf, hPhi])
  have hsmul : ∀ (ρ : Lf N ≃ₐ[ℚ] Lf N) w, ρ (B.Phi (2 * h.natDegree) c w) = B.Phi (2 * h.natDegree) c (B.actFun ρ w) :=
    fun ρ w => B.Phi_smul (2 * h.natDegree) c ρ w
  have hpiGal : ∀ π, π ∈ GalLab f ℓf ↔ ∃ ρ : Lf N ≃ₐ[ℚ] Lf N, IsPiOf B hn π ρ := by
    intro π
    rw [galLab_iff_L ℓf (Lf N) hmemf]
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨ρ, fun m => hPhiinj ?_⟩
      have := hρ m
      rw [hℓfL, hsmul, hℓf, ← hPhi] at this
      exact (Subtype.val_injective this).symm
    · rintro ⟨ρ, hρ⟩
      refine ⟨ρ, fun m => ?_⟩
      rw [hℓfL, hsmul, ← hρ m, hPhi, hℓf]
  have hτGal : ∀ σ, σ ∈ GalLab h ℓ ↔ ∃ ρ : Lf N ≃ₐ[ℚ] Lf N, σ = B.τ ρ := by
    intro σ
    rw [galLab_iff_L ℓ (Lf N) (r_mem_L ℓ Q hN)]
    constructor
    · rintro ⟨ρ, hρ⟩
      refine ⟨ρ, Equiv.ext fun i => ℓ.injective (Subtype.ext ?_)⟩
      rw [← hρ i, hτr ρ i]
    · rintro ⟨ρ, rfl⟩
      exact ⟨ρ, fun i => hτr ρ i⟩
  have hreadGal : ∀ π ∈ GalLab f ℓf, ∃ ρ : Lf N ≃ₐ[ℚ] Lf N, IsPiOf B hn π ρ ∧
      readoff h.natDegree f.natDegree π = B.τ ρ := fun π hπ => by
    obtain ⟨ρ, hρ⟩ := (hpiGal π).1 hπ
    exact ⟨ρ, hρ, readoff_of_isPiOf hρ⟩
  rw [← hgens] at hreadGal hpiGal
  apply le_antisymm
  · unfold genGroup
    rw [Subgroup.closure_le]
    rintro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hx
    obtain ⟨ρ, -, hr⟩ := hreadGal g (Subgroup.subset_closure hg)
    rw [SetLike.mem_coe, hr, hτGal]
    exact ⟨ρ, rfl⟩
  · intro σ hσ
    obtain ⟨ρ, rfl⟩ := (hτGal σ).1 hσ
    have hπρ : piOf (B := B) (hn := hn) ρ ∈ genGroup gens := (hpiGal _).2 ⟨ρ, isPiOf_piOf ρ⟩
    rw [← readoff_of_isPiOf (isPiOf_piOf (B := B) (hn := hn) ρ)]
    unfold genGroup at hπρ ⊢
    revert hπρ
    generalize piOf (B := B) (hn := hn) ρ = π₀
    intro hπρ
    induction hπρ using Subgroup.closure_induction with
    | mem x hx => exact Subgroup.subset_closure (List.mem_map_of_mem hx)
    | one =>
      rw [readoff_of_isPiOf (isPiOf_one (B := B) (hn := hn)), B.tau_one]
      exact Subgroup.one_mem _
    | mul x y hx hy ihx ihy =>
      obtain ⟨ρx, hρx, hrx⟩ := hreadGal x hx
      obtain ⟨ρy, hρy, hry⟩ := hreadGal y hy
      rw [readoff_of_isPiOf (isPiOf_mul hρx hρy), B.tau_mul, ← hrx, ← hry]
      exact Subgroup.mul_mem _ ihx ihy
    | inv x hx ih =>
      obtain ⟨ρx, hρx, hrx⟩ := hreadGal x hx
      rw [readoff_of_isPiOf (isPiOf_inv hρx), tau_inv, ← hrx]
      exact Subgroup.inv_mem _ ih

end Main

end GaloisGroups.E2E.NumberTheoryProg
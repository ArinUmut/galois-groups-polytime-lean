import GaloisGroups.E2E.NumberTheory.Reduction
import GaloisGroups.OuterPart

/-!
# Frobenius readings modulo `p` (Proposition 4.9)

Paper reference: Proposition 4.9, §4.2 (D.22–D.25).

* `exists_frob_mem_residueGroup`: on residue labels (the roots of `f` in `S ⧸ Q`), the `q`-power map
  is the action of a Frobenius element, so it lies in the Galois group on these labels (the twist,
  D.25, with labels at precision 1 as in R-4).
* `reading_eq_conj`: if `ρ` is the reduction bijection, `ι` the coordinatization over `ℂ` and `ι_p`
  the one over `F_{p^κ}`, then `F_p = ι_p ∘ (x ↦ x^p) ∘ ι_p⁻¹` equals `c ∘ Frob ∘ c⁻¹` with
  `c = ι_p ρ ι⁻¹`; so `F_p ∈ A` and `F_p` is conjugate in `A` to the Frobenius (D.22).
* `map_conj_eq_of_comm`, `zpowers_conj_eq_of_isCyclic`: images in the abelian quotient `A/A₁`
  are well defined, and conjugation preserves the cyclic subgroups of the cyclic normal subgroup
  `ν(A₁)` (D.23).
* `readings_field_part`, `readings_linear_part`: if every element of `Ḡ` is conjugate to a
  Frobenius at a scanned prime, the readings generate `C_{e'}` and `C_m` (D.24).
* `outer_eq`: `G = ⟨ν⁻¹(C_m) ∩ A₁, σ₀⟩` (D.25).
-/

open Polynomial

namespace GaloisGroups.E2E.NumberTheory

section ResidueLabels

variable {R S : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
variable {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
variable (Q : Ideal S) [Q.IsPrime]

/-- **Residue labels (D.25, R-4).** Let all roots of the monic `f` lie in `S` and stay distinct
modulo `Q`, and transport the action of `G` on the roots to the roots of `f` in `S ⧸ Q` along the
reduction bijection. For a Frobenius element `σ` at `Q`, the transported `σ` is the `q`-power map;
in particular the `q`-power map is an element of the Galois group on residue labels. -/
theorem exists_frob_mem_residueGroup {f : R[X]} (hf : f.Monic)
    (hsplit : Multiset.card (f.aroots S) = f.natDegree)
    (hnodup : ((f.aroots S).map (Ideal.Quotient.mk Q)).Nodup)
    {σ : G} (H : IsArithFrobAt R σ Q) :
    (reduceRootEquiv Q hf hsplit hnodup).permCongr (rootPerm G f σ) ∈
        (rootPerm G f).range.map (Equiv.permCongrHom (reduceRootEquiv Q hf hsplit hnodup)).toMonoidHom ∧
      ∀ x : f.rootSet (S ⧸ Q),
        (((reduceRootEquiv Q hf hsplit hnodup).permCongr (rootPerm G f σ) x : f.rootSet (S ⧸ Q)) :
          S ⧸ Q) = (x : S ⧸ Q) ^ Nat.card (R ⧸ Q.under R) := by
  refine ⟨Subgroup.mem_map_of_mem _ ⟨σ, rfl⟩, fun x => ?_⟩
  set e := reduceRootEquiv Q hf hsplit hnodup
  rw [Equiv.permCongr_apply, reduceRootEquiv_coe, ← reduceRoot_coe Q hf,
    reduceRoot_frob Q hf H, reduceRoot_coe, ← reduceRootEquiv_coe Q hf hsplit hnodup,
    Equiv.apply_symm_apply]

end ResidueLabels

section Readings

/-- **Readings modulo `p` (D.22).** Let `ρ : Ω ≃ Ω_p` intertwine the action `σ` of a Frobenius on
the roots with the `p`-power map `φ` on the roots modulo `p`, and let `ι : Ω ≃ X`, `ι_p : Ω_p ≃ X`
be coordinatizations. Then `F_p = ι_p φ ι_p⁻¹` equals `c (ι σ ι⁻¹) c⁻¹` with `c = ι_p ρ ι⁻¹`. -/
theorem reading_eq_conj {Ω Ωp X : Type*} (ρ : Ω ≃ Ωp) (σ : Equiv.Perm Ω) (φ : Equiv.Perm Ωp)
    (hρ : ∀ a, ρ (σ a) = φ (ρ a)) (ι : Ω ≃ X) (ιp : Ωp ≃ X) :
    ιp.permCongr φ =
      (ι.symm.trans (ρ.trans ιp)) * ι.permCongr σ * (ι.symm.trans (ρ.trans ιp))⁻¹ := by
  ext x
  simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.symm_trans_apply,
    Equiv.trans_apply, Equiv.symm_apply_apply, hρ, Equiv.apply_symm_apply]

/-- Consequently `F_p ∈ A` whenever the Frobenius (on coordinates) and `c⁻¹ = ι ρ⁻¹ ι_p⁻¹` lie in
the subgroup `A`. -/
theorem reading_mem {Ω Ωp X : Type*} (ρ : Ω ≃ Ωp) (σ : Equiv.Perm Ω) (φ : Equiv.Perm Ωp)
    (hρ : ∀ a, ρ (σ a) = φ (ρ a)) (ι : Ω ≃ X) (ιp : Ωp ≃ X) (A : Subgroup (Equiv.Perm X))
    (hσ : ι.permCongr σ ∈ A) (hc : (ι.symm.trans (ρ.trans ιp))⁻¹ ∈ A) :
    ιp.permCongr φ ∈ A := by
  rw [reading_eq_conj ρ σ φ hρ ι ιp]
  exact A.mul_mem (A.mul_mem (A.inv_mem_iff.1 hc) hσ) hc

/-- Images in an abelian group do not see conjugation (D.23, field part). -/
theorem map_conj_eq_of_comm {A C : Type*} [Group A] [CommGroup C] (ψ : A →* C) (c g : A) :
    ψ (c * g * c⁻¹) = ψ g := by
  rw [map_mul, map_mul, map_inv, mul_comm (ψ c), mul_assoc, mul_inv_cancel, mul_one]

/-- **Power maps preserve the subgroups of a cyclic group (D.23).** In a finite group, conjugating
an element of a cyclic normal subgroup does not change the subgroup it generates. -/
theorem zpowers_conj_eq_of_isCyclic {Γ : Type*} [Group Γ] [Finite Γ] (Z : Subgroup Γ) [Z.Normal]
    [IsCyclic Z] {z : Γ} (hz : z ∈ Z) (γ : Γ) :
    Subgroup.zpowers (γ * z * γ⁻¹) = Subgroup.zpowers z := by
  have hw : γ * z * γ⁻¹ ∈ Z := (‹Z.Normal›).conj_mem z hz γ
  have hord : orderOf (γ * z * γ⁻¹) = orderOf z := by
    have := orderOf_injective (MulAut.conj γ).toMonoidHom (MulEquiv.injective _) z
    simpa using this
  have hZ : Subgroup.zpowers (⟨γ * z * γ⁻¹, hw⟩ : Z) = Subgroup.zpowers (⟨z, hz⟩ : Z) := by
    rw [IsCyclic.subgroup_eq_iff_card_eq, Nat.card_zpowers, Nat.card_zpowers,
      Subgroup.orderOf_mk, Subgroup.orderOf_mk, hord]
  have := congrArg (Subgroup.map Z.subtype) hZ
  rwa [MonoidHom.map_zpowers, MonoidHom.map_zpowers] at this

end Readings

section Scan

variable {Γ C : Type*} [Group Γ] [Finite Γ] [CommGroup C]

/-- **The scan finds the field part (D.24).** Let `ψ : Γ → C` be a map to an abelian group
(`Γ = A/S`, `C = A/A₁`), `Ḡ ≤ Γ`, and let the readings be `r p = γ_p g_p γ_p⁻¹` with `g_p ∈ Ḡ`.
If every element of `Ḡ` is `Ḡ`-conjugate to some `g_p` (Chebotarev), then the images of the
readings generate `ψ(Ḡ) = C_{e'}`. -/
theorem readings_field_part (ψ : Γ →* C) (Gbar : Subgroup Γ) {P : Type*} (r g γ : P → Γ)
    (hg : ∀ p, g p ∈ Gbar) (hr : ∀ p, r p = γ p * g p * (γ p)⁻¹)
    (hcheb : ∀ x ∈ Gbar, ∃ p, ∃ h ∈ Gbar, x = h * g p * h⁻¹) :
    Gbar.map ψ = Subgroup.closure (Set.range fun p => ψ (r p)) := by
  have hψr : ∀ p, ψ (r p) = ψ (g p) := fun p => by rw [hr, map_conj_eq_of_comm]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, h, -, rfl⟩ := hcheb x hx
    rw [map_conj_eq_of_comm, ← hψr]
    exact Subgroup.subset_closure ⟨p, rfl⟩
  · rw [Subgroup.closure_le]
    rintro _ ⟨p, rfl⟩
    show ψ (r p) ∈ Gbar.map ψ
    rw [hψr]
    exact Subgroup.mem_map_of_mem ψ (hg p)

/-- **The scan finds the linear part (D.24).** In the setting of `readings_field_part`, let
`ker ψ = Z` be a cyclic normal subgroup (`Z = ν(A₁)`). Then `Ḡ ∩ Z = C_m` is generated by the
readings with trivial field part. -/
theorem readings_linear_part (ψ : Γ →* C) (Z : Subgroup Γ) [Z.Normal] [IsCyclic Z]
    (hker : ψ.ker = Z) (Gbar : Subgroup Γ) {P : Type*} (r g γ : P → Γ)
    (hg : ∀ p, g p ∈ Gbar) (hr : ∀ p, r p = γ p * g p * (γ p)⁻¹)
    (hcheb : ∀ x ∈ Gbar, ∃ p, ∃ h ∈ Gbar, x = h * g p * h⁻¹) :
    Gbar ⊓ Z = ⨆ (p : P) (_ : ψ (r p) = 1), Subgroup.zpowers (r p) := by
  have hψr : ∀ p, ψ (r p) = ψ (g p) := fun p => by rw [hr, map_conj_eq_of_comm]
  have hrZ : ∀ p, ψ (r p) = 1 → r p ∈ Z := fun p h => by rw [← hker]; exact h
  have hgZ : ∀ p, ψ (r p) = 1 → g p ∈ Z := fun p h => by
    rw [← hker, MonoidHom.mem_ker, ← hψr]; exact h
  have hzp : ∀ p, ψ (r p) = 1 → Subgroup.zpowers (r p) = Subgroup.zpowers (g p) := fun p h => by
    rw [hr]; exact zpowers_conj_eq_of_isCyclic Z (hgZ p h) (γ p)
  apply le_antisymm
  · rintro x ⟨hxG, hxZ⟩
    obtain ⟨p, h, -, rfl⟩ := hcheb x hxG
    have h1 : ψ (r p) = 1 := by
      rw [hψr, ← map_conj_eq_of_comm ψ h]
      rw [← hker] at hxZ
      exact hxZ
    have hmem : h * g p * h⁻¹ ∈ Subgroup.zpowers (r p) := by
      rw [hzp p h1, ← zpowers_conj_eq_of_isCyclic Z (hgZ p h1) h]
      exact Subgroup.mem_zpowers _
    exact Subgroup.mem_iSup_of_mem p (Subgroup.mem_iSup_of_mem h1 hmem)
  · apply iSup_le
    intro p
    apply iSup_le
    intro h1
    rw [le_inf_iff, hzp p h1, Subgroup.zpowers_le, Subgroup.zpowers_le]
    exact ⟨hg p, hgZ p h1⟩

end Scan

section Outer

variable {A Γ C : Type*} [Group A] [Group Γ] [Group C]

/-- `G ∩ A₁ = ν⁻¹(C_m) ∩ A₁` with `C_m = ν(G) ∩ ν(A₁)`, when `G` contains the kernel `S` of `ν`
(D.25). -/
theorem inf_eq_comap_inf (ν : A →* Γ) (G A₁ : Subgroup A) (hS : ν.ker ≤ G) :
    G ⊓ A₁ = ((G.map ν) ⊓ (A₁.map ν)).comap ν ⊓ A₁ := by
  apply le_antisymm
  · rintro x ⟨hxG, hxA⟩
    exact ⟨⟨Subgroup.mem_map_of_mem ν hxG, Subgroup.mem_map_of_mem ν hxA⟩, hxA⟩
  · rintro x ⟨⟨hxG, -⟩, hxA⟩
    refine ⟨?_, hxA⟩
    have : x ∈ (G.map ν).comap ν := hxG
    rwa [Subgroup.comap_map_eq, sup_eq_left.2 hS] at this

/-- **Proposition 4.9, conclusion (D.25).** Let `ν : A → A/S` with `S ≤ G`, let `ψ : A → A/A₁` be
the field part with kernel `A₁`, and let `σ₀ ∈ G` be such that `ψ(σ₀)` generates `ψ(G) = C_{e'}`.
Then `G = ⟨ν⁻¹(C_m) ∩ A₁, σ₀⟩` with `C_m = ν(G) ∩ ν(A₁)`. -/
theorem outer_eq (ν : A →* Γ) (ψ : A →* C) (G A₁ : Subgroup A) (hS : ν.ker ≤ G)
    (hA₁ : ψ.ker = A₁) {σ₀ : A} (hσ₀ : σ₀ ∈ G) (hgen : ∀ g ∈ G, ∃ k : ℤ, ψ g = ψ σ₀ ^ k) :
    G = (((G.map ν) ⊓ (A₁.map ν)).comap ν ⊓ A₁) ⊔ Subgroup.zpowers σ₀ := by
  rw [← inf_eq_comap_inf ν G A₁ hS, ← hA₁]
  exact GaloisGroups.eq_inf_ker_sup_zpowers ψ G hσ₀ hgen

end Outer

end GaloisGroups.E2E.NumberTheory
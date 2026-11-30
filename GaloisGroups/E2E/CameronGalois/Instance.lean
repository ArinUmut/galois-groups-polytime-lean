import Mathlib
import GaloisGroups.E2E.Galois.Lemma25
import GaloisGroups.E2E.Galois.Separation
import GaloisGroups.E2E.CameronGalois.CertifyGalois

/-!
# The coordinate data of a polynomial (paper §3.3, inventory C.9, C.10)

Let `p ∈ F[X]` (in the paper `F = ℚ`, `p = f`) have its roots in `E` (in the paper `E = ℂ`) labelled
by `e : Fin n ≃ rootSet p E`, and let `S` be a structure of Proposition 3.3 for a graph `Γ` on the
labels with `G = Gal(p) ≤ Aut Γ`, so that `G ≤ S_m ≀ S_r` through `ι`. Put `L` the splitting field.

* `rhoOf`: `Gal(p) →* S_m ≀ S_r`, injective (`rhoOf_injective`), with
  `toPerm (rhoOf σ) = galPerm σ` (`toPerm_rhoOf`) and image `pull G` (`range_rhoOf`).
* `WL q`: the set of roots `{α_ω : ω ∈ W_q}` in `L`; `WL_smul`: `σ(W_q) = W_{ρ(σ) q}`.
* `thetaOf c₀ q = φ_{c₀}(W_q) = ∑_{ω ∈ W_q} ∑_{j=1}^{2n} c₀^j α_ω^j`; `thetaOf_smul`
  (`g(θ_{c,x}) = θ_{g(c,x)}`); `exists_c0`: some integer `1 ≤ c₀ ≤ 2n·C(rm, 2) + 1` makes the
  `θ_{c,x}` pairwise distinct.
* `etaOf c₀ c₁ c = φ_{c₁}({θ_{c,x}}_x)`; `etaOf_smul`; `exists_c1`: some
  `1 ≤ c₁ ≤ 2m·C(r, 2) + 1` makes the `η_c` distinct.
* `coordSetting`: the resulting `CoordSetting F L m r`, whose group is `pull G`
  (`coordSetting_G`), so that the Galois translations of `CertifyGalois` and `TopGalois` apply to it.
* `algebraMap_thetaOf`: the image of `θ_{c,x}` in `E` is computed from the labelled roots in `E`.
-/

namespace GaloisGroups

open Polynomial Finset Equiv

open scoped Pointwise

variable {F : Type*} [Field F] (p : F[X]) (E : Type*) [Field E] [Algebra F E]
  [Fact ((p.map (algebraMap F E)).Splits)] {n : ℕ} (e : Fin n ≃ p.rootSet E)
  {Γ : SimpleGraph (Fin n)} (S : ProductStructure Γ)
  (hinj : Function.Injective S.toPerm) (hle : galPermGroup p E e ≤ S.toPerm.range)

/-- `Gal(p) →* S_m ≀ S_r`: the action on the roots read through `ι`. -/
noncomputable def rhoOf : p.Gal →* Wr S.m S.r :=
  (S.liftHom hinj hle).comp ((galPerm p E e).codRestrict (galPermGroup p E e) fun σ => ⟨σ, rfl⟩)

theorem toPerm_rhoOf (σ : p.Gal) : S.toPerm (rhoOf p E e S hinj hle σ) = galPerm p E e σ :=
  S.toPerm_liftHom hinj hle _

theorem rhoOf_injective : Function.Injective (rhoOf p E e S hinj hle) := fun σ τ h => by
  apply galPerm_injective p E e
  rw [← toPerm_rhoOf p E e S hinj hle, ← toPerm_rhoOf p E e S hinj hle, h]

theorem range_rhoOf : (rhoOf p E e S hinj hle).range = S.pull (galPermGroup p E e) := by
  ext w
  constructor
  · rintro ⟨σ, rfl⟩
    change S.toPerm (rhoOf p E e S hinj hle σ) ∈ galPermGroup p E e
    rw [toPerm_rhoOf]
    exact ⟨σ, rfl⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ, hinj ?_⟩
    rw [toPerm_rhoOf]
    exact hσ

open Classical in
/-- `W_q` as a set of roots in the splitting field. -/
noncomputable def WL (q : Fin S.r × Fin S.m) : Finset p.SplittingField :=
  (S.Wf q).image (labelRoot p E e)

open Classical in
theorem WL_smul (σ : p.Gal) (q : Fin S.r × Fin S.m) :
    WL p E e S (Wr.blockAct (rhoOf p E e S hinj hle σ) q) = σ • WL p E e S q := by
  rw [WL, WL, ← ProductStructure.image_toPerm_Wf, Finset.image_image, Finset.smul_finset_def,
    Finset.image_image]
  refine Finset.image_congr fun i _ => ?_
  simp only [Function.comp_apply, toPerm_rhoOf]
  exact splittingFieldLabel_galPerm p E e σ i

theorem card_WL (q : Fin S.r × Fin S.m) : #(WL p E e S q) = #(S.Wf q) := by
  classical
  exact Finset.card_image_of_injective _ (labelRoot_injective p E e)

theorem WL_injective (hk : 1 ≤ S.k) (hm : S.k < S.m) : Function.Injective (WL p E e S) := by
  classical
  intro q q' h
  apply S.Wf_injective hk hm
  exact Finset.image_injective (labelRoot_injective p E e) h

open Classical in
/-- `θ_{c,x} = ∑_{ω ∈ W_{c,x}} ∑_{j=1}^{2n} c₀^j α_ω^j`. -/
noncomputable def thetaOf (c₀ : ℕ) (q : Fin S.r × Fin S.m) : p.SplittingField :=
  phi (2 * n) (c₀ : p.SplittingField) (WL p E e S q)

open Classical in
theorem thetaOf_smul (c₀ : ℕ) (σ : p.Gal) (q : Fin S.r × Fin S.m) :
    thetaOf p E e S c₀ (Wr.blockAct (rhoOf p E e S hinj hle σ) q) = σ (thetaOf p E e S c₀ q) := by
  rw [thetaOf, thetaOf, WL_smul p E e S hinj hle]
  exact (phi_smul (K := F) (L := p.SplittingField) σ _ _ _).symm

/-- **Choice of `c₀`** (§3.3, as in the proof of Lemma 2.5). -/
theorem exists_c0 [CharZero F] (hk : 1 ≤ S.k) (hm : S.k < S.m) (hr : 0 < S.r) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ c₀ ≤ 2 * n * (S.r * S.m).choose 2 + 1 ∧
      Function.Injective (thetaOf p E e S c₀) := by
  classical
  set q₀ : Fin S.r × Fin S.m := (⟨0, hr⟩, ⟨0, by omega⟩)
  have hcard : ∀ q, #(WL p E e S q) = #(WL p E e S q₀) := fun q => by
    rw [card_WL, card_WL, S.card_Wf_eq]
  have hle' : #(WL p E e S q₀) ≤ n := by
    rw [card_WL]
    exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])
  have := exists_separating_nat (L := p.SplittingField) (WL p E e S) (WL_injective p E e S hk hm)
    hcard (d := 2 * n) (by omega)
  simp only [Fintype.card_prod, Fintype.card_fin] at this
  exact this

open Classical in
/-- `Θ_c = {θ_{c,x}}_x`. -/
noncomputable def ThetaOf (c₀ : ℕ) (c : Fin S.r) : Finset p.SplittingField :=
  univ.image fun x => thetaOf p E e S c₀ (c, x)

open Classical in
theorem ThetaOf_smul (c₀ : ℕ) (σ : p.Gal) (c : Fin S.r) :
    ThetaOf p E e S c₀ ((rhoOf p E e S hinj hle σ).right c) = σ • ThetaOf p E e S c₀ c := by
  set w := rhoOf p E e S hinj hle σ
  ext a
  simp only [ThetaOf, Finset.mem_smul_finset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    refine ⟨thetaOf p E e S c₀ (c, (w.left (w.right c))⁻¹ y), ⟨_, rfl⟩, ?_⟩
    change σ (thetaOf p E e S c₀ _) = _
    rw [← thetaOf_smul p E e S hinj hle]
    simp [Wr.blockAct, w]
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    refine ⟨w.left (w.right c) x, ?_⟩
    change _ = σ (thetaOf p E e S c₀ (c, x))
    rw [← thetaOf_smul p E e S hinj hle]
    rfl

open Classical in
/-- `η_c = φ_{c₁}(Θ_c)`. -/
noncomputable def etaOf (c₀ c₁ : ℕ) (c : Fin S.r) : p.SplittingField :=
  phi (2 * S.m) (c₁ : p.SplittingField) (ThetaOf p E e S c₀ c)

open Classical in
theorem etaOf_smul (c₀ c₁ : ℕ) (σ : p.Gal) (c : Fin S.r) :
    etaOf p E e S c₀ c₁ ((rhoOf p E e S hinj hle σ).right c) = σ (etaOf p E e S c₀ c₁ c) := by
  rw [etaOf, etaOf, ThetaOf_smul p E e S hinj hle]
  exact (phi_smul (K := F) (L := p.SplittingField) σ _ _ _).symm

/-- **Choice of `c₁`**: the `η_c` are distinct. -/
theorem exists_c1 [CharZero F] {c₀ : ℕ} (hc₀ : Function.Injective (thetaOf p E e S c₀))
    (hm : 0 < S.m) :
    ∃ c₁ : ℕ, 1 ≤ c₁ ∧ c₁ ≤ 2 * S.m * S.r.choose 2 + 1 ∧
      Function.Injective (etaOf p E e S c₀ c₁) := by
  classical
  have hcard : ∀ c, #(ThetaOf p E e S c₀ c) = S.m := fun c => by
    rw [ThetaOf, Finset.card_image_of_injective _ fun x y h => (Prod.ext_iff.1 (hc₀ h)).2,
      card_univ, Fintype.card_fin]
  have hinjT : Function.Injective (ThetaOf p E e S c₀) := by
    intro c c' h
    have hmem : thetaOf p E e S c₀ (c, ⟨0, hm⟩) ∈ ThetaOf p E e S c₀ c' := by
      rw [← h]
      exact Finset.mem_image.2 ⟨_, mem_univ _, rfl⟩
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 hmem
    exact (congrArg Prod.fst (hc₀ hy)).symm
  have := exists_separating_nat (L := p.SplittingField) (ThetaOf p E e S c₀) hinjT hcard
    (d := 2 * S.m) le_rfl
  simp only [Fintype.card_fin] at this
  exact this

/-- **The coordinate data of `p`** (§3.3), for `c₀`, `c₁` making `θ` and `η` injective. -/
noncomputable def coordSetting {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf p E e S c₀))
    (hc₁ : Function.Injective (etaOf p E e S c₀ c₁)) :
    CoordSetting F p.SplittingField S.m S.r where
  ρ := rhoOf p E e S hinj hle
  ρ_inj := rhoOf_injective p E e S hinj hle
  θ := thetaOf p E e S c₀
  θ_inj := hc₀
  θ_eq := thetaOf_smul p E e S hinj hle c₀
  η := etaOf p E e S c₀ c₁
  η_inj := hc₁
  η_eq := etaOf_smul p E e S hinj hle c₀ c₁

theorem coordSetting_G {c₀ c₁ : ℕ} (hc₀ : Function.Injective (thetaOf p E e S c₀))
    (hc₁ : Function.Injective (etaOf p E e S c₀ c₁)) :
    (coordSetting p E e S hinj hle hc₀ hc₁).G = S.pull (galPermGroup p E e) :=
  range_rhoOf p E e S hinj hle

open Classical in
/-- The image of `θ_{c,x}` in `E` is `φ_{c₀}` of the labelled roots in `E`. -/
theorem algebraMap_thetaOf (c₀ : ℕ) (q : Fin S.r × Fin S.m) :
    algebraMap p.SplittingField E (thetaOf p E e S c₀ q) =
      phi (2 * n) (c₀ : E) ((S.Wf q).image fun i => (e i : E)) := by
  rw [thetaOf, map_phi, WL, Finset.image_image]
  congr 2
  funext i
  exact algebraMap_splittingFieldLabel p E e i

end GaloisGroups

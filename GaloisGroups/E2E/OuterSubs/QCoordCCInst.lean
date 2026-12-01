import GaloisGroups.E2E.OuterSubs.QCoordPolar
import GaloisGroups.E2E.NumberTheoryProg.P49Spec

/-!
# Family (Q): the coordinate package of the point set

* `complB_strong`: the completion test in strong form (distinctness and vector sum), the `hcp`
  input of `QF2.bf_spec_all`/`QCC.cc_spec`.
* `tr_conjSub`, `tr_relab`: transport of the Galois group along the change of labels.
* `exists_coordPack`: `QCC.cc_spec` instantiated for a group `G` with `tr ι G = Sp2dOmega d ε`,
  producing the coordinate equivalence `M` and the coordinates `cc` from a symplectic family of
  differences (the output of `QCoordBasis.gsBasis`).

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg

namespace QInst

open QBil QCoord QF2 QCC QCoordMap QPol

variable {n d : ℕ} {ε : ℤ} {G : Subgroup (Perm (Fin n))}
  {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))}

/-- **Transport of a group along the inverse change of labels.** -/
theorem tr_conjSub (σ : Perm (Fin n)) (H : Subgroup (Perm (Fin n))) :
    tr σ⁻¹ (conjSub σ H) = H := by
  ext x
  rw [mem_tr, mem_conjSub]
  have h2 : ((σ⁻¹ : Perm (Fin n)).symm).permCongr x = σ * x * σ⁻¹ := by
    ext y
    rfl
  rw [h2, show σ⁻¹ * (σ * x * σ⁻¹) * σ = x from by group]

/-- **The Galois group of the residue labels, in the complex coordinates.** -/
theorem tr_relab {f : ℤ[X]} {ℓ ℓ' : Labelling f}
    {ι : Fin f.natDegree ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι (GalLab f ℓ) = Sp2dOmega d ε) :
    tr ((relab ℓ ℓ')⁻¹.trans ι) (GalLab f ℓ') = Sp2dOmega d ε := by
  rw [galLab_eq_conjSub, ← tr_trans (relab ℓ ℓ')⁻¹ ι, tr_conjSub, hG]

/-- **The coordinate package** from a symplectic family of differences. -/
theorem exists_coordPack
    (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1) {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι G = Sp2dOmega d ε)
    (h3 : TupOK 3 G outT3) (h4 : TupOK 4 G outT4)
    (hcp : ∀ a b e f : Fin n, complB outT3 outT4 a b e f = true ↔
      (a ≠ b ∧ a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f ∧ e ≠ f ∧
        Rv (by omega : 1 ≤ d) hε ι f = Rv (by omega : 1 ≤ d) hε ι a +
          Rv (by omega : 1 ≤ d) hε ι b + Rv (by omega : 1 ≤ d) hε ι e))
    {b : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
    (hτ : ∀ i, τ (τ i) = i) (hτne : ∀ i, τ i ≠ i) (o : Fin n)
    (hsymp : ∀ i j : Fin (2 * d),
      pqB (QF2.bf (complB outT3 outT4) o) (b i) (b j) = if j = τ i then 1 else 0) :
    ∃ M : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2),
      (∀ x : Fin n, (fun i => pqB (QF2.bf (complB outT3 outT4) o) (x, o) (b (τ i))) =
        M (Rv (by omega : 1 ≤ d) hε ι x + Rv (by omega : 1 ≤ d) hε ι o)) ∧
      Function.Injective (fun x => (fun i =>
        pqB (QF2.bf (complB outT3 outT4) o) (x, o) (b (τ i)))) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨M, hM⟩ := cc_spec (R := fun x => Rv hd1 hε ι x) (c := cEps ε)
    (cp := complB outT3 outT4) (fun x y h => Rv_inj hd1 hε ι h)
    hcp
    (fun v => himg_complex hd1 hε ι v) rfl (by omega) hτ hτne o hsymp
  refine ⟨M, fun x => hM x, ?_⟩
  intro x y hxy
  have h1 : M (Rv hd1 hε ι x + Rv hd1 hε ι o) = M (Rv hd1 hε ι y + Rv hd1 hε ι o) := by
    rw [← hM x, ← hM y]
    exact hxy
  exact Rv_inj hd1 hε ι (add_right_cancel (M.injective h1))

end QInst

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.OuterSubs.QCoordCCInst
import GaloisGroups.E2E.OuterSubs.QCoordCompl

/-!
# Family (Q): the two coordinate packages, unconditionally

`QCC.cc_spec` instantiated on the complex side (`G = GalLab f ℓ`, `ι`) and on the residue side
(`G = GalLab f ℓ'`, `ιr = (relab ℓ ℓ')⁻¹.trans ι`), with the strong form of `complB` supplied by
`QCoordCompl.complB_strong`.

Input in both cases: a symplectic family of differences `b` with partner involution `τ`
(`hsymp`), i.e. the output of `QCoordBasis.gsBasis` once that lands.

Uncharged local work: none (proof layer).
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Core GaloisGroups.E2E.Geometry
open GaloisGroups.E2E.NumberTheoryProg

namespace QInst2

open QBil QCoord QF2 QCC QCoordMap QPol QInst

variable {n d : ℕ} {ε : ℤ} {G : Subgroup (Perm (Fin n))}
  {outT3 : List (List (Fin 3 ↪ Fin n))} {outT4 : List (List (Fin 4 ↪ Fin n))}

/-- **The complex coordinate package**, unconditionally in `complB`. -/
theorem exists_coordPackC
    (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1) {ι : Fin n ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι G = Sp2dOmega d ε)
    (h3 : TupOK 3 G outT3) (h4 : TupOK 4 G outT4)
    {b : Fin (2 * d) → Fin n × Fin n} {τ : Fin (2 * d) → Fin (2 * d)}
    (hτ : ∀ i, τ (τ i) = i) (hτne : ∀ i, τ i ≠ i) (o : Fin n)
    (hsymp : ∀ i j : Fin (2 * d),
      pqB (QF2.bf (complB outT3 outT4) o) (b i) (b j) = if j = τ i then 1 else 0) :
    ∃ M : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2),
      (∀ x : Fin n, (fun i => pqB (QF2.bf (complB outT3 outT4) o) (x, o) (b (τ i))) =
        M (Rv (by omega : 1 ≤ d) hε ι x + Rv (by omega : 1 ≤ d) hε ι o)) ∧
      Function.Injective (fun x => (fun i =>
        pqB (QF2.bf (complB outT3 outT4) o) (x, o) (b (τ i)))) :=
  QInst.exists_coordPack hd hε hG h3 h4
    (fun a b e f => complB_strong hd hε hG h3 h4 a b e f) hτ hτne o hsymp

/-- **The residue coordinate package.**  The residue group is `GalLab f ℓ'`, presented in the
complex coordinates by `ιr = (relab ℓ ℓ')⁻¹.trans ι`. -/
theorem exists_coordPackR {f : ℤ[X]} {ℓ ℓ' : Labelling f}
    (hd : 4 ≤ d) (hε : ε = 1 ∨ ε = -1)
    {ι : Fin f.natDegree ≃ OmegaEps (stdSympF2 d) d ε}
    (hG : tr ι (GalLab f ℓ) = Sp2dOmega d ε)
    {resT3 : List (List (Fin 3 ↪ Fin f.natDegree))}
    {resT4 : List (List (Fin 4 ↪ Fin f.natDegree))}
    (h3 : TupOK 3 (GalLab f ℓ') resT3) (h4 : TupOK 4 (GalLab f ℓ') resT4)
    {b : Fin (2 * d) → Fin f.natDegree × Fin f.natDegree}
    {τ : Fin (2 * d) → Fin (2 * d)}
    (hτ : ∀ i, τ (τ i) = i) (hτne : ∀ i, τ i ≠ i) (o : Fin f.natDegree)
    (hsymp : ∀ i j : Fin (2 * d),
      pqB (QF2.bf (complB resT3 resT4) o) (b i) (b j) = if j = τ i then 1 else 0) :
    ∃ MR : V2 d ≃ₗ[ZMod 2] (Fin (2 * d) → ZMod 2),
      (∀ x : Fin f.natDegree,
        (fun i => pqB (QF2.bf (complB resT3 resT4) o) (x, o) (b (τ i))) =
        MR (Rv (by omega : 1 ≤ d) hε ((relab ℓ ℓ')⁻¹.trans ι) x +
          Rv (by omega : 1 ≤ d) hε ((relab ℓ ℓ')⁻¹.trans ι) o)) ∧
      Function.Injective (fun x => (fun i =>
        pqB (QF2.bf (complB resT3 resT4) o) (x, o) (b (τ i)))) := by
  have hG' := tr_relab (ℓ := ℓ) (ℓ' := ℓ') (d := d) (ε := ε) hG
  exact QInst.exists_coordPack hd hε hG' h3 h4
    (fun a b e f => complB_strong hd hε hG' h3 h4 a b e f) hτ hτne o hsymp

end QInst2

end GaloisGroups.E2E.OuterSubs

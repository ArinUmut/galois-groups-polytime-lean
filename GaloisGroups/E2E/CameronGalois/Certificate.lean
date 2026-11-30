import Mathlib
import GaloisGroups.E2E.CameronGalois.LabelsH
import GaloisGroups.E2E.CameronGalois.CoordResolvents
import GaloisGroups.E2E.Galois.Interface

/-!
# The tests of Algorithm 3.7 on the coordinate polynomial (Lemma 3.5, inventory C.14)

Fix `f`, its labelled roots, a structure `S` with `G = Gal(f) ≤ Aut Γ`, and `c₀` making the
`θ_{c,x}` distinct. Let `H ∈ ℤ[X]` be the coordinate polynomial, `H = ∏_j (X - θ_{e(j)})` over `ℂ`,
with roots labelled by `j ↦ θ_{e(j)}` (`hLab`).

* `mem_galLab_H`: `π ∈ Gal(H)` iff some `w ∈ pull G` acts on `[r] × [m]` as `π` acts on the labels.
* `orbit_tuple_iff`: two tuples of roots of `H` lie in one `Gal(H)`-orbit iff some `w ∈ pull G` maps
  the corresponding tuples of points of `[r] × [m]` to each other; this is what the contract
  `ResolventTupleOrbitsSpec` decides for `H`.
* `condA_iff_orbits`: condition (a) of Lemma 3.5 for `pull G` as an orbit condition on `t`-tuples of
  roots of `H`, for any `t` with `A_m ≤ K ↔ K` `t`-transitive (`t = m - 2`, or `t = 6` for `m ≥ 8`
  under `SixTransitiveGiant`).
* `condB_iff_orbits`: condition (b) as an orbit condition on `5`-tuples of roots of `H`.
-/

namespace GaloisGroups

open Polynomial Equiv

variable {f : ℤ[X]} (ℓ : E2E.Labelling f) {Γ : SimpleGraph (Fin f.natDegree)}
  (S : ProductStructure Γ) (hinj : Function.Injective S.toPerm)
  (hle : galPermGroup (E2E.fQ f) ℂ ℓ ≤ S.toPerm.range)
  {c₀ : ℕ} (hc₀ : Function.Injective (thetaOf (E2E.fQ f) ℂ ℓ S c₀))

theorem exprVal_thetaFun (j : Fin (S.r * S.m)) :
    E2E.exprVal ℓ (thetaFun S c₀ j) = algebraMap (E2E.fQ f).SplittingField ℂ
      (thetaOf (E2E.fQ f) ℂ ℓ S c₀ (blockEnum S j)) :=
  exprVal_thetaExpr ℓ S c₀ _

include hc₀ in
theorem thetaVal_injective : Function.Injective fun j => E2E.exprVal ℓ (thetaFun S c₀ j) := by
  intro i j h
  simp only [exprVal_thetaFun] at h
  exact (blockEnum S).injective (hc₀ ((algebraMap _ ℂ).injective h))

variable {H : ℤ[X]}
  (hH : H.map (Int.castRingHom ℂ) = ∏ j, (X - C (E2E.exprVal ℓ (thetaFun S c₀ j))))

/-- The labelling of the roots of `H` by `j ↦ θ_{e(j)}`. -/
noncomputable def hLab : E2E.Labelling H := labelOfProd (thetaVal_injective ℓ S hc₀) hH

/-- The enumeration of `[r] × [m]` by the labels of `H`. -/
noncomputable def hEnum : Fin H.natDegree ≃ Fin S.r × Fin S.m :=
  (finCongr (natDegree_of_prod hH)).trans (blockEnum S)

include hH in
theorem map_fQ_H_L :
    (E2E.fQ H).map (algebraMap ℚ (E2E.fQ f).SplittingField) =
      ∏ p, (X - C (thetaOf (E2E.fQ f) ℂ ℓ S c₀ p)) := by
  apply Polynomial.map_injective (algebraMap (E2E.fQ f).SplittingField ℂ) (RingHom.injective _)
  rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq, map_fQ_of_prod hH, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, exprVal_thetaFun]
  exact Fintype.prod_equiv (blockEnum S) _ _ fun _ => rfl

include hinj hle in
/-- **`Gal(H)` is `pull G` acting on `[r] × [m]`.** -/
theorem mem_galLab_H (hsep : (E2E.fQ f).Separable) (hm : 0 < S.m) (π : Perm (Fin H.natDegree)) :
    π ∈ E2E.GalLab H (hLab ℓ S hc₀ hH) ↔
      ∃ w ∈ S.pull (galPermGroup (E2E.fQ f) ℂ ℓ),
        ∀ i, Wr.blockAct w (hEnum ℓ S hH i) = hEnum ℓ S hH (π i) := by
  haveI := isGalois_splittingField (E2E.fQ f) hsep
  obtain ⟨c₁, -, -, hc₁⟩ := exists_c1 (E2E.fQ f) ℂ ℓ S hc₀ hm
  set D := coordSetting (E2E.fQ f) ℂ ℓ S hinj hle hc₀ hc₁
  have h := D.mem_galPermGroup_h (E := ℂ) (E2E.fQ H) (map_fQ_H_L ℓ S hH) (hEnum ℓ S hH)
    (hLab ℓ S hc₀ hH) (fun i => by rw [hLab, labelOfProd_apply, exprVal_thetaFun]; rfl) π
  rw [coordSetting_G] at h
  exact h

theorem hEnum_symm_apply (p : Fin S.r × Fin S.m) : hEnum ℓ S hH ((hEnum ℓ S hH).symm p) = p :=
  Equiv.apply_symm_apply _ p

include hinj hle in
/-- **Orbits of `Gal(H)` on tuples of roots** are orbits of `pull G` on tuples of points. -/
theorem orbit_tuple_iff (hsep : (E2E.fQ f).Separable) (hm : 0 < S.m) {t : ℕ}
    (x y : Fin t ↪ Fin H.natDegree) :
    (∃ π ∈ E2E.GalLab H (hLab ℓ S hc₀ hH), x.trans π.toEmbedding = y) ↔
      ∃ w ∈ S.pull (galPermGroup (E2E.fQ f) ℂ ℓ),
        ∀ i, Wr.blockAct w (hEnum ℓ S hH (x i)) = hEnum ℓ S hH (y i) := by
  constructor
  · rintro ⟨π, hπ, hxy⟩
    obtain ⟨w, hw, hwπ⟩ := (mem_galLab_H ℓ S hinj hle hc₀ hH hsep hm π).1 hπ
    refine ⟨w, hw, fun i => ?_⟩
    rw [hwπ, ← hxy]
    rfl
  · rintro ⟨w, hw, h⟩
    set π : Perm (Fin H.natDegree) :=
      (hEnum ℓ S hH).trans ((Wr.blockHom S.m S.r w).trans (hEnum ℓ S hH).symm)
    refine ⟨π, (mem_galLab_H ℓ S hinj hle hc₀ hH hsep hm π).2 ⟨w, hw, fun i => ?_⟩, ?_⟩
    · simp [π, Wr.blockHom_apply]
    · ext i
      simp [π, Wr.blockHom_apply, h i]

/-- The tuple of roots of `H` at the points `(c, x_i)`. -/
noncomputable def blockTuple (c : Fin S.r) {t : ℕ} (x : Fin t ↪ Fin S.m) :
    Fin t ↪ Fin H.natDegree :=
  x.trans ⟨fun z => (hEnum ℓ S hH).symm (c, z), fun a b h => by
    simpa using congrArg Prod.snd ((hEnum ℓ S hH).symm.injective h)⟩

theorem hEnum_blockTuple (c : Fin S.r) {t : ℕ} (x : Fin t ↪ Fin S.m) (i : Fin t) :
    hEnum ℓ S hH (blockTuple ℓ S hH c x i) = (c, x i) :=
  Equiv.apply_symm_apply _ _

include hinj hle in
/-- **Condition (a) of Lemma 3.5 as an orbit condition** on `t`-tuples of roots of `H`. -/
theorem condA_iff_orbits (hsep : (E2E.fQ f).Separable) (hm : 0 < S.m) {t : ℕ}
    (hAt : ∀ K : Subgroup (Perm (Fin S.m)), alternatingGroup (Fin S.m) ≤ K ↔ TupleTrans K t) :
    CondA (S.pull (galPermGroup (E2E.fQ f) ℂ ℓ)) ↔
      ∀ (c : Fin S.r) (x y : Fin t ↪ Fin S.m), ∃ π ∈ E2E.GalLab H (hLab ℓ S hc₀ hH),
        (blockTuple ℓ S hH c x).trans π.toEmbedding = blockTuple ℓ S hH c y := by
  rw [Wr.condA_iff_projC]
  refine forall_congr' fun c => ?_
  rw [hAt]
  refine forall_congr' fun x => forall_congr' fun y => ?_
  rw [Wr.projC_tupleTrans_iff, orbit_tuple_iff ℓ S hinj hle hc₀ hH hsep hm]
  simp only [hEnum_blockTuple]

/-- The `5`-tuple of roots of `H` at the points `(c', y), (c, x_1), …, (c, x_4)`. -/
noncomputable def tuple5 {c c' : Fin S.r} (hcc' : c ≠ c') (x : Fin 4 ↪ Fin S.m) (y : Fin S.m) :
    Fin 5 ↪ Fin H.natDegree :=
  ⟨Fin.cons ((hEnum ℓ S hH).symm (c', y)) fun i => (hEnum ℓ S hH).symm (c, x i), by
    rw [Fin.cons_injective_iff]
    refine ⟨fun ⟨i, hi⟩ => hcc' ?_, fun i j h => x.injective ?_⟩
    · exact congrArg Prod.fst ((hEnum ℓ S hH).symm.injective hi)
    · exact congrArg Prod.snd ((hEnum ℓ S hH).symm.injective h)⟩

include hinj hle in
/-- **Condition (b) of Lemma 3.5 as an orbit condition** on `5`-tuples of roots of `H`. -/
theorem condB_iff_orbits (hsep : (E2E.fQ f).Separable) (hm : 0 < S.m) :
    CondB (S.pull (galPermGroup (E2E.fQ f) ℂ ℓ)) ↔
      ∀ (c c' : Fin S.r) (hcc' : c ≠ c') (x : Fin 4 ↪ Fin S.m) (y y' : Fin S.m),
        ∃ π ∈ E2E.GalLab H (hLab ℓ S hc₀ hH),
          (tuple5 ℓ S hH hcc' x y).trans π.toEmbedding = tuple5 ℓ S hH hcc' x y' := by
  rw [Wr.condB_iff_points]
  refine forall_congr' fun c => forall_congr' fun c' => forall_congr' fun hcc' =>
    forall_congr' fun x => forall_congr' fun y => forall_congr' fun y' => ?_
  rw [orbit_tuple_iff ℓ S hinj hle hc₀ hH hsep hm]
  refine exists_congr fun w => and_congr Iff.rfl ?_
  constructor
  · rintro ⟨h1, h2⟩ i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [tuple5] using h2
    · simpa [tuple5] using h1 i
  · intro h
    exact ⟨fun i => by simpa [tuple5] using h i.succ, by simpa [tuple5] using h 0⟩

end GaloisGroups
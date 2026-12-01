import GaloisGroups.E2E.OuterSubs.CoordComp
import GaloisGroups.E2E.OuterSubs.PDataGen

/-!
# The base-line table search across two coordinate spaces

The affine coordinatization has two base lines living in different types `Fin nr` and `Fin nc`
(the two projective closures). This module generalises `findTableIso` to a search for a map
`Fin nr → Fin nc`: it tries every pair `(g, h)` and builds `g^i ↦ h^i`, checked against the two
tables. The completeness proof mirrors `findTableIso_complete`.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.Geometry

/-- The map `g^i ↦ h^i` read off two multiplicative tables. -/
def tableMap2 {nr nc : ℕ} (mulR : Fin nr → Fin nr → Fin nr) (oneR : Fin nr)
    (mulC : Fin nc → Fin nc → Fin nc) (oneC : Fin nc) (g : Fin nr) (h : Fin nc)
    (zeroR : Fin nr) (zeroC : Fin nc) (x : Fin nr) : Fin nc :=
  if x = zeroR then zeroC
  else ((List.range nr).find? (fun i => tablePow mulR oneR g i = x)).map
    (fun i => tablePow mulC oneC h i) |>.getD zeroC

/-- A table isomorphism between two base lines. -/
def IsTableIso2 {nr nc : ℕ} (baseR : List (Fin nr)) (baseC : List (Fin nc))
    (addR mulR : Fin nr → Fin nr → Fin nr) (zeroR oneR : Fin nr)
    (addC mulC : Fin nc → Fin nc → Fin nc) (zeroC oneC : Fin nc)
    (φ : Fin nr → Fin nc) : Prop :=
  φ zeroR = zeroC ∧ φ oneR = oneC ∧
    ∀ x, x ∈ baseR → ∀ y, y ∈ baseR →
      ((φ x ∈ baseC ∧ (φ x = φ y → x = y)) ∧
        φ (addR x y) = addC (φ x) (φ y)) ∧
        φ (mulR x y) = mulC (φ x) (φ y)

/-- The check that `φ` is a table isomorphism between the two base lines. -/
def checkTableIso2 {nr nc : ℕ} (baseR : List (Fin nr)) (baseC : List (Fin nc))
    (addR mulR : Fin nr → Fin nr → Fin nr) (zeroR oneR : Fin nr)
    (addC mulC : Fin nc → Fin nc → Fin nc) (zeroC oneC : Fin nc)
    (φ : Fin nr → Fin nc) : Bool :=
  decide (φ zeroR = zeroC) && decide (φ oneR = oneC) &&
    baseR.all fun x => baseR.all fun y =>
      decide (φ x ∈ baseC) && decide (φ x = φ y → x = y) &&
        decide (φ (addR x y) = addC (φ x) (φ y)) &&
          decide (φ (mulR x y) = mulC (φ x) (φ y))

theorem checkTableIso2_iff {nr nc : ℕ} (baseR : List (Fin nr)) (baseC : List (Fin nc))
    (addR mulR : Fin nr → Fin nr → Fin nr) (zeroR oneR : Fin nr)
    (addC mulC : Fin nc → Fin nc → Fin nc) (zeroC oneC : Fin nc)
    (φ : Fin nr → Fin nc) :
    checkTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC φ = true ↔
      IsTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC φ := by
  simp only [checkTableIso2, IsTableIso2, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq, and_assoc]

/-- **The table-isomorphism search across two base lines.** -/
def findTableIso2 {nr nc : ℕ} (baseR : List (Fin nr)) (baseC : List (Fin nc))
    (addR mulR : Fin nr → Fin nr → Fin nr) (zeroR oneR : Fin nr)
    (addC mulC : Fin nc → Fin nc → Fin nc) (zeroC oneC : Fin nc) :
    Option (Fin nr → Fin nc) :=
  baseR.findSome? fun g =>
    baseC.findSome? fun h =>
      let φ := tableMap2 mulR oneR mulC oneC g h zeroR zeroC
      if checkTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC φ
      then some φ else none

/-! ### Completeness -/

/-- A table isomorphism sends powers to powers of the image. -/
theorem tablePow_psi2 {nr nc : ℕ} {baseR : List (Fin nr)}
    {mulR : Fin nr → Fin nr → Fin nr} {mulC : Fin nc → Fin nc → Fin nc}
    {oneR : Fin nr} {oneC : Fin nc} {g : Fin nr} {ψ : Fin nr → Fin nc}
    (hψ1 : ψ oneR = oneC)
    (hψmul : ∀ x, x ∈ baseR → ∀ y, y ∈ baseR → ψ (mulR x y) = mulC (ψ x) (ψ y))
    (hpow : ∀ i, tablePow mulR oneR g i ∈ baseR) (hg : g ∈ baseR) (i : ℕ) :
    ψ (tablePow mulR oneR g i) = tablePow mulC oneC (ψ g) i := by
  induction i with
  | zero => simpa [tablePow] using hψ1
  | succ i ih =>
    show ψ (mulR (tablePow mulR oneR g i) g) =
      mulC (tablePow mulC oneC (ψ g) i) (ψ g)
    rw [hψmul _ (hpow i) _ hg, ih]

/-- The map `g^i ↦ h^i` agrees with `ψ` when `h = ψ g` and `g` generates the base line. -/
theorem tableMap2_eq_of_gen {nr nc : ℕ} {baseR : List (Fin nr)}
    {mulR : Fin nr → Fin nr → Fin nr} {mulC : Fin nc → Fin nc → Fin nc}
    {oneR : Fin nr} {oneC : Fin nc} {g : Fin nr} {h : Fin nc} {ψ : Fin nr → Fin nc}
    {zeroR : Fin nr} {zeroC : Fin nc}
    (hgen : ∀ x, x ∈ baseR → x ≠ zeroR → ∃ i, i < nr ∧ tablePow mulR oneR g i = x)
    (hψ0 : ψ zeroR = zeroC) (hψ1 : ψ oneR = oneC)
    (hψmul : ∀ x, x ∈ baseR → ∀ y, y ∈ baseR → ψ (mulR x y) = mulC (ψ x) (ψ y))
    (hpow : ∀ i, tablePow mulR oneR g i ∈ baseR) (hg : g ∈ baseR) (hgh : h = ψ g)
    {x : Fin nr} (hx : x ∈ baseR) :
    tableMap2 mulR oneR mulC oneC g h zeroR zeroC x = ψ x := by
  by_cases hx0 : x = zeroR
  · simp [tableMap2, hx0, hψ0]
  · obtain ⟨i, hi, hgi⟩ := hgen x hx hx0
    have hsome : ((List.range nr).find? (fun i => tablePow mulR oneR g i = x)).isSome := by
      rw [List.find?_isSome]
      exact ⟨i, List.mem_range.2 hi, by simpa using hgi⟩
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hsome
    have hgj : tablePow mulR oneR g j = x := by simpa using List.find?_some hj
    have hpsi := tablePow_psi2 (mulC := mulC) (oneC := oneC) (ψ := ψ)
      hψ1 hψmul hpow hg j
    simp only [tableMap2, if_neg hx0, hj, Option.map_some, Option.getD_some]
    rw [hgh, ← hpsi, hgj]

/-- **Completeness of the two-line table-isomorphism search.** -/
theorem findTableIso2_complete {nr nc : ℕ} (baseR : List (Fin nr)) (baseC : List (Fin nc))
    (addR mulR : Fin nr → Fin nr → Fin nr) (zeroR oneR : Fin nr)
    (addC mulC : Fin nc → Fin nc → Fin nc) (zeroC oneC : Fin nc)
    (hzeroR : zeroR ∈ baseR) (honeR : oneR ∈ baseR)
    (haddR : ∀ x, x ∈ baseR → ∀ y, y ∈ baseR → addR x y ∈ baseR)
    (hmulR : ∀ x, x ∈ baseR → ∀ y, y ∈ baseR → mulR x y ∈ baseR)
    {ψ : Fin nr → Fin nc}
    (hψ0 : ψ zeroR = zeroC) (hψ1 : ψ oneR = oneC)
    (hψbase : ∀ x, x ∈ baseR → ψ x ∈ baseC)
    (hψadd : ∀ x, x ∈ baseR → ∀ y, y ∈ baseR → ψ (addR x y) = addC (ψ x) (ψ y))
    (hψmul : ∀ x, x ∈ baseR → ∀ y, y ∈ baseR → ψ (mulR x y) = mulC (ψ x) (ψ y))
    (hψinj : ∀ x, x ∈ baseR → ∀ y, y ∈ baseR → ψ x = ψ y → x = y)
    (hgen : ∃ g, g ∈ baseR ∧ ∀ x, x ∈ baseR → x ≠ zeroR →
      ∃ i, i < nr ∧ tablePow mulR oneR g i = x) :
    ∃ φ, findTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC = some φ ∧
      IsTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC φ := by
  classical
  obtain ⟨g, hg, hgen⟩ := hgen
  have hpow : ∀ i, tablePow mulR oneR g i ∈ baseR :=
    tablePow_mem honeR hg hmulR
  have hφeq : ∀ x, x ∈ baseR →
      tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC x = ψ x :=
    fun x hx => tableMap2_eq_of_gen hgen hψ0 hψ1 hψmul hpow hg rfl hx
  have hcheck : checkTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC
      (tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC) = true := by
    rw [checkTableIso2_iff]
    have hφ0 : tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC zeroR = zeroC := by
      rw [hφeq zeroR hzeroR, hψ0]
    have hφ1 : tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC oneR = oneC := by
      rw [hφeq oneR honeR, hψ1]
    refine ⟨hφ0, hφ1, ?_⟩
    intro x hx y hy
    have hφx : tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC x = ψ x := hφeq x hx
    have hφy : tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC y = ψ y := hφeq y hy
    have hadd : tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC (addR x y) = ψ (addR x y) :=
      hφeq _ (haddR x hx y hy)
    have hmul : tableMap2 mulR oneR mulC oneC g (ψ g) zeroR zeroC (mulR x y) = ψ (mulR x y) :=
      hφeq _ (hmulR x hx y hy)
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [hφx]; exact hψbase x hx
    · intro h; exact hψinj x hx y hy (by rw [← hφx, h, hφy])
    · rw [hadd, hψadd x hx y hy, hφx, hφy]
    · rw [hmul, hψmul x hx y hy, hφx, hφy]
  have hex : (findTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC).isSome := by
    unfold findTableIso2
    rw [List.findSome?_isSome_iff]
    refine ⟨g, hg, ?_⟩
    rw [List.findSome?_isSome_iff]
    refine ⟨ψ g, hψbase g hg, ?_⟩
    dsimp only
    rw [if_pos hcheck]
    exact Option.isSome_some
  obtain ⟨φ, hφ⟩ := Option.isSome_iff_exists.1 hex
  refine ⟨φ, hφ, ?_⟩
  unfold findTableIso2 at hφ
  rw [List.findSome?_eq_some_iff] at hφ
  obtain ⟨_, g', _, _, hg', -⟩ := hφ
  rw [List.findSome?_eq_some_iff] at hg'
  obtain ⟨_, h', _, _, hh', -⟩ := hg'
  by_cases hc : checkTableIso2 baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC
      (tableMap2 mulR oneR mulC oneC g' h' zeroR zeroC) = true
  · rw [if_pos hc] at hh'
    have : φ = tableMap2 mulR oneR mulC oneC g' h' zeroR zeroC :=
      (Option.some.inj hh').symm
    rw [this]
    exact (checkTableIso2_iff baseR baseC addR mulR zeroR oneR addC mulC zeroC oneC _).1 hc
  · rw [if_neg hc] at hh'
    simp at hh'

end GaloisGroups.E2E.OuterSubs

import GaloisGroups.E2E.Geometry.CompAff5

/-!
# Generator lists for family (L) (affine step 9)

* `transA`: `permA (opElemA i j a)`, `i ≠ j`, `a` in the base line (elementary transvections);
* `tlistA`: `permA (opTransA i a)` (translations by `a e_i`);
* `diagA`: `permA (opDiagA 0 a)`, `a ≠ 0`; `frobA`: `permA (opPowA charT)`.

The operations correspond to `elemTransv`, `Equiv.addRight (Pi.single i ·)`, `dgPerm`, and the
coordinatewise Frobenius (`opElemA_corr`, `opTransA_corr`, `opDiagA_corr`, `opPowA_corr`).
-/

namespace GaloisGroups.E2E.Geometry

open Equiv GaloisGroups GaloisGroups.E2E Projectivization

open scoped LinearAlgebra.Projectivization

variable {n : ℕ} [NeZero n] (Lb : Fin n → Fin n → Fin n → Bool) (bs : ℕ → Fin n) {k : ℕ}

/-- Label permutations of the elementary transvections of the affine coordinates. -/
def transA : List (Perm (Fin n)) :=
  (List.finRange (k + 2)).flatMap fun i => (List.finRange (k + 2)).flatMap fun j =>
    if i = j then [] else
      (baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).map fun a => permA Lb bs (opElemA Lb bs i j a)

/-- Label permutations of the translations. -/
def tlistA : List (Perm (Fin n)) :=
  (List.finRange (k + 2)).flatMap fun i =>
    (baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).map fun a => permA Lb bs (opTransA Lb bs i a)

/-- Label permutations of the diagonal maps. -/
def diagA : List (Perm (Fin n)) :=
  ((baseList (LHatB Lb (affO bs)) (affFrame Lb bs k)).filter fun a =>
      decide (a ≠ zeroP (affFrame Lb bs k))).map fun a => permA Lb bs (opDiagA Lb bs (0 : Fin (k + 2)) a)

/-- The label permutation of the coordinatewise Frobenius. -/
def frobA : List (Perm (Fin n)) :=
  [permA Lb bs (opPowA Lb bs (k := k) (charT (LHatB Lb (affO bs)) (affFrame Lb bs k)))]

/-- The generators of the group `S` in family (L). -/
def gensSA : List (Perm (Fin n)) := transA Lb bs (k := k) ++ tlistA Lb bs (k := k)

/-- The generators of the group `A` in family (L). -/
def gensAA : List (Perm (Fin n)) := gensSA Lb bs (k := k) ++ diagA Lb bs (k := k) ++ frobA Lb bs (k := k)

variable {Lb} {bs}

section Model

variable {K : Type} [Field K] [Finite K] {σ : Fin (hatN Lb (affO bs)) → K}
  {ιp : Fin (hatN Lb (affO bs)) ≃ ℙ K (Fin (k + 3) → K)}

theorem baseA_update (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp)
    {v : Fin (k + 2) → Fin (hatN Lb (affO bs))}
    (hv : ∀ j, OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (v j)) (i : Fin (k + 2))
    {b : Fin (hatN Lb (affO bs))} (hb : OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e b)
    (j : Fin (k + 2)) :
    OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (Function.update v i b j) := by
  by_cases h : j = i
  · subst h; rw [Function.update_self]; exact hb
  · rw [Function.update_of_ne h]; exact hv j

theorem opElemA_corr (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) {i j : Fin (k + 2)}
    (hij : i ≠ j) {a : Fin (hatN Lb (affO bs))}
    (ha : OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e a) (x : Fin n) :
    (∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (opElemA Lb bs i j a (acoord Lb bs x) j')) ∧
      sva σ (opElemA Lb bs i j a (acoord Lb bs x)) =
        elemTransv K (k + 2) hij (σ a) (sva σ (acoord Lb bs x)) := by
  have hv : ∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (acoord Lb bs x j') :=
    fun j' => D.base _ _
  have h1 := (D.closed a _ ha (hv j)).2
  have h2 := D.closed _ _ (hv i) (D.closed a _ ha (hv j)).2
  refine ⟨fun j' => baseA_update D hv i h2.1 j', ?_⟩
  funext k'
  rw [elemTransv_apply_coord]
  by_cases h : k' = i
  · subst h
    simp only [sva, opElemA, Function.update_self, if_true]
    rw [D.add _ _ (hv _) h1, D.mul _ _ ha (hv j)]
  · simp [sva, opElemA, Function.update_of_ne h, h]

theorem opTransA_corr (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) (i : Fin (k + 2))
    {a : Fin (hatN Lb (affO bs))} (ha : OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e a)
    (x : Fin n) :
    (∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (opTransA Lb bs i a (acoord Lb bs x) j')) ∧
      sva σ (opTransA Lb bs i a (acoord Lb bs x)) =
        Equiv.addRight (Pi.single i (σ a) : Fin (k + 2) → K) (sva σ (acoord Lb bs x)) := by
  have hv : ∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (acoord Lb bs x j') :=
    fun j' => D.base _ _
  have h1 := (D.closed _ _ (hv i) ha).1
  refine ⟨fun j' => baseA_update D hv i h1 j', ?_⟩
  funext k'
  by_cases h : k' = i
  · subst h
    simp only [sva, opTransA, Function.update_self, Equiv.coe_addRight, Pi.add_apply,
      Pi.single_eq_same]
    rw [D.add _ _ (hv _) ha]
  · simp [sva, opTransA, Function.update_of_ne h, h, Pi.single_apply]

theorem opDiagA_corr (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) (i : Fin (k + 2))
    {a : Fin (hatN Lb (affO bs))} (ha : OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e a)
    (ha0 : σ a ≠ 0) (x : Fin n) :
    (∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (opDiagA Lb bs i a (acoord Lb bs x) j')) ∧
      sva σ (opDiagA Lb bs i a (acoord Lb bs x)) =
        dgPerm i (Units.mk0 (σ a) ha0) (sva σ (acoord Lb bs x)) := by
  have hv : ∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (acoord Lb bs x j') :=
    fun j' => D.base _ _
  have h1 := (D.closed a _ ha (hv i)).2
  refine ⟨fun j' => baseA_update D hv i h1 j', ?_⟩
  funext k'
  show _ = dgLin i (Units.mk0 (σ a) ha0) (sva σ (acoord Lb bs x)) k'
  rw [dgLin_apply]
  by_cases h : k' = i
  · subst h
    simp only [sva, opDiagA, Function.update_self, if_true]
    rw [D.mul _ _ ha (hv _)]
    rfl
  · simp [sva, opDiagA, Function.update_of_ne h, h]

theorem opPowA_corr (D : PData (LHatB Lb (affO bs)) (affFrame Lb bs k) σ ιp) (m : ℕ) (x : Fin n) :
    (∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (opPowA (k := k) Lb bs m (acoord (k := k) Lb bs x) j')) ∧
      sva σ (opPowA (k := k) Lb bs m (acoord (k := k) Lb bs x)) = fun i => (sva σ (acoord (k := k) Lb bs x) i) ^ m := by
  have hv : ∀ j', OnBase (LR (LHatB Lb (affO bs))) (affFrame Lb bs k).e (acoord Lb bs x j') :=
    fun j' => D.base _ _
  exact ⟨fun j' => (powP_base D (hv j') m).1, funext fun i => (powP_base D (hv i) m).2⟩

end Model

end GaloisGroups.E2E.Geometry

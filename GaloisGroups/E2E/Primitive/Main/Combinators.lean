import Mathlib
import GaloisGroups.E2E.Primitive.LiteratureExt
import GaloisGroups.E2E.Primitive.Spec
import GaloisGroups.E2E.Main.Prep
import GaloisGroups.E2E.Core.ContractsWP1
import GaloisGroups.E2E.Main.Paper
import GaloisGroups.E2E.Main.TheoremAProg
import GaloisGroups.E2E.Main.GiantRelProg
import GaloisGroups.E2E.NumberTheoryProg.P12Cost3

/-!
# Layer 3 combinators, contract composition, and Theorem A / Theorem 11 / Proposition 1.2 wrappers

Generic computable combinators and contract-level bridges for `GaloisGroups.E2E.Primitive`:

* **Branch combinators**: `orElseBranch`, `firstBranchP`, `branchWithFallbackP`, and `primToBranchP`,
  together with exact `.run`, soundness, union-of-domains completeness, and polynomial/quasipolynomial
  cost composition lemmas.
* **Uniform branch contracts**: `IsBranchClausesOn`, `IsBranchQRHFreeOn`, and `IsBranchPolyOn`, with
  liftings from all `Spec.lean` branch contracts (`IsHSBranchAlg`, `IsSDBranchAlg`, `IsTWBranchAlg`,
  `IsHCBranchAlg`, `IsCDBranchAlg`, `IsPABranchAlg`, `IsHABranchQRHFreeAlg`, `IsASBranchQRHFreeAlg`,
  `IsHABranchAlg`, `IsASBranchAlg`) and closure under `orElseBranch`, `firstBranchP`, and
  `branchWithFallbackP`.
* **Generic main wrappers**: `mkPrimitiveCoreProg` and `mkPrimitiveMainProg` wrapping `prepP`,
  `Core.primTest`, `groupOrderP`, and conjugation transport, together with generic bridges to
  `PrimitiveTheoremAClauses`, `IsPrimitiveMainTheoremA`, `TheoremAFor`, `Theorem11Costs`,
  `IsTheorem11Alg`, `Prop12Clauses`, and `Prop12`.
-/

set_option autoImplicit false

namespace GaloisGroups.E2E.Primitive.Main

open Polynomial Equiv MulAction GaloisGroups GaloisGroups.E2E

/-! ### 1. Computable branch combinators -/

/-- Run `b₁ f a`; if it returns `some gs`, return `some gs`, otherwise run `b₂ f a`.

Uncharged local steps: matching on the `Option` output of `b₁`. -/
def orElseBranch (b₁ b₂ : BranchProg) : BranchProg := fun f a => do
  let r ← b₁ f a
  match r with
  | some gs => pure (some gs)
  | none => b₂ f a

/-- Run branches in `bs` sequentially, returning the first `some gs` or `none` if all fail.

Uncharged local steps: list pattern match and `Option` matches of `orElseBranch`. -/
def firstBranchP : List BranchProg → BranchProg
  | [] => fun _ _ => pure none
  | b :: bs => orElseBranch b (firstBranchP bs)

/-- Run branch `b f a`; if it returns `some gs`, return `gs`, otherwise run `fallback f a`.

Uncharged local steps: matching on the `Option` output of `b`. -/
def branchWithFallbackP (b : BranchProg) (fallback : PrimProg) : PrimProg := fun f a => do
  let r ← b f a
  match r with
  | some gs => pure gs
  | none => fallback f a

/-- Lift a `PrimProg` to a `BranchProg` that always returns `some`. -/
def primToBranchP (p : PrimProg) : BranchProg := fun f a => do
  let gs ← p f a
  pure (some gs)

/-- Computable `mkPrimitiveCoreProg` running `Core.primTest`, `prim`, and `groupOrderP` on
prepared inputs `(g, a)`.

Uncharged local steps: branching on the Boolean primitivity flag. -/
def mkPrimitiveCoreProg (prim : PrimProg) (g : ℤ[X]) (a : List (ℚ × ℚ)) :
    GProg (CoreOut g.natDegree) := do
  let p ← Core.primTest g
  if p then
    let gens ← prim g a
    let k ← groupOrderP g.natDegree gens
    pure (true, gens, k)
  else
    pure (false, [], 0)

/-- Generic `TheoremAProg` wrapper around an arbitrary primitive group program `prim : PrimProg`,
using `prepP`, `Core.primTest`, `groupOrderP`, and conjugation transport along `finCongr`.

Uncharged local steps: degree comparison and relabelling the generators along `finCongr`, together
with those of `prepP`, `Core.primTest`, `prim`, and `groupOrderP`. -/
def mkPrimitiveMainProg (prim : PrimProg) : TheoremAProg := fun f => do
  let r ← prepP f
  if hdeg : r.1.natDegree = f.natDegree then do
    let c ← mkPrimitiveCoreProg prim r.1 r.2.1
    pure ⟨r.2.2, c.1, c.2.1.map (permCongr (finCongr hdeg)), c.2.2⟩
  else
    pure ⟨r.2.2, false, [], 0⟩

/-! ### 2. Combinator semantics and cost lemmas -/

section CombinatorLemmas

variable {O : GOracle}

@[simp] theorem run_orElseBranch_of_some {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {gs : List (Perm (Fin f.natDegree))} (h : (b₁ f a).run O = some gs) :
    (orElseBranch b₁ b₂ f a).run O = some gs := by
  simp only [orElseBranch, Prog.run_bind, h, Prog.run_pure']

@[simp] theorem run_orElseBranch_of_none {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (h : (b₁ f a).run O = none) :
    (orElseBranch b₁ b₂ f a).run O = (b₂ f a).run O := by
  simp only [orElseBranch, Prog.run_bind, h]

theorem orElseBranch_sound_pred {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {Q : List (Perm (Fin f.natDegree)) → Prop}
    (h₁ : ∀ gs, (b₁ f a).run O = some gs → Q gs)
    (h₂ : ∀ gs, (b₂ f a).run O = some gs → Q gs) :
    ∀ gs, (orElseBranch b₁ b₂ f a).run O = some gs → Q gs := by
  intro gs hrun
  cases hr : (b₁ f a).run O with
  | some gs₁ =>
    rw [run_orElseBranch_of_some hr] at hrun
    cases hrun
    exact h₁ gs hr
  | none =>
    rw [run_orElseBranch_of_none hr] at hrun
    exact h₂ gs hrun

theorem orElseBranch_sound {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (h₁ : ∀ gs, (b₁ f a).run O = some gs → genGroup gs = GalLab f ℓ)
    (h₂ : ∀ gs, (b₂ f a).run O = some gs → genGroup gs = GalLab f ℓ) :
    ∀ gs, (orElseBranch b₁ b₂ f a).run O = some gs → genGroup gs = GalLab f ℓ :=
  orElseBranch_sound_pred h₁ h₂

theorem orElseBranch_complete {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (h : (∃ gs, (b₁ f a).run O = some gs) ∨ (∃ gs, (b₂ f a).run O = some gs)) :
    ∃ gs, (orElseBranch b₁ b₂ f a).run O = some gs := by
  rcases h with ⟨gs, hgs⟩ | ⟨gs, hgs⟩
  · exact ⟨gs, run_orElseBranch_of_some hgs⟩
  · cases hr : (b₁ f a).run O with
    | some gs₁ => exact ⟨gs₁, run_orElseBranch_of_some hr⟩
    | none =>
      refine ⟨gs, ?_⟩
      rw [run_orElseBranch_of_none hr]
      exact hgs

theorem orElseBranch_complete_union {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {P₁ P₂ : Prop}
    (h₁ : P₁ → ∃ gs, (b₁ f a).run O = some gs)
    (h₂ : P₂ → ∃ gs, (b₂ f a).run O = some gs)
    (hP : P₁ ∨ P₂) :
    ∃ gs, (orElseBranch b₁ b₂ f a).run O = some gs :=
  orElseBranch_complete (hP.elim (fun p => Or.inl (h₁ p)) (fun p => Or.inr (h₂ p)))

theorem cost_orElseBranch_of_some {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {gs : List (Perm (Fin f.natDegree))} (h : (b₁ f a).run O = some gs) :
    (orElseBranch b₁ b₂ f a).cost O = (b₁ f a).cost O := by
  simp only [orElseBranch, Prog.cost_bind, h, Prog.cost_pure', add_zero]

theorem cost_orElseBranch_of_none {b₁ b₂ : BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (h : (b₁ f a).run O = none) :
    (orElseBranch b₁ b₂ f a).cost O = (b₁ f a).cost O + (b₂ f a).cost O := by
  simp only [orElseBranch, Prog.cost_bind, h]

theorem orElseBranch_cost_le (b₁ b₂ : BranchProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (orElseBranch b₁ b₂ f a).cost O ≤ (b₁ f a).cost O + (b₂ f a).cost O := by
  cases hr : (b₁ f a).run O with
  | some gs =>
    rw [cost_orElseBranch_of_some hr]
    exact Nat.le_add_right _ _
  | none =>
    rw [cost_orElseBranch_of_none hr]

theorem orElseBranch_cost {b₁ b₂ : BranchProg} {K₁ K₂ : ℕ}
    (h₁ : ∀ f a, (b₁ f a).cost O ≤ K₁ * (inSize f a + 2) ^ K₁)
    (h₂ : ∀ f a, (b₂ f a).cost O ≤ K₂ * (inSize f a + 2) ^ K₂) :
    ∀ f a, (orElseBranch b₁ b₂ f a).cost O ≤ (K₁ + K₂) * (inSize f a + 2) ^ (K₁ + K₂) := by
  intro f a
  exact (orElseBranch_cost_le b₁ b₂ f a).trans
    ((Nat.add_le_add (h₁ f a) (h₂ f a)).trans (poly_add_le (inSize f a) K₁ K₂ K₁ K₂))

theorem orElseBranch_cost_poly {b₁ b₂ : BranchProg}
    (h₁ : ∃ K₁ : ℕ, ∀ f a, (b₁ f a).cost O ≤ K₁ * (inSize f a + 2) ^ K₁)
    (h₂ : ∃ K₂ : ℕ, ∀ f a, (b₂ f a).cost O ≤ K₂ * (inSize f a + 2) ^ K₂) :
    ∃ K : ℕ, ∀ f a, (orElseBranch b₁ b₂ f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := h₁
  obtain ⟨K₂, hK₂⟩ := h₂
  exact ⟨K₁ + K₂, orElseBranch_cost hK₁ hK₂⟩

@[simp] theorem run_firstBranchP_nil (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (firstBranchP [] f a).run O = none := rfl

@[simp] theorem cost_firstBranchP_nil (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (firstBranchP [] f a).cost O = 0 := rfl

theorem firstBranchP_cons (b : BranchProg) (bs : List BranchProg) :
    firstBranchP (b :: bs) = orElseBranch b (firstBranchP bs) := rfl

theorem firstBranchP_sound_mem {bs : List BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {gs : List (Perm (Fin f.natDegree))} (hrun : (firstBranchP bs f a).run O = some gs) :
    ∃ b ∈ bs, (b f a).run O = some gs := by
  induction bs with
  | nil => simp at hrun
  | cons b bs ih =>
    rw [firstBranchP_cons] at hrun
    cases hr : (b f a).run O with
    | some gs₁ =>
      rw [run_orElseBranch_of_some hr] at hrun
      cases hrun
      exact ⟨b, List.mem_cons_self, hr⟩
    | none =>
      rw [run_orElseBranch_of_none hr] at hrun
      obtain ⟨b', hb', hrun'⟩ := ih hrun
      exact ⟨b', List.mem_cons_of_mem b hb', hrun'⟩

theorem firstBranchP_sound {bs : List BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    {ℓ : Labelling f}
    (h : ∀ b ∈ bs, ∀ gs, (b f a).run O = some gs → genGroup gs = GalLab f ℓ) :
    ∀ gs, (firstBranchP bs f a).run O = some gs → genGroup gs = GalLab f ℓ := by
  intro gs hrun
  obtain ⟨b, hb, hrunb⟩ := firstBranchP_sound_mem hrun
  exact h b hb gs hrunb

theorem firstBranchP_complete {bs : List BranchProg} {f : ℤ[X]} {a : List (ℚ × ℚ)}
    (h : ∃ b ∈ bs, ∃ gs, (b f a).run O = some gs) :
    ∃ gs, (firstBranchP bs f a).run O = some gs := by
  induction bs with
  | nil =>
    obtain ⟨_, hb, _⟩ := h
    simp at hb
  | cons b bs ih =>
    rw [firstBranchP_cons]
    obtain ⟨b', hb', gs, hgs⟩ := h
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact orElseBranch_complete (Or.inl ⟨gs, hgs⟩)
    · exact orElseBranch_complete (Or.inr (ih ⟨b', hb', gs, hgs⟩))

theorem firstBranchP_cost_le_sum (bs : List BranchProg) (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (firstBranchP bs f a).cost O ≤ (bs.map (fun b => (b f a).cost O)).sum := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [firstBranchP_cons, List.map_cons, List.sum_cons]
    exact (orElseBranch_cost_le b (firstBranchP bs) f a).trans (Nat.add_le_add_left ih _)

theorem firstBranchP_cost {bs : List BranchProg}
    (h : ∀ b ∈ bs, ∃ K : ℕ, ∀ f a, (b f a).cost O ≤ K * (inSize f a + 2) ^ K) :
    ∃ K : ℕ, ∀ f a, (firstBranchP bs f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  induction bs with
  | nil => exact ⟨0, fun f a => by simp⟩
  | cons b bs ih =>
    rw [firstBranchP_cons]
    exact orElseBranch_cost_poly
      (h b List.mem_cons_self)
      (ih fun b' hb' => h b' (List.mem_cons_of_mem b hb'))

@[simp] theorem run_branchWithFallbackP_of_some {b : BranchProg} {fallback : PrimProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {gs : List (Perm (Fin f.natDegree))}
    (h : (b f a).run O = some gs) :
    (branchWithFallbackP b fallback f a).run O = gs := by
  simp only [branchWithFallbackP, Prog.run_bind, h, Prog.run_pure']

@[simp] theorem run_branchWithFallbackP_of_none {b : BranchProg} {fallback : PrimProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} (h : (b f a).run O = none) :
    (branchWithFallbackP b fallback f a).run O = (fallback f a).run O := by
  simp only [branchWithFallbackP, Prog.run_bind, h]

theorem branchWithFallbackP_sound {b : BranchProg} {fallback : PrimProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f}
    (hb : ∀ gs, (b f a).run O = some gs → genGroup gs = GalLab f ℓ)
    (hf : genGroup ((fallback f a).run O) = GalLab f ℓ) :
    genGroup ((branchWithFallbackP b fallback f a).run O) = GalLab f ℓ := by
  cases hr : (b f a).run O with
  | some gs =>
    rw [run_branchWithFallbackP_of_some hr]
    exact hb gs hr
  | none =>
    rw [run_branchWithFallbackP_of_none hr]
    exact hf

theorem branchWithFallbackP_complete {b : BranchProg} {fallback : PrimProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling f} {P₁ P₂ : Prop}
    (hbSound : ∀ gs, (b f a).run O = some gs → genGroup gs = GalLab f ℓ)
    (hbComp : P₁ → ∃ gs, (b f a).run O = some gs)
    (hfSound : P₂ → genGroup ((fallback f a).run O) = GalLab f ℓ)
    (hP : P₁ ∨ P₂) :
    genGroup ((branchWithFallbackP b fallback f a).run O) = GalLab f ℓ := by
  rcases hP with p₁ | p₂
  · obtain ⟨gs, hgs⟩ := hbComp p₁
    rw [run_branchWithFallbackP_of_some hgs]
    exact hbSound gs hgs
  · exact branchWithFallbackP_sound hbSound (hfSound p₂)

theorem cost_branchWithFallbackP_of_some {b : BranchProg} {fallback : PrimProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} {gs : List (Perm (Fin f.natDegree))}
    (h : (b f a).run O = some gs) :
    (branchWithFallbackP b fallback f a).cost O = (b f a).cost O := by
  simp only [branchWithFallbackP, Prog.cost_bind, h, Prog.cost_pure', add_zero]

theorem cost_branchWithFallbackP_of_none {b : BranchProg} {fallback : PrimProg}
    {f : ℤ[X]} {a : List (ℚ × ℚ)} (h : (b f a).run O = none) :
    (branchWithFallbackP b fallback f a).cost O = (b f a).cost O + (fallback f a).cost O := by
  simp only [branchWithFallbackP, Prog.cost_bind, h]

theorem branchWithFallbackP_cost_le (b : BranchProg) (fallback : PrimProg)
    (f : ℤ[X]) (a : List (ℚ × ℚ)) :
    (branchWithFallbackP b fallback f a).cost O ≤ (b f a).cost O + (fallback f a).cost O := by
  cases hr : (b f a).run O with
  | some gs =>
    rw [cost_branchWithFallbackP_of_some hr]
    exact Nat.le_add_right _ _
  | none =>
    rw [cost_branchWithFallbackP_of_none hr]

theorem branchWithFallbackP_cost {b : BranchProg} {fallback : PrimProg} {K₁ K₂ : ℕ}
    (hb : ∀ f a, (b f a).cost O ≤ K₁ * (inSize f a + 2) ^ K₁)
    (hf : ∀ f a, (fallback f a).cost O ≤ K₂ * (inSize f a + 2) ^ K₂) :
    ∀ f a, (branchWithFallbackP b fallback f a).cost O ≤
      (K₁ + K₂) * (inSize f a + 2) ^ (K₁ + K₂) := by
  intro f a
  exact (branchWithFallbackP_cost_le b fallback f a).trans
    ((Nat.add_le_add (hb f a) (hf f a)).trans (poly_add_le (inSize f a) K₁ K₂ K₁ K₂))

theorem branchWithFallbackP_cost_poly {b : BranchProg} {fallback : PrimProg}
    (hb : ∃ K₁ : ℕ, ∀ f a, (b f a).cost O ≤ K₁ * (inSize f a + 2) ^ K₁)
    (hf : ∃ K₂ : ℕ, ∀ f a, (fallback f a).cost O ≤ K₂ * (inSize f a + 2) ^ K₂) :
    ∃ K : ℕ, ∀ f a, (branchWithFallbackP b fallback f a).cost O ≤ K * (inSize f a + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := hb
  obtain ⟨K₂, hK₂⟩ := hf
  exact ⟨K₁ + K₂, branchWithFallbackP_cost hK₁ hK₂⟩

theorem branchWithFallbackP_cost_quasipoly {b : BranchProg} {fallback : PrimProg} {K₁ K₂ : ℕ}
    (hb : ∀ f a, (b f a).cost O ≤ K₁ * (inSize f a + 2) ^ (K₁ * (Nat.log 2 f.natDegree + 1)))
    (hf : ∀ f a, (fallback f a).cost O ≤
      K₂ * (inSize f a + 2) ^ (K₂ * (Nat.log 2 f.natDegree + 1))) :
    ∀ f a, (branchWithFallbackP b fallback f a).cost O ≤
      (K₁ + K₂) * (inSize f a + 2) ^ ((K₁ + K₂) * (Nat.log 2 f.natDegree + 1)) := by
  intro f a
  have hsum := poly_add_le (inSize f a) K₁ K₂
    (K₁ * (Nat.log 2 f.natDegree + 1)) (K₂ * (Nat.log 2 f.natDegree + 1))
  rw [← Nat.add_mul] at hsum
  exact (branchWithFallbackP_cost_le b fallback f a).trans
    ((Nat.add_le_add (hb f a) (hf f a)).trans hsum)

end CombinatorLemmas

/-! ### 3. Contract-level composition and liftings -/

/-- Oracle-level clauses for a `BranchProg`: sound wherever `some` is returned, complete on `P`,
and polynomial cost under `AnsSizeBound O`. -/
def IsBranchClausesOn (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : BranchProg) : Prop :=
  ∀ O : GOracle, Level0Spec O →
    (∀ f a ℓ, GoodInput f a ℓ → IsPrimitiveGal f →
      (∀ gens, (prog f a).run O = some gens → genGroup gens = GalLab f ℓ) ∧
      (P f ℓ → ∃ gens, (prog f a).run O = some gens)) ∧
    (AnsSizeBound O → ∃ K : ℕ, ∀ f a, (prog f a).cost O ≤ K * (inSize f a + 2) ^ K)

/-- QRH-free branch contract on a primitive subfamily `P`. -/
def IsBranchQRHFreeOn (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : BranchProg) : Prop :=
  SymplecticTransvectionsGenerate → AutAlternating → Literature → PrimitiveLiterature →
    IsBranchClausesOn P prog

/-- QRH-conditional polynomial-time branch contract on a primitive subfamily `P`. -/
def IsBranchPolyOn (P : ∀ f : ℤ[X], Labelling f → Prop) (prog : ℕ → BranchProg) : Prop :=
  SymplecticTransvectionsGenerate → AutAlternating → Literature → PrimitiveLiterature →
    AnalyticLiterature →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ →
      ∃ c : ℕ, IsBranchClausesOn P (prog c)

section BranchContractComposition

theorem isBranchClausesOn_mono {P Q : ∀ f : ℤ[X], Labelling f → Prop}
    (hQP : ∀ f ℓ, Q f ℓ → P f ℓ) {prog : BranchProg} (h : IsBranchClausesOn P prog) :
    IsBranchClausesOn Q prog := by
  intro O hO
  refine ⟨fun f a ℓ hg hp => ?_, (h O hO).2⟩
  obtain ⟨hs, hc⟩ := (h O hO).1 f a ℓ hg hp
  exact ⟨hs, fun hq => hc (hQP f ℓ hq)⟩

theorem isBranchQRHFreeOn_mono {P Q : ∀ f : ℤ[X], Labelling f → Prop}
    (hQP : ∀ f ℓ, Q f ℓ → P f ℓ) {prog : BranchProg} (h : IsBranchQRHFreeOn P prog) :
    IsBranchQRHFreeOn Q prog :=
  fun hSG hAut hLit hPrimLit => isBranchClausesOn_mono hQP (h hSG hAut hLit hPrimLit)

theorem isBranchPolyOn_mono {P Q : ∀ f : ℤ[X], Labelling f → Prop}
    (hQP : ∀ f ℓ, Q f ℓ → P f ℓ) {prog : ℕ → BranchProg} (h : IsBranchPolyOn P prog) :
    IsBranchPolyOn Q prog := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, isBranchClausesOn_mono hQP hc⟩

theorem isBranchClausesOn_orElseBranch {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ b₂ : BranchProg} (h₁ : IsBranchClausesOn P₁ b₁) (h₂ : IsBranchClausesOn P₂ b₂) :
    IsBranchClausesOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (orElseBranch b₁ b₂) := by
  intro O hO
  refine ⟨fun f a ℓ hg hp => ?_, fun hA => ?_⟩
  · obtain ⟨hs₁, hc₁⟩ := (h₁ O hO).1 f a ℓ hg hp
    obtain ⟨hs₂, hc₂⟩ := (h₂ O hO).1 f a ℓ hg hp
    exact ⟨orElseBranch_sound hs₁ hs₂, orElseBranch_complete_union hc₁ hc₂⟩
  · exact orElseBranch_cost_poly ((h₁ O hO).2 hA) ((h₂ O hO).2 hA)

theorem isBranchQRHFreeOn_orElseBranch {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ b₂ : BranchProg} (h₁ : IsBranchQRHFreeOn P₁ b₁) (h₂ : IsBranchQRHFreeOn P₂ b₂) :
    IsBranchQRHFreeOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (orElseBranch b₁ b₂) :=
  fun hSG hAut hLit hPrimLit =>
    isBranchClausesOn_orElseBranch (h₁ hSG hAut hLit hPrimLit) (h₂ hSG hAut hLit hPrimLit)

theorem isBranchClausesOn_firstBranchP
    (P : BranchProg → ∀ f : ℤ[X], Labelling f → Prop) {bs : List BranchProg}
    (h : ∀ b ∈ bs, IsBranchClausesOn (P b) b) :
    IsBranchClausesOn (fun f ℓ => ∃ b ∈ bs, P b f ℓ) (firstBranchP bs) := by
  intro O hO
  refine ⟨fun f a ℓ hg hp => ⟨?_, ?_⟩, fun hA => ?_⟩
  · exact firstBranchP_sound fun b hb => ((h b hb O hO).1 f a ℓ hg hp).1
  · rintro ⟨b, hb, hPb⟩
    exact firstBranchP_complete ⟨b, hb, ((h b hb O hO).1 f a ℓ hg hp).2 hPb⟩
  · exact firstBranchP_cost fun b hb => (h b hb O hO).2 hA

theorem isBranchClausesOn_firstBranchP_list
    (bs : List ((∀ f : ℤ[X], Labelling f → Prop) × BranchProg))
    (h : ∀ entry ∈ bs, IsBranchClausesOn entry.1 entry.2) :
    IsBranchClausesOn (fun f ℓ => ∃ entry ∈ bs, entry.1 f ℓ)
      (firstBranchP (bs.map Prod.snd)) := by
  induction bs with
  | nil =>
    intro O _
    refine ⟨fun f a ℓ _ _ => ⟨fun gs hrun => by simp at hrun, ?_⟩, fun _ => ⟨0, fun _ _ => by simp⟩⟩
    rintro ⟨_, hmem, _⟩
    simp at hmem
  | cons entry rest ih =>
    rw [List.map_cons, firstBranchP_cons]
    have hHead : IsBranchClausesOn entry.1 entry.2 := h entry List.mem_cons_self
    have hTail := ih fun e he => h e (List.mem_cons_of_mem entry he)
    refine isBranchClausesOn_mono ?_ (isBranchClausesOn_orElseBranch hHead hTail)
    intro f ℓ ⟨e, he, hP⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact Or.inl hP
    · exact Or.inr ⟨e, he, hP⟩

theorem isBranchQRHFreeOn_firstBranchP
    (P : BranchProg → ∀ f : ℤ[X], Labelling f → Prop) {bs : List BranchProg}
    (h : ∀ b ∈ bs, IsBranchQRHFreeOn (P b) b) :
    IsBranchQRHFreeOn (fun f ℓ => ∃ b ∈ bs, P b f ℓ) (firstBranchP bs) :=
  fun hSG hAut hLit hPrimLit =>
    isBranchClausesOn_firstBranchP P fun b hb => h b hb hSG hAut hLit hPrimLit

theorem isBranchQRHFreeOn_firstBranchP_list
    (bs : List ((∀ f : ℤ[X], Labelling f → Prop) × BranchProg))
    (h : ∀ entry ∈ bs, IsBranchQRHFreeOn entry.1 entry.2) :
    IsBranchQRHFreeOn (fun f ℓ => ∃ entry ∈ bs, entry.1 f ℓ)
      (firstBranchP (bs.map Prod.snd)) :=
  fun hSG hAut hLit hPrimLit =>
    isBranchClausesOn_firstBranchP_list bs fun e he => h e he hSG hAut hLit hPrimLit

theorem isBranchPolyOn_of_qrhFree {P : ∀ f : ℤ[X], Labelling f → Prop} {b : BranchProg}
    (h : IsBranchQRHFreeOn P b) : IsBranchPolyOn P (fun _ => b) :=
  fun hSG hAut hLit hPrimLit _ _ _ _ _ => ⟨0, h hSG hAut hLit hPrimLit⟩

theorem isBranchPolyOn_orElseBranch_left {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ : ℕ → BranchProg} {b₂ : BranchProg}
    (h₁ : IsBranchPolyOn P₁ b₁) (h₂ : IsBranchQRHFreeOn P₂ b₂) :
    IsBranchPolyOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (fun c => orElseBranch (b₁ c) b₂) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h₁ hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, isBranchClausesOn_orElseBranch hc (h₂ hSG hAut hLit hPrimLit)⟩

theorem isBranchPolyOn_orElseBranch_right {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ : BranchProg} {b₂ : ℕ → BranchProg}
    (h₁ : IsBranchQRHFreeOn P₁ b₁) (h₂ : IsBranchPolyOn P₂ b₂) :
    IsBranchPolyOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (fun c => orElseBranch b₁ (b₂ c)) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h₂ hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, isBranchClausesOn_orElseBranch (h₁ hSG hAut hLit hPrimLit) hc⟩

theorem isBranchPolyOn_orElseBranch_pair {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ b₂ : ℕ → BranchProg} (h₁ : IsBranchPolyOn P₁ b₁) (h₂ : IsBranchPolyOn P₂ b₂) :
    IsBranchPolyOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ)
      (fun c => orElseBranch (b₁ (Nat.unpair c).1) (b₂ (Nat.unpair c).2)) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c₁, hc₁⟩ := h₁ hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c₂, hc₂⟩ := h₂ hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  refine ⟨Nat.pair c₁ c₂, ?_⟩
  dsimp only
  rw [Nat.unpair_pair]
  exact isBranchClausesOn_orElseBranch hc₁ hc₂

theorem primitiveClausesOn_branchWithFallbackP {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b : BranchProg} {fallback : PrimProg}
    (hb : IsBranchClausesOn P₁ b) (hf : PrimitiveClausesOn P₂ fallback) :
    PrimitiveClausesOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (branchWithFallbackP b fallback) := by
  intro O hO
  refine ⟨fun f a ℓ hg hp hP => ?_, fun hA => ?_⟩
  · obtain ⟨hs, hc⟩ := (hb O hO).1 f a ℓ hg hp
    exact branchWithFallbackP_complete hs hc (fun p₂ => (hf O hO).1 f a ℓ hg hp p₂) hP
  · exact branchWithFallbackP_cost_poly ((hb O hO).2 hA) ((hf O hO).2 hA)

theorem primitiveClausesOn_branchWithFallbackP_of_complete
    {P : ∀ f : ℤ[X], Labelling f → Prop} {b : BranchProg} {fallback : PrimProg}
    (hb : IsBranchClausesOn P b)
    (hfCost : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ K : ℕ, ∀ f a, (fallback f a).cost O ≤ K * (inSize f a + 2) ^ K) :
    PrimitiveClausesOn P (branchWithFallbackP b fallback) := by
  intro O hO
  refine ⟨fun f a ℓ hg hp hP => ?_, fun hA => ?_⟩
  · obtain ⟨hs, hc⟩ := (hb O hO).1 f a ℓ hg hp
    obtain ⟨gs, hgs⟩ := hc hP
    rw [run_branchWithFallbackP_of_some hgs]
    exact hs gs hgs
  · exact branchWithFallbackP_cost_poly ((hb O hO).2 hA) (hfCost O hO hA)

theorem isPrimitivePolyQRHFreeOn_branchWithFallbackP {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b : BranchProg} {fallback : PrimProg}
    (hb : IsBranchQRHFreeOn P₁ b) (hf : IsPrimitivePolyQRHFreeOn P₂ fallback) :
    IsPrimitivePolyQRHFreeOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (branchWithFallbackP b fallback) :=
  fun hSG hAut hLit hPrimLit =>
    primitiveClausesOn_branchWithFallbackP (hb hSG hAut hLit hPrimLit) (hf hSG hAut hLit hPrimLit)

theorem isPrimitivePolyQRHFreeOn_branchWithFallbackP_of_complete
    {P : ∀ f : ℤ[X], Labelling f → Prop} {b : BranchProg} {fallback : PrimProg}
    (hb : IsBranchQRHFreeOn P b)
    (hfCost : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ K : ℕ, ∀ f a, (fallback f a).cost O ≤ K * (inSize f a + 2) ^ K) :
    IsPrimitivePolyQRHFreeOn P (branchWithFallbackP b fallback) :=
  fun hSG hAut hLit hPrimLit =>
    primitiveClausesOn_branchWithFallbackP_of_complete (hb hSG hAut hLit hPrimLit) hfCost

theorem isPrimitivePolyOn_of_qrhFree {P : ∀ f : ℤ[X], Labelling f → Prop} {prog : PrimProg}
    (h : IsPrimitivePolyQRHFreeOn P prog) :
    IsPrimitivePolyOn P (fun _ => prog) :=
  fun hSG hAut hLit hPrimLit _ _ _ _ _ => ⟨0, h hSG hAut hLit hPrimLit⟩

theorem isPrimitivePolyOn_branchWithFallbackP_left {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b : ℕ → BranchProg} {fallback : PrimProg}
    (hb : IsBranchPolyOn P₁ b) (hf : IsPrimitivePolyQRHFreeOn P₂ fallback) :
    IsPrimitivePolyOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ)
      (fun c => branchWithFallbackP (b c) fallback) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := hb hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, primitiveClausesOn_branchWithFallbackP hc (hf hSG hAut hLit hPrimLit)⟩

theorem isPrimitivePolyOn_branchWithFallbackP_right {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b : BranchProg} {fallback : ℕ → PrimProg}
    (hb : IsBranchQRHFreeOn P₁ b) (hf : IsPrimitivePolyOn P₂ fallback) :
    IsPrimitivePolyOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ)
      (fun c => branchWithFallbackP b (fallback c)) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := hf hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, primitiveClausesOn_branchWithFallbackP (hb hSG hAut hLit hPrimLit) hc⟩

theorem isPrimitivePolyOn_branchWithFallbackP_pair {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b : ℕ → BranchProg} {fallback : ℕ → PrimProg}
    (hb : IsBranchPolyOn P₁ b) (hf : IsPrimitivePolyOn P₂ fallback) :
    IsPrimitivePolyOn (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ)
      (fun c => branchWithFallbackP (b (Nat.unpair c).1) (fallback (Nat.unpair c).2)) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c₁, hc₁⟩ := hb hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c₂, hc₂⟩ := hf hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  refine ⟨Nat.pair c₁ c₂, ?_⟩
  dsimp only
  rw [Nat.unpair_pair]
  exact primitiveClausesOn_branchWithFallbackP hc₁ hc₂

end BranchContractComposition

/-! ### 4. Lifting `Spec.lean` branch contracts into combinators -/

section BranchSpecLiftings

theorem isBranchQRHFreeOn_of_isHSBranchAlg {b : BranchProg} (h : IsHSBranchAlg b) :
    IsBranchQRHFreeOn (fun f ℓ => IsHSType (GalLab f ℓ)) b :=
  fun _ _ hLit hPrimLit O hO =>
    ⟨(h O hO).1 hLit hPrimLit, (h O hO).2⟩

theorem isBranchQRHFreeOn_of_isSDBranchAlg {b : BranchProg} (h : IsSDBranchAlg b) :
    IsBranchQRHFreeOn (fun f ℓ => IsSDType (GalLab f ℓ)) b :=
  fun _ _ hLit hPrimLit O hO =>
    ⟨(h O hO).1 hLit hPrimLit, (h O hO).2⟩

theorem isBranchQRHFreeOn_of_isTWBranchAlg {b : BranchProg} (h : IsTWBranchAlg b) :
    IsBranchQRHFreeOn (fun f ℓ => IsTWType (GalLab f ℓ)) b :=
  fun _ _ hLit hPrimLit O hO =>
    ⟨(h O hO).1 hLit hPrimLit, (h O hO).2⟩

theorem isBranchQRHFreeOn_of_isHCBranchAlg {b : BranchProg} (h : IsHCBranchAlg b) :
    IsBranchQRHFreeOn (fun f ℓ => IsHCType (GalLab f ℓ)) b :=
  fun _ _ hLit hPrimLit O hO =>
    ⟨(h O hO).1 hLit hPrimLit, (h O hO).2⟩

theorem isBranchQRHFreeOn_of_isCDBranchAlg {b : BranchProg} (h : IsCDBranchAlg b) :
    IsBranchQRHFreeOn (fun f ℓ => IsCDType (GalLab f ℓ)) b :=
  fun _ _ hLit hPrimLit O hO =>
    ⟨(h O hO).1 hLit hPrimLit, (h O hO).2⟩

theorem isBranchQRHFreeOn_of_isPABranchAlg {P : ∀ f : ℤ[X], Labelling f → Prop}
    {b : BranchProg} (h : IsPABranchAlg P b) :
    IsBranchQRHFreeOn (fun f ℓ => IsPAType (GalLab f ℓ) ∧ P f ℓ) b := by
  intro _ hAut hLit hPrimLit O hO
  refine ⟨fun f a ℓ hg hp => ?_, (h O hO).2⟩
  obtain ⟨hs, hc⟩ := (h O hO).1 hAut hLit hPrimLit f a ℓ hg hp
  exact ⟨hs, fun ⟨hPA, hP⟩ => hc hPA hP⟩

theorem isBranchQRHFreeOn_of_isHABranchQRHFreeAlg {P : ∀ f : ℤ[X], Labelling f → Prop}
    {b : BranchProg} (h : IsHABranchQRHFreeAlg P b) :
    IsBranchQRHFreeOn (fun f ℓ => IsAffineType (GalLab f ℓ) ∧ P f ℓ) b := by
  intro _ _ hLit hPrimLit O hO
  refine ⟨fun f a ℓ hg hp => ?_, (h O hO).2⟩
  obtain ⟨hs, hc⟩ := (h O hO).1 hLit hPrimLit f a ℓ hg hp
  exact ⟨hs, fun ⟨hHA, hP⟩ => hc hHA hP⟩

theorem isBranchQRHFreeOn_of_isASBranchQRHFreeAlg {P : ∀ f : ℤ[X], Labelling f → Prop}
    {b : BranchProg} (h : IsASBranchQRHFreeAlg P b) :
    IsBranchQRHFreeOn (fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ P f ℓ) b := by
  intro _ hAut hLit hPrimLit O hO
  refine ⟨fun f a ℓ hg hp => ?_, (h O hO).2⟩
  obtain ⟨hs, hc⟩ := (h O hO).1 hAut hLit hPrimLit f a ℓ hg hp
  exact ⟨hs, fun ⟨hAS, hP⟩ => hc hAS hP⟩

theorem isBranchPolyOn_of_isHABranchAlg {P : ∀ f : ℤ[X], Labelling f → Prop}
    {b : ℕ → BranchProg} (h : IsHABranchAlg P b) :
    IsBranchPolyOn (fun f ℓ => IsAffineType (GalLab f ℓ) ∧ P f ℓ) b := by
  intro hSG _ hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h hSG hLit hPrimLit hAn δ hδ hδ' hQRH
  refine ⟨c, fun O hO => ⟨fun f a ℓ hg hp => ?_, (hc O hO).2⟩⟩
  obtain ⟨hs, hc'⟩ := (hc O hO).1 f a ℓ hg hp
  exact ⟨hs, fun ⟨hHA, hP⟩ => hc' hHA hP⟩

theorem isBranchPolyOn_of_isASBranchAlg {P : ∀ f : ℤ[X], Labelling f → Prop}
    {b : ℕ → BranchProg} (h : IsASBranchAlg P b) :
    IsBranchPolyOn (fun f ℓ => IsAlmostSimple (GalLab f ℓ) ∧ P f ℓ) b := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  refine ⟨c, fun O hO => ⟨fun f a ℓ hg hp => ?_, (hc O hO).2⟩⟩
  obtain ⟨hs, hc'⟩ := (hc O hO).1 f a ℓ hg hp
  exact ⟨hs, fun ⟨hAS, hP⟩ => hc' hAS hP⟩

/-- Combine two `IsPABranchAlg` branches via `orElseBranch`. -/
theorem isPABranchAlg_orElseBranch {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ b₂ : BranchProg} (h₁ : IsPABranchAlg P₁ b₁) (h₂ : IsPABranchAlg P₂ b₂) :
    IsPABranchAlg (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (orElseBranch b₁ b₂) := by
  intro O hO
  refine ⟨fun hAut hLit hPrimLit f a ℓ hg hp => ?_, ?_⟩
  · obtain ⟨hs₁, hc₁⟩ := (h₁ O hO).1 hAut hLit hPrimLit f a ℓ hg hp
    obtain ⟨hs₂, hc₂⟩ := (h₂ O hO).1 hAut hLit hPrimLit f a ℓ hg hp
    exact ⟨orElseBranch_sound hs₁ hs₂, fun hPA hP =>
      orElseBranch_complete_union (hc₁ hPA) (hc₂ hPA) hP⟩
  · intro hA
    exact orElseBranch_cost_poly ((h₁ O hO).2 hA) ((h₂ O hO).2 hA)

/-- Combine two `IsHABranchQRHFreeAlg` branches via `orElseBranch`. -/
theorem isHABranchQRHFreeAlg_orElseBranch {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ b₂ : BranchProg} (h₁ : IsHABranchQRHFreeAlg P₁ b₁) (h₂ : IsHABranchQRHFreeAlg P₂ b₂) :
    IsHABranchQRHFreeAlg (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (orElseBranch b₁ b₂) := by
  intro O hO
  refine ⟨fun hLit hPrimLit f a ℓ hg hp => ?_, ?_⟩
  · obtain ⟨hs₁, hc₁⟩ := (h₁ O hO).1 hLit hPrimLit f a ℓ hg hp
    obtain ⟨hs₂, hc₂⟩ := (h₂ O hO).1 hLit hPrimLit f a ℓ hg hp
    exact ⟨orElseBranch_sound hs₁ hs₂, fun hHA hP =>
      orElseBranch_complete_union (hc₁ hHA) (hc₂ hHA) hP⟩
  · intro hA
    exact orElseBranch_cost_poly ((h₁ O hO).2 hA) ((h₂ O hO).2 hA)

/-- Combine two `IsASBranchQRHFreeAlg` branches via `orElseBranch`. -/
theorem isASBranchQRHFreeAlg_orElseBranch {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ b₂ : BranchProg} (h₁ : IsASBranchQRHFreeAlg P₁ b₁) (h₂ : IsASBranchQRHFreeAlg P₂ b₂) :
    IsASBranchQRHFreeAlg (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (orElseBranch b₁ b₂) := by
  intro O hO
  refine ⟨fun hAut hLit hPrimLit f a ℓ hg hp => ?_, ?_⟩
  · obtain ⟨hs₁, hc₁⟩ := (h₁ O hO).1 hAut hLit hPrimLit f a ℓ hg hp
    obtain ⟨hs₂, hc₂⟩ := (h₂ O hO).1 hAut hLit hPrimLit f a ℓ hg hp
    exact ⟨orElseBranch_sound hs₁ hs₂, fun hAS hP =>
      orElseBranch_complete_union (hc₁ hAS) (hc₂ hAS) hP⟩
  · intro hA
    exact orElseBranch_cost_poly ((h₁ O hO).2 hA) ((h₂ O hO).2 hA)

/-- Combine a QRH-conditional `IsHABranchAlg` and a QRH-free `IsHABranchQRHFreeAlg` branch. -/
theorem isHABranchAlg_orElseBranch_qrhFree {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ : ℕ → BranchProg} {b₂ : BranchProg}
    (h₁ : IsHABranchAlg P₁ b₁) (h₂ : IsHABranchQRHFreeAlg P₂ b₂) :
    IsHABranchAlg (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (fun c => orElseBranch (b₁ c) b₂) := by
  intro hSG hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h₁ hSG hLit hPrimLit hAn δ hδ hδ' hQRH
  refine ⟨c, fun O hO => ⟨fun f a ℓ hg hp => ?_, fun hA => ?_⟩⟩
  · obtain ⟨hs₁, hc₁⟩ := (hc O hO).1 f a ℓ hg hp
    obtain ⟨hs₂, hc₂⟩ := (h₂ O hO).1 hLit hPrimLit f a ℓ hg hp
    exact ⟨orElseBranch_sound hs₁ hs₂, fun hHA hP =>
      orElseBranch_complete_union (hc₁ hHA) (hc₂ hHA) hP⟩
  · exact orElseBranch_cost_poly ((hc O hO).2 hA) ((h₂ O hO).2 hA)

/-- Combine a QRH-conditional `IsASBranchAlg` and a QRH-free `IsASBranchQRHFreeAlg` branch. -/
theorem isASBranchAlg_orElseBranch_qrhFree {P₁ P₂ : ∀ f : ℤ[X], Labelling f → Prop}
    {b₁ : ℕ → BranchProg} {b₂ : BranchProg}
    (h₁ : IsASBranchAlg P₁ b₁) (h₂ : IsASBranchQRHFreeAlg P₂ b₂) :
    IsASBranchAlg (fun f ℓ => P₁ f ℓ ∨ P₂ f ℓ) (fun c => orElseBranch (b₁ c) b₂) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := h₁ hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  refine ⟨c, fun O hO => ⟨fun f a ℓ hg hp => ?_, fun hA => ?_⟩⟩
  · obtain ⟨hs₁, hc₁⟩ := (hc O hO).1 f a ℓ hg hp
    obtain ⟨hs₂, hc₂⟩ := (h₂ O hO).1 hAut hLit hPrimLit f a ℓ hg hp
    exact ⟨orElseBranch_sound hs₁ hs₂, fun hAS hP =>
      orElseBranch_complete_union (hc₁ hAS) (hc₂ hAS) hP⟩
  · exact orElseBranch_cost_poly ((hc O hO).2 hA) ((h₂ O hO).2 hA)

end BranchSpecLiftings

/-! ### 5. Conjugation invariance for `QRHFreePrimitive` -/

section PermCongrInvariance

private theorem map_permCongrHom_symm_trans {α β γ : Type*} (e : α ≃ β) (ι : α ≃ γ)
    (G : Subgroup (Perm α)) :
    (G.map (permCongrHom e).toMonoidHom).map (permCongrHom (e.symm.trans ι)).toMonoidHom =
      G.map (permCongrHom ι).toMonoidHom := by
  rw [Subgroup.map_map]
  congr 1
  ext σ x
  simp [Equiv.permCongr_apply]

private theorem isHSType_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)}
    (h : IsHSType G) : IsHSType (G.map (permCongrHom e).toMonoidHom) := by
  obtain ⟨T, hGr, hFin, hDec, hSimp, hNon, ι, h1, h2, h3⟩ := h
  refine ⟨T, hGr, hFin, hDec, hSimp, hNon, e.symm.trans ι, ?_⟩
  rw [map_permCongrHom_symm_trans]
  exact ⟨h1, h2, h3⟩

private theorem isSDType_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)}
    (h : IsSDType G) : IsSDType (G.map (permCongrHom e).toMonoidHom) := by
  obtain ⟨T, hGr, hFin, hDec, k, hSimp, hNon, hk, ι, h1, h2, P, hP1, hP2, hP3⟩ := h
  refine ⟨T, hGr, hFin, hDec, k, hSimp, hNon, hk, e.symm.trans ι, ?_⟩
  dsimp only
  rw [map_permCongrHom_symm_trans]
  exact ⟨h1, h2, P, hP1, hP2, hP3⟩

private theorem isHCType_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)}
    (h : IsHCType G) : IsHCType (G.map (permCongrHom e).toMonoidHom) := by
  obtain ⟨T, hGr, hFin, hDec, r, hSimp, hNon, hr, ι, h1, h2, h3⟩ := h
  refine ⟨T, hGr, hFin, hDec, r, hSimp, hNon, hr, e.symm.trans ι, ?_⟩
  dsimp only
  rw [map_permCongrHom_symm_trans]
  exact ⟨h1, h2, h3⟩

private theorem isCDType_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)}
    (h : IsCDType G) : IsCDType (G.map (permCongrHom e).toMonoidHom) := by
  obtain ⟨T, hGr, hFin, hDec, k, r, hSimp, hNon, hk, hr, ι, h1, h2, h3⟩ := h
  refine ⟨T, hGr, hFin, hDec, k, r, hSimp, hNon, hk, hr, e.symm.trans ι, ?_⟩
  dsimp only
  rw [map_permCongrHom_symm_trans]
  exact ⟨h1, h2, h3⟩

private theorem isTWType_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)}
    (h : IsTWType G) : IsTWType (G.map (permCongrHom e).toMonoidHom) := by
  obtain ⟨T, hGr, hFin, hDec, r, hSimp, hNon, hr, ι, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨T, hGr, hFin, hDec, r, hSimp, hNon, hr, e.symm.trans ι, ?_⟩
  dsimp only
  rw [map_permCongrHom_symm_trans]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem isAlmostSimple_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)}
    (h : IsAlmostSimple G) : IsAlmostSimple (G.map (permCongrHom e).toMonoidHom) := by
  obtain ⟨T, hTG, hNorm, hSimp, ⟨x, hx, y, hy, hxy⟩, hCent⟩ := h
  refine ⟨T.map (permCongrHom e).toMonoidHom, Subgroup.map_mono hTG, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun ⟨g, hg⟩ hgT ⟨a, ha⟩ => ?_⟩
    obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_subgroupOf.1 hgT
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    rw [Subgroup.mem_subgroupOf]
    have hconj : a₀ * g₀ * a₀⁻¹ ∈ T := by
      have hsub := hNorm.conj_mem ⟨g₀, hTG hg₀⟩ (Subgroup.mem_subgroupOf.2 hg₀) ⟨a₀, ha₀⟩
      exact Subgroup.mem_subgroupOf.1 hsub
    refine ⟨a₀ * g₀ * a₀⁻¹, hconj, ?_⟩
    simp [map_mul, map_inv]
    rfl
  · exact MulEquiv.isSimpleGroup ((permCongrHom e).subgroupMap T).symm
  · refine ⟨(permCongrHom e).toMonoidHom x, ⟨x, hx, rfl⟩,
        (permCongrHom e).toMonoidHom y, ⟨y, hy, rfl⟩, fun heq => ?_⟩
    exact hxy ((permCongrHom e).injective (by simpa [map_mul] using heq))
  · rw [eq_bot_iff]
    rintro z ⟨hzC, ⟨g, hg, rfl⟩⟩
    rw [Subgroup.mem_bot]
    have hgC : g ∈ Subgroup.centralizer (T : Set (Perm α)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      exact (permCongrHom e).injective (by
        have := Subgroup.mem_centralizer_iff.1 hzC ((permCongrHom e).toMonoidHom t) ⟨t, ht, rfl⟩
        simpa [map_mul] using this)
    have hg1 : g = 1 := by
      have : g ∈ Subgroup.centralizer (T : Set (Perm α)) ⊓ G := ⟨hgC, hg⟩
      rwa [hCent, Subgroup.mem_bot] at this
    subst hg1
    exact map_one (permCongrHom e)

private theorem isClassicalSubspaceAction_map_permCongr {α β : Type*} (e : α ≃ β)
    {T : Subgroup (Perm α)} {p e' d : ℕ} [Fact p.Prime]
    (h : IsClassicalSubspaceAction T p e' d) :
    IsClassicalSubspaceAction (T.map (permCongrHom e).toMonoidHom) p e' d := by
  obtain ⟨T_mat, hMat, ψ, hψ, x₀, hcases⟩ := h
  let φ : T →* T.map (permCongrHom e).toMonoidHom := (permCongrHom e).toMonoidHom.subgroupMap T
  have hφ : Function.Surjective φ := (permCongrHom e).toMonoidHom.subgroupMap_surjective T
  refine ⟨T_mat, hMat, φ.comp ψ, hφ.comp hψ, e x₀, ?_⟩
  have hfix : ∀ g : T_mat, ((φ.comp ψ) g : Perm β) (e x₀) = e x₀ ↔ (ψ g : Perm α) x₀ = x₀ := by
    intro g
    change (e.permCongr (ψ g : Perm α)) (e x₀) = e x₀ ↔ _
    simp [Equiv.permCongr_apply]
  rcases hcases with ⟨U₀, h1, h2, h3⟩ | ⟨U₁, U₂, h1, h2, h3, h4, h5⟩ | ⟨hp2, Q₀, hnd, hQ⟩
  · exact Or.inl ⟨U₀, h1, h2, fun g => (hfix g).trans (h3 g)⟩
  · exact Or.inr (Or.inl ⟨U₁, U₂, h1, h2, h3, h4, fun g => (hfix g).trans (h5 g)⟩)
  · refine Or.inr (Or.inr ⟨hp2, Q₀, hnd, fun L hL => ?_⟩)
    exact (hfix ⟨L.toEquiv, hL⟩).trans (hQ L hL)

private theorem isStandardAS_map_permCongr {α β : Type*} (e : α ≃ β) {G : Subgroup (Perm α)}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (h : IsStandardAS G) : IsStandardAS (G.map (permCongrHom e).toMonoidHom) := by
  obtain ⟨T, hTG, hNorm, hSimp, ⟨x, y, hxy⟩, hCent, hAct⟩ := h
  refine ⟨T.map (permCongrHom e).toMonoidHom, Subgroup.map_mono hTG, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun ⟨g, hg⟩ hgT ⟨a, ha⟩ => ?_⟩
    obtain ⟨g₀, hg₀, rfl⟩ := Subgroup.mem_subgroupOf.1 hgT
    obtain ⟨a₀, ha₀, rfl⟩ := ha
    rw [Subgroup.mem_subgroupOf]
    have hconj : a₀ * g₀ * a₀⁻¹ ∈ T := by
      have hsub := hNorm.conj_mem ⟨g₀, hTG hg₀⟩ (Subgroup.mem_subgroupOf.2 hg₀) ⟨a₀, ha₀⟩
      exact Subgroup.mem_subgroupOf.1 hsub
    refine ⟨a₀ * g₀ * a₀⁻¹, hconj, ?_⟩
    simp [map_mul, map_inv]
    rfl
  · exact MulEquiv.isSimpleGroup ((permCongrHom e).subgroupMap T).symm
  · refine ⟨⟨(permCongrHom e).toMonoidHom x.1, x.1, x.2, rfl⟩,
        ⟨(permCongrHom e).toMonoidHom y.1, y.1, y.2, rfl⟩, fun heq => ?_⟩
    have heq' : (permCongrHom e).toMonoidHom x.1 * (permCongrHom e).toMonoidHom y.1 =
        (permCongrHom e).toMonoidHom y.1 * (permCongrHom e).toMonoidHom x.1 :=
      congrArg Subtype.val heq
    exact hxy (Subtype.ext ((permCongrHom e).injective (by simpa [map_mul] using heq')))
  · rw [eq_bot_iff]
    rintro z ⟨hzC, ⟨g, hg, rfl⟩⟩
    rw [Subgroup.mem_bot]
    have hgC : g ∈ Subgroup.centralizer (T : Set (Perm α)) := by
      rw [Subgroup.mem_centralizer_iff]
      intro t ht
      exact (permCongrHom e).injective (by
        have := Subgroup.mem_centralizer_iff.1 hzC ((permCongrHom e).toMonoidHom t) ⟨t, ht, rfl⟩
        simpa [map_mul] using this)
    have hg1 : g = 1 := by
      have : g ∈ Subgroup.centralizer (T : Set (Perm α)) ⊓ G := ⟨hgC, hg⟩
      rwa [hCent, Subgroup.mem_bot] at this
    subst hg1
    exact map_one (permCongrHom e)
  · rcases hAct with ⟨m, hm, ψ, x₀, hnot⟩ | ⟨p, hp, e', d, he', hd, hClass⟩
    · refine Or.inl ⟨m, hm, ((permCongrHom e).subgroupMap T).symm.trans ψ, e x₀, fun hp' => ?_⟩
      apply hnot
      let φ := (permCongrHom e).toMonoidHom
      have hmap : (MulAction.stabilizer T x₀).map ψ.toMonoidHom =
          (MulAction.stabilizer (T.map φ) (e x₀)).map
            (((permCongrHom e).subgroupMap T).symm.trans ψ).toMonoidHom := by
        ext σ
        constructor
        · rintro ⟨g, hg, rfl⟩
          refine ⟨⟨φ (g : Perm α), ⟨(g : Perm α), g.2, rfl⟩⟩, ?_, ?_⟩
          · change (e.permCongr (g : Perm α)) (e x₀) = e x₀
            have hgfix : (g : Perm α) x₀ = x₀ := hg
            simp [Equiv.permCongr_apply, hgfix]
          · simp only [MulEquiv.coe_toMonoidHom, MulEquiv.trans_apply]
            congr 1
            ext a
            simp [φ, Equiv.permCongr_apply]
        · rintro ⟨g', hstab, rfl⟩
          obtain ⟨t, ht, htg'⟩ := g'.2
          have htfix : t x₀ = x₀ := by
            have hgfix : (g' : Perm β) (e x₀) = e x₀ := hstab
            rw [← htg'] at hgfix
            change (e.permCongr t) (e x₀) = e x₀ at hgfix
            rw [Equiv.permCongr_apply] at hgfix
            simp only [Equiv.symm_apply_apply] at hgfix
            exact e.injective hgfix
          refine ⟨⟨t, ht⟩, htfix, ?_⟩
          have hsub : ((permCongrHom e).subgroupMap T).symm g' = ⟨t, ht⟩ :=
            ((permCongrHom e).subgroupMap T).symm_apply_eq.2 (Subtype.ext htg'.symm)
          simp [hsub]
      rw [hmap]
      exact hp'
    · exact Or.inr ⟨p, hp, e', d, he', hd, isClassicalSubspaceAction_map_permCongr e hClass⟩

theorem qrhFreePrimitive_map_permCongr {f g : ℤ[X]} (hdeg : g.natDegree = f.natDegree)
    {ℓg : Labelling g} {ℓf : Labelling f}
    (hgal : GalLab f ℓf = (GalLab g ℓg).map (permCongrHom (finCongr hdeg)).toMonoidHom)
    (hQ : QRHFreePrimitive f ℓf) : QRHFreePrimitive g ℓg := by
  let e : Fin f.natDegree ≃ Fin g.natDegree := (finCongr hdeg).symm
  have hgal' : GalLab g ℓg = (GalLab f ℓf).map (permCongrHom e).toMonoidHom := by
    rw [hgal, Subgroup.map_map]
    conv_lhs => rw [← Subgroup.map_id (GalLab g ℓg)]
    congr 1
  unfold QRHFreePrimitive
  rw [hgal']
  rcases hQ with h | h | h | h | h | ⟨m, k, r, h⟩ | h | h | h | ⟨h1, h2⟩
  · exact Or.inl (isHSType_map_permCongr e h)
  · exact Or.inr (Or.inl (isSDType_map_permCongr e h))
  · exact Or.inr (Or.inr (Or.inl (isTWType_map_permCongr e h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (isHCType_map_permCongr e h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isCDType_map_permCongr e h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, k, r, isCameron_map_permCongr e h⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isGiant_map_permCongr e h)))))))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))))
    rwa [isKTransitiveGal_iff ℓg, hgal', threeTrans_map_iff, ← isKTransitiveGal_iff ℓf]
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))))))
    rw [natCard_map_permCongr, hdeg]
    exact h
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨?_, ?_⟩))))))))
    · exact isAlmostSimple_map_permCongr e h1
    · intro hstd
      apply h2
      have hback : GalLab f ℓf = ((GalLab f ℓf).map (permCongrHom e).toMonoidHom).map
          (permCongrHom e.symm).toMonoidHom := by
        rw [Subgroup.map_map]
        conv_lhs => rw [← Subgroup.map_id (GalLab f ℓf)]
        congr 1
      rw [hback]
      exact isStandardAS_map_permCongr e.symm hstd

end PermCongrInvariance

/-! ### 6. Generic `TheoremA`, `Theorem11`, and `Prop12` wrappers -/

section MainWrappers

variable {O : GOracle}

theorem run_mkPrimitiveCoreProg_of_true {prim : PrimProg} {g : ℤ[X]} {a : List (ℚ × ℚ)}
    (hp : (Core.primTest g).run O = true) :
    (mkPrimitiveCoreProg prim g a).run O =
      (true, (prim g a).run O, Nat.card (genGroup ((prim g a).run O))) := by
  simp only [mkPrimitiveCoreProg, Prog.run_bind, hp, ↓reduceIte, Prog.run_pure',
    run_groupOrderP]

theorem run_mkPrimitiveCoreProg_of_false {prim : PrimProg} {g : ℤ[X]} {a : List (ℚ × ℚ)}
    (hp : (Core.primTest g).run O = false) :
    (mkPrimitiveCoreProg prim g a).run O = (false, [], 0) := by
  simp only [mkPrimitiveCoreProg, Prog.run_bind, hp, Bool.false_eq_true, ↓reduceIte,
    Prog.run_pure']

theorem mkPrimitiveCoreProg_correct (hO : Level0Spec O) {prim : PrimProg}
    {g : ℤ[X]} {a : List (ℚ × ℚ)} {ℓ : Labelling g} (hg : GoodInput g a ℓ)
    (hprim : IsPrimitiveGal g → genGroup ((prim g a).run O) = GalLab g ℓ) :
    (((mkPrimitiveCoreProg prim g a).run O).1 = true ↔ IsPrimitiveGal g) ∧
      (IsPrimitiveGal g → CoreOK ℓ ((mkPrimitiveCoreProg prim g a).run O)) := by
  have hP := (Core.primTest_isPrimitivityTestAlg O hO).1 g hg.1 hg.2.1
  cases hp : (Core.primTest g).run O with
  | true =>
    rw [run_mkPrimitiveCoreProg_of_true hp]
    refine ⟨by simp [hP.1 hp], fun hpr => ?_⟩
    have hgen := hprim hpr
    exact ⟨hgen, by simp [hgen]⟩
  | false =>
    rw [run_mkPrimitiveCoreProg_of_false hp]
    refine ⟨?_, fun hpr => absurd (hP.2 hpr) (by simp [hp])⟩
    simp only [Bool.false_eq_true, false_iff]
    exact fun hpr => Bool.false_ne_true (hp ▸ hP.2 hpr)

theorem run_mkPrimitiveMainProg (prim : PrimProg) (f : ℤ[X])
    (hdeg : ((prepP f).run O).1.natDegree = f.natDegree) :
    (mkPrimitiveMainProg prim f).run O =
      ⟨((prepP f).run O).2.2,
        ((mkPrimitiveCoreProg prim ((prepP f).run O).1 ((prepP f).run O).2.1).run O).1,
        ((mkPrimitiveCoreProg prim ((prepP f).run O).1 ((prepP f).run O).2.1).run O).2.1.map
          (permCongr (finCongr hdeg)),
        ((mkPrimitiveCoreProg prim ((prepP f).run O).1 ((prepP f).run O).2.1).run O).2.2⟩ := by
  simp only [mkPrimitiveMainProg, Prog.run_bind]
  split_ifs
  simp

theorem cost_mkPrimitiveCoreProg_le (prim : PrimProg) (g : ℤ[X]) (a : List (ℚ × ℚ)) :
    (mkPrimitiveCoreProg prim g a).cost O ≤
      (Core.primTest g).cost O + (prim g a).cost O +
        (groupOrderP g.natDegree ((prim g a).run O)).cost O := by
  simp only [mkPrimitiveCoreProg, Prog.cost_bind]
  cases (Core.primTest g).run O with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Prog.cost_pure', add_zero]
    omega
  | true =>
    simp only [↓reduceIte, Prog.cost_bind, Prog.cost_pure', add_zero]
    omega

theorem cost_mkPrimitiveMainProg_eq (prim : PrimProg) (f : ℤ[X])
    (hdeg : ((prepP f).run O).1.natDegree = f.natDegree) :
    (mkPrimitiveMainProg prim f).cost O = (prepP f).cost O +
      (mkPrimitiveCoreProg prim ((prepP f).run O).1 ((prepP f).run O).2.1).cost O := by
  simp only [mkPrimitiveMainProg, Prog.cost_bind]
  split_ifs
  simp

theorem cost_mkPrimitiveMainProg_le (prim : PrimProg) (f : ℤ[X]) :
    (mkPrimitiveMainProg prim f).cost O ≤ (prepP f).cost O +
      (mkPrimitiveCoreProg prim ((prepP f).run O).1 ((prepP f).run O).2.1).cost O := by
  simp only [mkPrimitiveMainProg, Prog.cost_bind]
  split_ifs
  · simp only [Prog.cost_bind, Prog.cost_pure', add_zero, le_rfl]
  · simp only [Prog.cost_pure', add_zero]
    exact Nat.le_add_right _ _

/-- Correctness of `mkPrimitiveMainProg prim` on an arbitrary `f` with `InputOK f`, given
correctness of `prim` on the prepared input `(g, a)`. -/
theorem mkPrimitiveMainProg_correct_of_prepared (hO : Level0Spec O) {prim : PrimProg}
    {f : ℤ[X]} (hf : InputOK f)
    (hprim : ∀ (g : ℤ[X]) (a : List (ℚ × ℚ)) (ℓg : Labelling g),
      GoodInput g a ℓg → IsPrimitiveGal g →
      ∀ (hdeg : g.natDegree = f.natDegree),
      (∃ ℓf : Labelling f, GalLab f ℓf = (GalLab g ℓg).map
        (permCongrHom (finCongr hdeg)).toMonoidHom) →
      genGroup ((prim g a).run O) = GalLab g ℓg) :
    (((mkPrimitiveMainProg prim f).run O).primitive = true ↔ IsPrimitiveGal f) ∧
      (IsPrimitiveGal f → ∃ ℓ : Labelling f,
        LabelledBy (fQ f) ((mkPrimitiveMainProg prim f).run O).approx ℓ ∧
        genGroup ((mkPrimitiveMainProg prim f).run O).gens = GalLab f ℓ ∧
        ((mkPrimitiveMainProg prim f).run O).order = Nat.card (GalLab f ℓ)) := by
  obtain ⟨hdeg, ℓg, ℓf, hgood, hlab, hgal⟩ := (prepP_isPrepA3Alg O hO).1 f hf
  obtain ⟨hc1, hc2⟩ := mkPrimitiveCoreProg_correct hO hgood
    (fun hpr => hprim _ _ ℓg hgood hpr hdeg ⟨ℓf, hgal⟩)
  have hprimiff : IsPrimitiveGal ((prepP f).run O).1 ↔ IsPrimitiveGal f := by
    rw [isPrimitiveGal_iff ℓg, isPrimitiveGal_iff ℓf, hgal, isPreprimitive_map_permCongr]
  rw [run_mkPrimitiveMainProg prim f hdeg]
  refine ⟨hc1.trans hprimiff, fun hpr => ?_⟩
  obtain ⟨hgen, hord⟩ := hc2 (hprimiff.2 hpr)
  refine ⟨ℓf, hlab, ?_, ?_⟩
  · dsimp only
    rw [genGroup_map_permCongr, hgen, hgal]
  · dsimp only
    rw [hord, hgal, natCard_map_permCongr]

/-- Correctness of `mkPrimitiveMainProg prim` on any `f` whose Galois group lies in
`QRHFreePrimitive`. -/
theorem mkPrimitiveMainProg_qrhFree_correct {prim : PrimProg}
    (h : IsPrimitivePolyQRHFreeAlg prim) (hSG : SymplecticTransvectionsGenerate)
    (hAut : AutAlternating) (hLit : Literature) (hPrimLit : PrimitiveLiterature)
    (hO : Level0Spec O) {f : ℤ[X]} (hf : InputOK f)
    (hQ : IsPrimitiveGal f → ∀ ℓ : Labelling f, QRHFreePrimitive f ℓ) :
    (((mkPrimitiveMainProg prim f).run O).primitive = true ↔ IsPrimitiveGal f) ∧
      (IsPrimitiveGal f → ∃ ℓ : Labelling f,
        LabelledBy (fQ f) ((mkPrimitiveMainProg prim f).run O).approx ℓ ∧
        genGroup ((mkPrimitiveMainProg prim f).run O).gens = GalLab f ℓ ∧
        ((mkPrimitiveMainProg prim f).run O).order = Nat.card (GalLab f ℓ)) := by
  refine mkPrimitiveMainProg_correct_of_prepared hO hf fun g a ℓg hgood hpg hdeg ⟨ℓf, hgal⟩ => ?_
  have hpf : IsPrimitiveGal f := by
    rw [isPrimitiveGal_iff ℓf, hgal, isPreprimitive_map_permCongr, ← isPrimitiveGal_iff ℓg]
    exact hpg
  exact (h hSG hAut hLit hPrimLit O hO).1 g a ℓg hgood hpg
    (qrhFreePrimitive_map_permCongr hdeg hgal (hQ hpf ℓf))

/-! #### Cost composition helpers for `mkPrimitiveMainProg` -/

private theorem log_mono_of_eq {n m : ℕ} (h : n = m) : Nat.log 2 n = Nat.log 2 m := by rw [h]

theorem mkPrimitiveCoreProg_poly_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {prim : PrimProg} {Kp Kl : ℕ}
    (hc : ∀ g a, (prim g a).cost O ≤ Kp * (inSize g a + 2) ^ Kp)
    (hl : ∀ g a, ((prim g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl) :
    ∃ K : ℕ, ∀ g a, (mkPrimitiveCoreProg prim g a).cost O ≤ K * (inSize g a + 2) ^ K := by
  obtain ⟨KP, hKP⟩ := (Core.primTest_isPrimitivityTestAlg O hO).2 hA
  obtain ⟨KO, hKO⟩ := isOrderAlg_groupOrderP.2 O hO
  let D := KP + Kp + KO * (Kl + 1) ^ KO
  let E := KP + Kp + (Kl + 1) * KO
  refine ⟨D + E, fun g a => ?_⟩
  set Y := inSize g a
  have hY1 : 1 ≤ Y + 2 := by omega
  have hpY : polySize g ≤ Y := by unfold Y inSize; omega
  have hnY : g.natDegree ≤ Y := (Core.natDegree_le_polySize g).trans hpY
  have tP : (Core.primTest g).cost O ≤ KP * (Y + 2) ^ E :=
    (hKP g).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hY1 (by omega))))
  have tPrim : (prim g a).cost O ≤ Kp * (Y + 2) ^ E :=
    (hc g a).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 (by omega)))
  have hsum : g.natDegree + ((prim g a).run O).length + 2 ≤ (Kl + 1) * (Y + 2) ^ (Kl + 1) := by
    have h1 : g.natDegree + 2 ≤ 1 * (Y + 2) ^ (Kl + 1) := by
      rw [one_mul]
      exact (by omega : g.natDegree + 2 ≤ Y + 2).trans (Nat.le_self_pow (by omega) _)
    have h2 : ((prim g a).run O).length ≤ Kl * (Y + 2) ^ (Kl + 1) :=
      (hl g a).trans (Nat.mul_le_mul_left Kl (Nat.pow_le_pow_right hY1 (by omega)))
    calc g.natDegree + ((prim g a).run O).length + 2
        = (g.natDegree + 2) + ((prim g a).run O).length := by omega
      _ ≤ 1 * (Y + 2) ^ (Kl + 1) + Kl * (Y + 2) ^ (Kl + 1) := Nat.add_le_add h1 h2
      _ = (Kl + 1) * (Y + 2) ^ (Kl + 1) := by ring
  have tO : (groupOrderP g.natDegree ((prim g a).run O)).cost O ≤
      KO * (Kl + 1) ^ KO * (Y + 2) ^ E := by
    refine (hKO g.natDegree ((prim g a).run O)).trans ?_
    refine (Nat.mul_le_mul_left KO (Nat.pow_le_pow_left hsum KO)).trans ?_
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 (by omega))
  have htot : (mkPrimitiveCoreProg prim g a).cost O ≤ D * (Y + 2) ^ E := by
    refine (cost_mkPrimitiveCoreProg_le prim g a).trans ?_
    have hsumD : KP * (Y + 2) ^ E + Kp * (Y + 2) ^ E + KO * (Kl + 1) ^ KO * (Y + 2) ^ E =
        D * (Y + 2) ^ E := by
      dsimp [D]
      ring
    rw [← hsumD]
    exact Nat.add_le_add (Nat.add_le_add tP tPrim) tO
  exact htot.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hY1 (by omega)))

theorem mkPrimitiveMainProg_poly_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {prim : PrimProg} {Kp Kl : ℕ}
    (hc : ∀ g a, (prim g a).cost O ≤ Kp * (inSize g a + 2) ^ Kp)
    (hl : ∀ g a, ((prim g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl) :
    ∃ K : ℕ, ∀ f, (mkPrimitiveMainProg prim f).cost O ≤ K * (polySize f + 2) ^ K := by
  obtain ⟨K₁, hK₁⟩ := prep_cost hO hA
  obtain ⟨K₂, hK₂⟩ := mkPrimitiveCoreProg_poly_cost hO hA hc hl
  refine ⟨K₁ + K₂ + (2 * K₁ + 2) * K₂, fun f => ?_⟩
  obtain ⟨hcp, hs⟩ := hK₁ f
  set X := polySize f
  have hcomp : (mkPrimitiveCoreProg prim ((prepP f).run O).1 ((prepP f).run O).2.1).cost O ≤
      K₂ * (X + 2) ^ ((2 * K₁ + 2) * K₂) :=
    (hK₂ _ _).trans (Nat.mul_le_mul_left K₂ (pow_comp_le K₂ hs))
  exact (cost_mkPrimitiveMainProg_le prim f).trans
    ((Nat.add_le_add hcp hcomp).trans (by
      have := poly_add_le X K₁ K₂ K₁ ((2 * K₁ + 2) * K₂)
      exact this.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))))

theorem mkPrimitiveCoreProg_quasipoly_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {prim : PrimProg} {Kp Kl : ℕ}
    (hc : ∀ g a, (prim g a).cost O ≤
      Kp * (inSize g a + 2) ^ (Kp * (Nat.log 2 g.natDegree + 1)))
    (hl : ∀ g a, ((prim g a).run O).length ≤
      Kl * (inSize g a + 2) ^ (Kl * (Nat.log 2 g.natDegree + 1))) :
    ∃ K : ℕ, ∀ g a, (mkPrimitiveCoreProg prim g a).cost O ≤
      K * (inSize g a + 2) ^ (K * (Nat.log 2 g.natDegree + 1)) := by
  obtain ⟨KP, hKP⟩ := (Core.primTest_isPrimitivityTestAlg O hO).2 hA
  obtain ⟨KO, hKO⟩ := isOrderAlg_groupOrderP.2 O hO
  let D := KP + Kp + KO * (Kl + 1) ^ KO
  let E := KP + Kp + (Kl + 1) * KO
  refine ⟨D + E, fun g a => ?_⟩
  set Y := inSize g a
  set L := Nat.log 2 g.natDegree
  have hY1 : 1 ≤ Y + 2 := by omega
  have hpY : polySize g ≤ Y := by unfold Y inSize; omega
  have hnY : g.natDegree ≤ Y := (Core.natDegree_le_polySize g).trans hpY
  have h1L : 1 ≤ L + 1 := by omega
  have tP : (Core.primTest g).cost O ≤ KP * (Y + 2) ^ (E * (L + 1)) := by
    refine (hKP g).trans (Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hY1 ?_)))
    calc KP ≤ E := by omega
      _ ≤ E * (L + 1) := Nat.le_mul_of_pos_right _ h1L
  have tPrim : (prim g a).cost O ≤ Kp * (Y + 2) ^ (E * (L + 1)) :=
    (hc g a).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right hY1 (Nat.mul_le_mul_right _ (by omega))))
  have hsum : g.natDegree + ((prim g a).run O).length + 2 ≤
      (Kl + 1) * (Y + 2) ^ ((Kl + 1) * (L + 1)) := by
    have h1 : g.natDegree + 2 ≤ 1 * (Y + 2) ^ ((Kl + 1) * (L + 1)) := by
      rw [one_mul]
      exact (by omega : g.natDegree + 2 ≤ Y + 2).trans
        (Nat.le_self_pow (Nat.mul_ne_zero (by omega) (by omega)) _)
    have h2 : ((prim g a).run O).length ≤ Kl * (Y + 2) ^ ((Kl + 1) * (L + 1)) :=
      (hl g a).trans (Nat.mul_le_mul_left Kl
        (Nat.pow_le_pow_right hY1 (Nat.mul_le_mul_right _ (by omega))))
    calc g.natDegree + ((prim g a).run O).length + 2
        = (g.natDegree + 2) + ((prim g a).run O).length := by omega
      _ ≤ 1 * (Y + 2) ^ ((Kl + 1) * (L + 1)) + Kl * (Y + 2) ^ ((Kl + 1) * (L + 1)) :=
          Nat.add_le_add h1 h2
      _ = (Kl + 1) * (Y + 2) ^ ((Kl + 1) * (L + 1)) := by ring
  have tO : (groupOrderP g.natDegree ((prim g a).run O)).cost O ≤
      KO * (Kl + 1) ^ KO * (Y + 2) ^ (E * (L + 1)) := by
    refine (hKO g.natDegree ((prim g a).run O)).trans ?_
    refine (Nat.mul_le_mul_left KO (Nat.pow_le_pow_left hsum KO)).trans ?_
    rw [mul_pow, ← pow_mul, ← mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY1 ?_)
    have : (Kl + 1) * (L + 1) * KO = (Kl + 1) * KO * (L + 1) := by ring
    rw [this]
    exact Nat.mul_le_mul_right (L + 1) (by omega)
  have htot : (mkPrimitiveCoreProg prim g a).cost O ≤ D * (Y + 2) ^ (E * (L + 1)) := by
    refine (cost_mkPrimitiveCoreProg_le prim g a).trans ?_
    have hsumD : KP * (Y + 2) ^ (E * (L + 1)) + Kp * (Y + 2) ^ (E * (L + 1)) +
        KO * (Kl + 1) ^ KO * (Y + 2) ^ (E * (L + 1)) = D * (Y + 2) ^ (E * (L + 1)) := by
      dsimp [D]
      ring
    rw [← hsumD]
    exact Nat.add_le_add (Nat.add_le_add tP tPrim) tO
  exact htot.trans (Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_right hY1 (Nat.mul_le_mul_right (L + 1) (by omega))))

theorem mkPrimitiveMainProg_quasipoly_cost (hO : Level0Spec O) (hA : AnsSizeBound O)
    {prim : PrimProg} {Kp Kl : ℕ}
    (hc : ∀ g a, (prim g a).cost O ≤
      Kp * (inSize g a + 2) ^ (Kp * (Nat.log 2 g.natDegree + 1)))
    (hl : ∀ g a, ((prim g a).run O).length ≤
      Kl * (inSize g a + 2) ^ (Kl * (Nat.log 2 g.natDegree + 1))) :
    ∃ K : ℕ, ∀ f, (mkPrimitiveMainProg prim f).cost O ≤
      K * (polySize f + 2) ^ (K * (Nat.log 2 f.natDegree + 1)) := by
  obtain ⟨K₁, hK₁⟩ := prep_cost hO hA
  obtain ⟨K₂, hK₂⟩ := mkPrimitiveCoreProg_quasipoly_cost hO hA hc hl
  refine ⟨K₁ + K₂ + (2 * K₁ + 2) * K₂, fun f => ?_⟩
  obtain ⟨hcp, hs⟩ := hK₁ f
  set X := polySize f
  set L := Nat.log 2 f.natDegree
  have hX1 : 1 ≤ X + 2 := by omega
  have hcost : (mkPrimitiveMainProg prim f).cost O ≤ K₁ * (X + 2) ^ K₁ +
      K₂ * (X + 2) ^ ((2 * K₁ + 2) * (K₂ * (L + 1))) := by
    simp only [mkPrimitiveMainProg, Prog.cost_bind]
    split_ifs with hdeg
    · simp only [Prog.cost_bind, Prog.cost_pure', add_zero]
      have h1 := hK₂ ((prepP f).run O).1 ((prepP f).run O).2.1
      have hL : Nat.log 2 ((prepP f).run O).1.natDegree = L := log_mono_of_eq hdeg
      rw [hL] at h1
      have h2 := Nat.mul_le_mul_left K₂ (pow_comp_le (K₂ * (L + 1)) hs)
      omega
    · simp only [Prog.cost_pure', add_zero]
      omega
  have hsum := poly_add_le X K₁ K₂ K₁ ((2 * K₁ + 2) * (K₂ * (L + 1)))
  refine hcost.trans (hsum.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right hX1 ?_)))
  have h1 : K₁ ≤ K₁ * (L + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have h2 : (2 * K₁ + 2) * (K₂ * (L + 1)) = (2 * K₁ + 2) * K₂ * (L + 1) := by ring
  have h3 : (K₁ + K₂ + (2 * K₁ + 2) * K₂) * (L + 1) =
      K₁ * (L + 1) + K₂ * (L + 1) + (2 * K₁ + 2) * K₂ * (L + 1) := by ring
  rw [h2, h3]
  omega

/-! #### Top-level generic bridges: `TheoremA`, `IsPrimitiveMainTheoremA`, `Theorem11`, `Prop12` -/

/-- If `prim` satisfies `PrimitiveClausesOn (fun _ _ => True)` and has polynomial output generator
list length under `AnsSizeBound O`, then `mkPrimitiveMainProg prim` satisfies
`PrimitiveTheoremAClauses`. -/
theorem mkPrimitiveMainProg_primitiveTheoremAClauses {prim : PrimProg}
    (hprim : PrimitiveClausesOn (fun _ _ => True) prim)
    (hlen : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kl : ℕ, ∀ g a, ((prim g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl) :
    PrimitiveTheoremAClauses (mkPrimitiveMainProg prim) := by
  intro O hO
  refine ⟨fun f hf => ?_, fun hA => ?_⟩
  · refine mkPrimitiveMainProg_correct_of_prepared hO hf
      fun g a ℓg hgood hpg _ _ => (hprim O hO).1 g a ℓg hgood hpg trivial
  · obtain ⟨Kp, hKp⟩ := (hprim O hO).2 hA
    obtain ⟨Kl, hKl⟩ := hlen O hO hA
    exact mkPrimitiveMainProg_poly_cost hO hA hKp hKl

/-- Generic `IsPrimitiveMainTheoremA` wrapper for a polynomial-time `PrimProg` family
`prog : ℕ → PrimProg` satisfying `IsPrimitivePolyAlg prog` with polynomial output length. -/
theorem mkPrimitiveMainProg_isPrimitiveMainTheoremA {prog : ℕ → PrimProg}
    (hprog : IsPrimitivePolyAlg prog)
    (hlen : ∀ c : ℕ, ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kl : ℕ, ∀ g a, ((prog c g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl) :
    IsPrimitiveMainTheoremA (fun c => mkPrimitiveMainProg (prog c)) := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := hprog hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  exact ⟨c, mkPrimitiveMainProg_primitiveTheoremAClauses hc (hlen c)⟩

/-- Generic `TheoremAFor` wrapper for an arbitrary `prim : PrimProg` that is sound/complete on all
primitive inputs and runs with `n^{O(log n)} poly(s)` cost and output length. -/
theorem mkPrimitiveMainProg_theoremAFor {prim : PrimProg}
    (hcorr : ∀ O : GOracle, Level0Spec O → Literature → AutAlternating →
      ∀ g a ℓ, GoodInput g a ℓ → IsPrimitiveGal g → genGroup ((prim g a).run O) = GalLab g ℓ)
    (hcost : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kp : ℕ, ∀ g a, (prim g a).cost O ≤
        Kp * (inSize g a + 2) ^ (Kp * (Nat.log 2 g.natDegree + 1)))
    (hlen : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kl : ℕ, ∀ g a, ((prim g a).run O).length ≤
        Kl * (inSize g a + 2) ^ (Kl * (Nat.log 2 g.natDegree + 1))) :
    TheoremAFor (mkPrimitiveMainProg prim) := by
  intro O hO
  refine ⟨fun hLit hAut f hf => ?_, fun hA => ?_⟩
  · exact mkPrimitiveMainProg_correct_of_prepared hO hf
      fun g a ℓg hgood hpg _ _ => hcorr O hO hLit hAut g a ℓg hgood hpg
  · obtain ⟨Kp, hKp⟩ := hcost O hO hA
    obtain ⟨Kl, hKl⟩ := hlen O hO hA
    exact mkPrimitiveMainProg_quasipoly_cost hO hA hKp hKl

/-- Standalone `TheoremA` from `mkPrimitiveMainProg_theoremAFor` and `SizeHyp`. -/
theorem mkPrimitiveMainProg_theoremA {prim : PrimProg}
    (hcorr : ∀ O : GOracle, Level0Spec O → Literature → AutAlternating →
      ∀ g a ℓ, GoodInput g a ℓ → IsPrimitiveGal g → genGroup ((prim g a).run O) = GalLab g ℓ)
    (hcost : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kp : ℕ, ∀ g a, (prim g a).cost O ≤
        Kp * (inSize g a + 2) ^ (Kp * (Nat.log 2 g.natDegree + 1)))
    (hlen : ∀ O : GOracle, Level0Spec O → AnsSizeBound O →
      ∃ Kl : ℕ, ∀ g a, ((prim g a).run O).length ≤
        Kl * (inSize g a + 2) ^ (Kl * (Nat.log 2 g.natDegree + 1)))
    (hS : SizeHyp) : TheoremA :=
  theoremA_of (mkPrimitiveMainProg_theoremAFor hcorr hcost hlen) hS

/-- Generic `Theorem11Costs` for `mkPrimitiveMainProg prim` from `poly(n, s)` cost and output
length on Giants and `3`-transitive groups, and `poly(n, s, 2^r r!)` cost and output length on
Cameron groups (`m ≥ 5`). -/
theorem mkPrimitiveMainProg_theorem11Costs_of_bounds {prim : PrimProg}
    (hGiant : ∀ O : GOracle, Level0Spec O → AnsSizeBound O → Literature → AutAlternating →
      ∃ K : ℕ, ∀ g a ℓ, GoodInput g a ℓ → IsGiant (GalLab g ℓ) →
        (prim g a).cost O ≤ K * (inSize g a + 2) ^ K ∧
        ((prim g a).run O).length ≤ K * (inSize g a + 2) ^ K)
    (hThree : ∀ O : GOracle, Level0Spec O → AnsSizeBound O → Literature → AutAlternating →
      ∃ K : ℕ, ∀ g a ℓ, GoodInput g a ℓ → IsKTransitiveGal g 3 →
        (prim g a).cost O ≤ K * (inSize g a + 2) ^ K ∧
        ((prim g a).run O).length ≤ K * (inSize g a + 2) ^ K)
    (hCam : ∀ O : GOracle, Level0Spec O → AnsSizeBound O → Literature → AutAlternating →
      ∃ K : ℕ, ∀ g a ℓ m k r, GoodInput g a ℓ → IsCameron (GalLab g ℓ) m k r → 5 ≤ m →
        (prim g a).cost O ≤ K * (inSize g a + 2 ^ r * r.factorial + 2) ^ K ∧
        ((prim g a).run O).length ≤ K * (inSize g a + 2 ^ r * r.factorial + 2) ^ K) :
    Theorem11Costs (mkPrimitiveMainProg prim) := by
  intro O hO hA hLit hAut
  obtain ⟨K₁, hK₁⟩ := prep_cost hO hA
  obtain ⟨KP, hKP⟩ := (Core.primTest_isPrimitivityTestAlg O hO).2 hA
  obtain ⟨KO, hKO⟩ := isOrderAlg_groupOrderP.2 O hO
  obtain ⟨KG, hKG⟩ := hGiant O hO hA hLit hAut
  obtain ⟨K3, hK3⟩ := hThree O hO hA hLit hAut
  obtain ⟨KC, hKC⟩ := hCam O hO hA hLit hAut
  set Kp := KG + K3 + KC
  set D := KP + Kp + KO * (Kp + 1) ^ KO
  set Ex := KP + Kp + (Kp + 1) * KO
  set C_fin := K₁ + D + (2 * K₁ + 2) * Ex
  refine ⟨C_fin, fun f hf ℓ => ?_⟩
  set g := ((prepP f).run O).1
  set a := ((prepP f).run O).2.1
  obtain ⟨hdeg, ℓg, ℓf, hgood, hlab, hgal⟩ := (prepP_isPrepA3Alg O hO).1 f hf
  obtain ⟨σ, hσ⟩ := galLab_prep_eq_map hdeg ℓg ℓf ℓ hgal
  set X := polySize f
  set Y := inSize g a
  obtain ⟨hcp, hY⟩ := hK₁ f
  have hpY : polySize g ≤ Y := by unfold Y inSize; omega
  have hnY : g.natDegree ≤ Y := (Core.natDegree_le_polySize g).trans hpY
  have core_bound : ∀ E : ℕ,
      (prim g a).cost O ≤ Kp * (Y + E + 2) ^ Kp →
      ((prim g a).run O).length ≤ Kp * (Y + E + 2) ^ Kp →
      (mkPrimitiveMainProg prim f).cost O ≤ C_fin * (X + E + 2) ^ C_fin := by
    intro E hpc hpl
    have hYE1 : 1 ≤ Y + E + 2 := by omega
    have hXE1 : 1 ≤ X + E + 2 := by omega
    have tP : (Core.primTest g).cost O ≤ KP * (Y + E + 2) ^ Ex :=
      (hKP g).trans (Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right hYE1 (by omega))))
    have tPrim : (prim g a).cost O ≤ Kp * (Y + E + 2) ^ Ex :=
      hpc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hYE1 (by omega)))
    have hsum : g.natDegree + ((prim g a).run O).length + 2 ≤
        (Kp + 1) * (Y + E + 2) ^ (Kp + 1) := by
      have h1 : g.natDegree + 2 ≤ 1 * (Y + E + 2) ^ (Kp + 1) := by
        rw [one_mul]
        exact (by omega : g.natDegree + 2 ≤ Y + E + 2).trans (Nat.le_self_pow (by omega) _)
      have h2 : ((prim g a).run O).length ≤ Kp * (Y + E + 2) ^ (Kp + 1) :=
        hpl.trans (Nat.mul_le_mul_left Kp (Nat.pow_le_pow_right hYE1 (by omega)))
      calc g.natDegree + ((prim g a).run O).length + 2
          = (g.natDegree + 2) + ((prim g a).run O).length := by omega
        _ ≤ 1 * (Y + E + 2) ^ (Kp + 1) + Kp * (Y + E + 2) ^ (Kp + 1) := Nat.add_le_add h1 h2
        _ = (Kp + 1) * (Y + E + 2) ^ (Kp + 1) := by ring
    have tO : (groupOrderP g.natDegree ((prim g a).run O)).cost O ≤
        KO * (Kp + 1) ^ KO * (Y + E + 2) ^ Ex := by
      refine (hKO g.natDegree ((prim g a).run O)).trans ?_
      refine (Nat.mul_le_mul_left KO (Nat.pow_le_pow_left hsum KO)).trans ?_
      rw [mul_pow, ← pow_mul, ← mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hYE1 (by omega))
    have hcore : (mkPrimitiveCoreProg prim g a).cost O ≤ D * (Y + E + 2) ^ Ex := by
      refine (cost_mkPrimitiveCoreProg_le prim g a).trans ?_
      have hsumD : KP * (Y + E + 2) ^ Ex + Kp * (Y + E + 2) ^ Ex +
          KO * (Kp + 1) ^ KO * (Y + E + 2) ^ Ex = D * (Y + E + 2) ^ Ex := by
        dsimp [D]
        ring
      rw [← hsumD]
      exact Nat.add_le_add (Nat.add_le_add tP tPrim) tO
    have hY_XE : Y + E + 2 ≤ (X + E + 2) ^ (2 * K₁ + 2) := by
      have h1 : Y + 2 ≤ (X + 2) ^ (2 * K₁ + 1) := add_two_le_pow_of_le hY
      have h2 : (X + 2) ^ (2 * K₁ + 1) ≤ (X + E + 2) ^ (2 * K₁ + 1) :=
        Nat.pow_le_pow_left (by omega) _
      have h3 : E ≤ (X + E + 2) ^ (2 * K₁ + 1) :=
        (by omega : E ≤ X + E + 2).trans (Nat.le_self_pow (by omega) _)
      have h4 : 2 * (X + E + 2) ^ (2 * K₁ + 1) ≤ (X + E + 2) ^ (2 * K₁ + 2) :=
        calc 2 * (X + E + 2) ^ (2 * K₁ + 1)
            ≤ (X + E + 2) * (X + E + 2) ^ (2 * K₁ + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = (X + E + 2) ^ (2 * K₁ + 2) := by ring
      omega
    have hcore_X : (mkPrimitiveCoreProg prim g a).cost O ≤
        D * (X + E + 2) ^ ((2 * K₁ + 2) * Ex) := by
      refine hcore.trans (Nat.mul_le_mul_left D ?_)
      calc (Y + E + 2) ^ Ex ≤ ((X + E + 2) ^ (2 * K₁ + 2)) ^ Ex :=
            Nat.pow_le_pow_left hY_XE Ex
        _ = (X + E + 2) ^ ((2 * K₁ + 2) * Ex) := by rw [← pow_mul]
    have hcp_X : (prepP f).cost O ≤ K₁ * (X + E + 2) ^ K₁ :=
      hcp.trans (Nat.mul_le_mul_left K₁ (Nat.pow_le_pow_left (by omega) K₁))
    have hK1_le : K₁ + D ≤ C_fin := by omega
    have hE_le : K₁ + (2 * K₁ + 2) * Ex ≤ C_fin := by omega
    refine (cost_mkPrimitiveMainProg_le prim f).trans ?_
    calc (prepP f).cost O + (mkPrimitiveCoreProg prim g a).cost O
        ≤ K₁ * (X + E + 2) ^ K₁ + D * (X + E + 2) ^ ((2 * K₁ + 2) * Ex) :=
          Nat.add_le_add hcp_X hcore_X
      _ ≤ (K₁ + D) * (X + E + 2) ^ (K₁ + (2 * K₁ + 2) * Ex) :=
          poly_add_le (X + E) K₁ D K₁ ((2 * K₁ + 2) * Ex)
      _ ≤ C_fin * (X + E + 2) ^ C_fin :=
          Nat.mul_le_mul hK1_le (Nat.pow_le_pow_right hXE1 hE_le)
  refine ⟨fun hgi => ?_, fun h3 => ?_, fun m k r hC h5 => ?_⟩
  · have hG' : IsGiant (GalLab g ℓg) := hσ ▸ isGiant_map_permCongr σ hgi
    obtain ⟨hcG, hlG⟩ := hKG g a ℓg hgood hG'
    have h0 := core_bound 0
      (hcG.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))))
      (hlG.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))))
    simpa only [add_zero] using h0
  · have h3g : IsKTransitiveGal g 3 := by
      rwa [isKTransitiveGal_iff ℓf, hgal, threeTrans_map_iff, ← isKTransitiveGal_iff ℓg] at h3
    obtain ⟨hc3, hl3⟩ := hK3 g a ℓg hgood h3g
    have h0 := core_bound 0
      (hc3.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))))
      (hl3.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))))
    simpa only [add_zero] using h0
  · have hC' : IsCameron (GalLab g ℓg) m k r := hσ ▸ isCameron_map_permCongr σ hC
    obtain ⟨hcC, hlC⟩ := hKC g a ℓg m k r hgood hC' h5
    have hE := core_bound (2 ^ r * r.factorial)
      (hcC.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))))
      (hlC.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))))
    simpa only [add_assoc] using hE

/-- Generic `Theorem11Costs` for `mkPrimitiveMainProg prim` when `prim` satisfies
`IsPrimitivePolyQRHFreeAlg prim` and has polynomial output generator list length. -/
theorem mkPrimitiveMainProg_theorem11Costs {prim : PrimProg}
    (h : IsPrimitivePolyQRHFreeAlg prim)
    (hSG : SymplecticTransvectionsGenerate) (hPrimLit : PrimitiveLiterature)
    (hlen : ∀ O : GOracle, Level0Spec O → AnsSizeBound O → Literature → AutAlternating →
      SymplecticTransvectionsGenerate → PrimitiveLiterature →
      ∃ Kl : ℕ, ∀ g a, ((prim g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl) :
    Theorem11Costs (mkPrimitiveMainProg prim) := by
  refine mkPrimitiveMainProg_theorem11Costs_of_bounds ?_ ?_ ?_
  · intro O hO hA hLit hAut
    obtain ⟨Kp, hKp⟩ := (h hSG hAut hLit hPrimLit O hO).2 hA
    obtain ⟨Kl, hKl⟩ := hlen O hO hA hLit hAut hSG hPrimLit
    refine ⟨Kp + Kl, fun g a _ _ _ => ⟨?_, ?_⟩⟩
    · exact (hKp g a).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact (hKl g a).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro O hO hA hLit hAut
    obtain ⟨Kp, hKp⟩ := (h hSG hAut hLit hPrimLit O hO).2 hA
    obtain ⟨Kl, hKl⟩ := hlen O hO hA hLit hAut hSG hPrimLit
    refine ⟨Kp + Kl, fun g a _ _ _ => ⟨?_, ?_⟩⟩
    · exact (hKp g a).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
    · exact (hKl g a).trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
  · intro O hO hA hLit hAut
    obtain ⟨Kp, hKp⟩ := (h hSG hAut hLit hPrimLit O hO).2 hA
    obtain ⟨Kl, hKl⟩ := hlen O hO hA hLit hAut hSG hPrimLit
    refine ⟨Kp + Kl, fun g a _ _ _ _ _ _ _ => ⟨?_, ?_⟩⟩
    · exact (hKp g a).trans
        (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))))
    · exact (hKl g a).trans
        (Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_le_pow_right (by omega) (by omega))))

/-- Generic `IsTheorem11Alg` (`Statements.lean`) for `mkPrimitiveMainProg prim` from
`IsPrimitivePolyQRHFreeAlg prim`, output generator list length, and `SizeHyp`. -/
theorem mkPrimitiveMainProg_isTheorem11Alg {prim : PrimProg}
    (h : IsPrimitivePolyQRHFreeAlg prim)
    (hSG : SymplecticTransvectionsGenerate) (hPrimLit : PrimitiveLiterature)
    (hlen : ∀ O : GOracle, Level0Spec O → AnsSizeBound O → Literature → AutAlternating →
      SymplecticTransvectionsGenerate → PrimitiveLiterature →
      ∃ Kl : ℕ, ∀ g a, ((prim g a).run O).length ≤ Kl * (inSize g a + 2) ^ Kl)
    (hS : SizeHyp) :
    IsTheorem11Alg (mkPrimitiveMainProg prim) := fun O hO =>
  mkPrimitiveMainProg_theorem11Costs h hSG hPrimLit hlen O hO (hS O hO)

/-- Lift `IsPrimitivePolyOn U prog` to `IsPrimitivePolyAlg prog` when `U` covers all primitive
Galois groups. -/
theorem isPrimitivePolyAlg_of_on {U : ∀ f : ℤ[X], Labelling f → Prop}
    {prog : ℕ → PrimProg} (hU : ∀ f ℓ, IsPrimitiveGal f → U f ℓ)
    (hprog : IsPrimitivePolyOn U prog) :
    IsPrimitivePolyAlg prog := by
  intro hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  obtain ⟨c, hc⟩ := hprog hSG hAut hLit hPrimLit hAn δ hδ hδ' hQRH
  refine ⟨c, fun O hO => ⟨fun f a ℓ hg hp _ => (hc O hO).1 f a ℓ hg hp (hU f ℓ hp), (hc O hO).2⟩⟩

/-- Generic `Prop12Clauses` bridge via `NumberTheoryProg.isProp12Alg_red12` and
`Spec.prop12Clauses_of_primitivePolyAlg` from `IsPrimitivePolyOn (U B) prog` and coverage `hB`. -/
theorem prop12Clauses_of_unobstructed {U : ℕ → ∀ f : ℤ[X], Labelling f → Prop}
    (B : ℕ) {prog : ℕ → PrimProg}
    (hprog : IsPrimitivePolyOn (U B) prog) (hB : ∀ f ℓ, IsPrimitiveGal f → U B f ℓ)
    (hSG : SymplecticTransvectionsGenerate) (hAut : AutAlternating) (hLit : Literature)
    (hPrimLit : PrimitiveLiterature) (hAn : AnalyticLiterature)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hQRH : QRH δ) :
    ∃ c_prim c_12 : ℕ, Prop12Clauses (NumberTheoryProg.red12 c_12 (prog c_prim)) :=
  prop12Clauses_of_primitivePolyAlg NumberTheoryProg.isProp12Alg_red12
    (isPrimitivePolyAlg_of_on hB hprog) hSG hAut hLit hPrimLit hAn hδ hδ' hQRH

/-- Generic `Prop12` wrapper for an unobstructed primitive family `prog : ℕ → PrimProg` on `U B`,
combining `NumberTheoryProg.isProp12Alg_red12`, `Spec.prop12Clauses_of_primitivePolyAlg`, and
`prop12_of`. -/
theorem prop12_of_unobstructed {U : ℕ → ∀ f : ℤ[X], Labelling f → Prop}
    (B : ℕ) {prog : ℕ → PrimProg}
    (hprog : IsPrimitivePolyOn (U B) prog) (hB : ∀ f ℓ, IsPrimitiveGal f → U B f ℓ)
    (hS : SizeHyp) :
    (SymplecticTransvectionsGenerate → AutAlternating → Literature → PrimitiveLiterature →
      AnalyticLiterature → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → QRH δ →
      ∃ c_prim c_12 : ℕ, Prop12Clauses (NumberTheoryProg.red12 c_12 (prog c_prim))) ∧
    Prop12 :=
  ⟨fun hSG hAut hLit hPrimLit hAn _ hδ hδ' hQRH =>
      prop12Clauses_of_unobstructed B hprog hB hSG hAut hLit hPrimLit hAn hδ hδ' hQRH,
    prop12_of NumberTheoryProg.isProp12Alg_red12 hS⟩

end MainWrappers

end GaloisGroups.E2E.Primitive.Main

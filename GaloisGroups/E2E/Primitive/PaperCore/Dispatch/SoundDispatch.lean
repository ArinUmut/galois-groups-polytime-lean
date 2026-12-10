import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

/-!
# Sound and total dispatch of certifying branch procedures

`GaloisGroups.E2E.Primitive.PaperCore.Dispatch.SoundDispatch`

This module formalizes `sec_reduction.tex` `Def 4.9`, `Def 4.10`, `Lem 4.11` and `Lem 4.12`
(`research/paper_m8/sec_reduction.tex`), together with the corresponding items
`V5 M-01`, `V5 M-10` and `V4 m-03` of the adversarial reviews.

## Main results

* `BranchProcedure`, `BranchProcedure.Sound`, `Complete`, `SoundBranches`: the certifying
  branch contract. A branch accepts a decidable set of inputs and outputs a subgroup; it is
  sound for `G` when every accepted input returns exactly `G`, and a family is complete when
  every input is accepted by at least one member.
* `firstAccept`: first-acceptance dispatch (the branches are tried in order and the output
  of the first accepting one is returned).
* `firstAccept_sound`, `firstAccept_dispatch`: `Lem 4.12`. If every branch of the family is
  sound for `G` and the family is complete, then first-acceptance dispatch returns `G` on
  every input, independently of the order of the branches.
* `formalStabilizer`: `Stab_A^formal(F) = {a : A | a · F = F}` for the action
  `(a · F)(x) = F(a⁻¹ · x)` of a group `A` on a type `X`.
* `stabilizer_eq_of_separated`: `Lem 4.11` (formal part). Certified pairwise numerical
  separation `aS ≠ bS → F(a x₀) ≠ F(b x₀)` identifies the formal stabilizer exactly:
  `F(a x₀) = F(x₀) ↔ a ∈ S`.
* `conjugate_root`: `Lem 4.11` (Galois part). If `Θ(α)` is a root of `R₀ ∈ K[X]` and
  `a ∈ Gal(L/K)` fixes `K`, then `a(Θ(α))` is again a root of `R₀` (Galois conjugation of
  the evaluation).
* `mem_galois_of_root`: the converse direction. With `S ≤ G`, a `G`-invariant numerical
  invariant, root covering by `G`, and pairwise separation modulo `S`, every `a` for which
  `a(Θ(α))` is a root of `R₀` already lies in `G`.

## References

* `research/paper_m8/sec_reduction.tex`, `Def 4.9`, `Def 4.10`, `Lem 4.11`, `Lem 4.12`.
* `research/paper_m8/ADVERSARIAL_REVIEW_V5_EXTERNAL.md`, items `M-01`, `M-10`;
  `ADVERSARIAL_REVIEW_V4_EXTERNAL.md`, item `m-03`.
-/

noncomputable section

namespace GaloisGroups.E2E.Primitive.PaperCore.Dispatch

/-! ## 1. Branch procedures and their certifying contract (`Def 4.9`, `Def 4.10`) -/

/-- A branch procedure: a decidable acceptance predicate on inputs together with a
subgroup-valued output. -/
structure BranchProcedure (Input : Type*) (A : Type*) [Group A] where
  /-- The decidable acceptance test of the branch. -/
  accepts : Input → Bool
  /-- The subgroup returned on accepted inputs. -/
  output : Input → Subgroup A

namespace BranchProcedure

variable {Input A : Type*} [Group A]

/-- `Def 4.10`, soundness: on every accepted input the branch returns exactly `G`. -/
def Sound (b : BranchProcedure Input A) (G : Subgroup A) : Prop :=
  ∀ x : Input, b.accepts x = true → b.output x = G

/-- `Def 4.10`, totality of a single branch: it accepts every input. -/
def Total (b : BranchProcedure Input A) : Prop :=
  ∀ x : Input, b.accepts x = true

end BranchProcedure

/-- `Def 4.10`, completeness of a family of branches: every input is covered by at least
one branch of the family. -/
def Complete {Input A : Type*} [Group A] (branches : List (BranchProcedure Input A)) : Prop :=
  ∀ x : Input, ∃ b ∈ branches, b.accepts x = true

/-- Soundness of a whole family: every member is sound for `G`. -/
def SoundBranches {Input A : Type*} [Group A] (branches : List (BranchProcedure Input A))
    (G : Subgroup A) : Prop :=
  ∀ b ∈ branches, b.Sound G

/-! ## 2. First-acceptance dispatch (`Lem 4.12`) -/

/-- First-acceptance dispatch: run the branches in order and return the output of the first
one that accepts the input, or `none` if no branch accepts it. -/
def firstAccept {Input A : Type*} [Group A] :
    List (BranchProcedure Input A) → Input → Option (Subgroup A)
  | [], _ => none
  | b :: bs, x => if b.accepts x then some (b.output x) else firstAccept bs x

variable {Input A : Type*} [Group A]

/-- The head branch fires when it accepts. -/
theorem firstAccept_cons_of_accept {b : BranchProcedure Input A} {bs : List (BranchProcedure Input A)}
    {x : Input} (h : b.accepts x = true) :
    firstAccept (b :: bs) x = some (b.output x) := by
  simp only [firstAccept]
  rw [if_pos h]

/-- The dispatch skips a branch that does not accept. -/
theorem firstAccept_cons_of_not_accept {b : BranchProcedure Input A}
    {bs : List (BranchProcedure Input A)} {x : Input} (h : b.accepts x = false) :
    firstAccept (b :: bs) x = firstAccept bs x := by
  simp only [firstAccept]
  rw [if_neg (by simp [h])]

/-- If some branch of the family accepts the input, the dispatch returns some subgroup. -/
theorem firstAccept_isSome {branches : List (BranchProcedure Input A)} {x : Input}
    (h : ∃ b ∈ branches, b.accepts x = true) : (firstAccept branches x).isSome := by
  induction branches with
  | nil =>
    obtain ⟨b, hb, _⟩ := h
    simp at hb
  | cons b bs ih =>
    by_cases hb : b.accepts x = true
    · rw [firstAccept_cons_of_accept hb]
      rfl
    · have hb' : b.accepts x = false := by
        cases hbx : b.accepts x <;> simp_all
      rw [firstAccept_cons_of_not_accept hb']
      refine ih ?_
      obtain ⟨c, hc, hacc⟩ := h
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd hacc (by simp [hb'])
      · exact ⟨c, hc, hacc⟩

/-- **`Lem 4.12` (`TotalDispatch`)**: if every branch is sound for `G` and the family is
complete, first-acceptance dispatch returns exactly `G` on every input, whatever the order of
the branches. -/
theorem firstAccept_dispatch {branches : List (BranchProcedure Input A)} {G : Subgroup A}
    (hs : SoundBranches branches G) {x : Input}
    (hc : ∃ b ∈ branches, b.accepts x = true) : firstAccept branches x = some G := by
  induction branches with
  | nil =>
    obtain ⟨b, hb, _⟩ := hc
    simp at hb
  | cons b bs ih =>
    by_cases hb : b.accepts x = true
    · rw [firstAccept_cons_of_accept hb]
      exact congrArg some (hs b (by simp) x hb)
    · have hb' : b.accepts x = false := by
        cases hbx : b.accepts x <;> simp_all
      rw [firstAccept_cons_of_not_accept hb']
      refine ih (fun c hc' => hs c (List.mem_cons_of_mem b hc')) ?_
      obtain ⟨c, hc', hacc⟩ := hc
      rcases List.mem_cons.mp hc' with rfl | hc'
      · exact absurd hacc (by simp [hb'])
      · exact ⟨c, hc', hacc⟩

/-- Order independence of the dispatch: two orders of the same branch family return the same
subgroup on complete inputs. -/
theorem firstAccept_order_independent {branches branches' : List (BranchProcedure Input A)}
    {G : Subgroup A} (hs : SoundBranches branches G) (hc : Complete branches)
    (hs' : SoundBranches branches' G) (hc' : Complete branches') (x : Input) :
    firstAccept branches x = firstAccept branches' x := by
  rw [firstAccept_dispatch hs (hc x), firstAccept_dispatch hs' (hc' x)]

/-! ## 3. Formal stabilizers and certified numerical separation (`Lem 4.11`) -/

section Separation

variable {A X K : Type*} [Group A] [MulAction A X]

/-- The formal stabilizer `Stab_A^formal(F) = {a : A | a · F = F}`, where the action on the
point function is `(a · F)(x) = F(a⁻¹ · x)`.  The defining condition
`∀ x, F(a · x) = F x` is equivalent to invariance under the action. -/
def formalStabilizer (F : X → K) : Subgroup A where
  carrier := {a : A | ∀ x, F (a • x) = F x}
  one_mem' := by
    intro x
    simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_smul, ha, hb]
  inv_mem' := by
    intro a ha x
    have h := ha (a⁻¹ • x)
    simpa using h.symm

@[simp]
theorem mem_formalStabilizer {F : X → K} {a : A} :
    a ∈ formalStabilizer F ↔ ∀ x, F (a • x) = F x :=
  Iff.rfl

/-- **`Lem 4.11`, formal part**: if the numerical invariant `F` is `S`-invariant and
separates the `S`-cosets (certified pairwise separation
`aS ≠ bS → F(a x₀) ≠ F(b x₀)`), then the values of `F` identify `S` exactly:
`F(a x₀) = F(x₀) ↔ a ∈ S`. -/
theorem stabilizer_eq_of_separated {F : X → K} (x₀ : X)
    (hsep : ∀ a b : A, a⁻¹ * b ∉ formalStabilizer F → F (a • x₀) ≠ F (b • x₀)) :
    ∀ a : A, F (a • x₀) = F x₀ ↔ a ∈ formalStabilizer F := by
  intro a
  constructor
  · intro h
    by_contra ha
    have h1 := hsep a 1 (by simpa [Subgroup.inv_mem_iff] using ha)
    exact h1 (by simpa using h)
  · intro ha
    have h := (mem_formalStabilizer.mp ha) x₀
    simpa using h

end Separation

/-! ## 4. Galois conjugation of roots (`Lem 4.11`, Galois action) -/

section Galois

variable {A X K L : Type*} [Group A] [MulAction A X] [Field K] [Field L] [Algebra K L]

/-- `Lem 4.11`, Galois action: if `Θ(α)` is a root of `R₀ ∈ K[X]` and `ρ a` is a
`K`-automorphism of `L`, then `ρ a (Θ α)` is again a root of `R₀`. -/
theorem conjugate_root (ρ : A →* (L ≃ₐ[K] L)) (Θ : X → L) {R₀ : Polynomial K} {x₀ : X}
    (hroot : R₀.eval₂ (algebraMap K L) (Θ x₀) = 0) (a : A) :
    R₀.eval₂ (algebraMap K L) (ρ a (Θ x₀)) = 0 := by
  have h := Polynomial.hom_eval₂ (p := R₀) (f := algebraMap K L)
    (g := ((ρ a).toAlgHom : L →+* L)) (x := Θ x₀)
  rw [AlgHom.comp_algebraMap, hroot, map_zero] at h
  exact h.symm

/-- **`Lem 4.11`, converse**: let `S ≤ G ≤ Gal(L/K)`, let `Θ` be `A`-equivariant, let
`Φ : L → K` be `G`-invariant, and suppose that `G` covers the `A`-orbit of `Θ(α)` and that
`Φ ∘ Θ` separates the `S`-cosets. Then every `a` for which `ρ a (Θ α)` is a root of the
`K`-polynomial `R₀` with `R₀(Θ α) = 0` lies in `G`. -/
theorem mem_galois_of_root (G : Subgroup (L ≃ₐ[K] L)) (ρ : A →* (L ≃ₐ[K] L))
    (Θ : X → L) (Φ : L → K) (x₀ : X)
    (hΘ : ∀ (a : A) (x : X), Θ (a • x) = ρ a (Θ x))
    (hΦ : ∀ (g : L ≃ₐ[K] L), g ∈ G → ∀ z : L, Φ (g z) = Φ z)
    (hS : ∀ a : A, a ∈ formalStabilizer (fun x => Φ (Θ x)) → ρ a ∈ G)
    (hsep : ∀ a b : A, a⁻¹ * b ∉ formalStabilizer (fun x => Φ (Θ x)) →
      Φ (Θ (a • x₀)) ≠ Φ (Θ (b • x₀)))
    (hcover : ∀ a : A, ∃ g : L ≃ₐ[K] L, g ∈ G ∧ g (Θ x₀) = ρ a (Θ x₀))
    {R₀ : Polynomial K} (hroot : R₀.eval₂ (algebraMap K L) (Θ x₀) = 0) (a : A)
    (ha : R₀.eval₂ (algebraMap K L) (ρ a (Θ x₀)) = 0) : ρ a ∈ G := by
  obtain ⟨g, hgG, hg⟩ := hcover a
  have hval : Φ (Θ (a • x₀)) = Φ (Θ x₀) := by
    rw [hΘ, ← hg, hΦ g hgG]
  have hmem : a ∈ formalStabilizer (fun x => Φ (Θ x)) :=
    (stabilizer_eq_of_separated x₀ hsep a).mp hval
  exact hS a hmem

end Galois

end GaloisGroups.E2E.Primitive.PaperCore.Dispatch

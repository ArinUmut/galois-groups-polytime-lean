import GaloisGroups.E2E.Main.Recognition
import GaloisGroups.E2E.NumberTheoryProg.P49Prog
import GaloisGroups.E2E.OuterSubs.PolyClosure

/-!
# The model program: recognition plus a computable field part

`modelMain f a` runs the recognition `recogMain f a` (`Geometry.recogProg` on the orbit programs of
WP-1b) and returns the model built from its output `(gS, gA)` by `modelOf`:

* `sGens := gS`, the generators of the socle `S` returned by the recognition;
* the modulus `e` and the field part `ψ` are computed from the group `A = ⟨gA⟩` alone, by a search
  over `z₁, z₀ ∈ A`: `A₁ := ⟨gS, z₁⟩` must be normal in `A` and `A = ⟨A₁, z₀⟩`; then `e` is the
  index of `A₁` in `⟨A₁, z₀⟩` and `ψ x` is the least `j ∈ [0,e)` with `x z₀^{-j} ∈ A₁`.
  For the classical families `A₁` is the linear part (`PGL`, `AGL`, `AGSp`) and `z₀` a field
  automorphism, so `A₁/S` and `A/A₁` are cyclic.

Membership in the generated subgroups is decided by `memGenP` (`PolyClosure.lean`), the
Schreier–Sims order test: `x ∈ ⟨gens⟩` iff `groupOrder n (x :: gens) = groupOrder n gens`.

Uncharged local steps: `modelCandidates gA` has `1 + 2|gA| + 4|gA|²` elements
(`length_modelCandidates`); `memGenP` and `modOrderP` are two Schreier–Sims order computations
(`cost_memGenP`, `cost_modOrderP`); `normCheck` scans `|gA| · |gS|` memberships, `genCheck` scans
`|gA|`, and `psiIdx` scans the `e` cosets of `A₁` in `⟨A₁,z₀⟩`, each step one membership. At the
inputs of the contract `e` is the degree of the residue field over `𝔽_p` (the index of the linear
part in its ΓL-extension), so `e ≤ log₂ n`; the local work is polynomial in `n`, `|gS|`, `|gA|` and
`inSize f a`. No step lists a group, enumerates permutations or builds words.
-/

open Polynomial Equiv

namespace GaloisGroups.E2E.OuterSubs

open GaloisGroups.E2E GaloisGroups.E2E.NumberTheoryProg

variable {n : ℕ}

/-- The least `j ≤ n` with `p j = true`, or `none`. -/
def firstTrue (p : ℕ → Bool) : ℕ → Option ℕ
  | 0 => if p 0 = true then some 0 else none
  | n + 1 => if p 0 = true then some 0 else (firstTrue (fun k => p (k + 1)) n).map (fun j => j + 1)

/-- The search of `psiFun`: the least `j ∈ [0,e)` with `x z₀^{-j} ∈ A₁`. -/
def psiIdx (A1 : List (Equiv.Perm (Fin n))) (z : Equiv.Perm (Fin n)) (e : ℕ)
    (x : Equiv.Perm (Fin n)) : Option ℕ :=
  firstTrue (fun j => memGenP A1 (x * (z ^ j)⁻¹)) (e - 1)

/-- The field part: the least `j ∈ [0,e)` with `x z₀^{-j} ∈ A₁`, or `0` if there is none. -/
def psiFun (A1 : List (Equiv.Perm (Fin n))) (z : Equiv.Perm (Fin n)) (e : ℕ)
    (x : Equiv.Perm (Fin n)) : ZMod e :=
  (psiIdx A1 z e x).elim 0 fun j => (j : ZMod e)

/-- `A₁ = ⟨gS, z₁⟩` is normal in `A = ⟨gA⟩` (checked on generators). -/
def normCheck (gS gA : List (Equiv.Perm (Fin n))) (z1 : Equiv.Perm (Fin n)) : Bool :=
  gA.all fun a => (gS ++ [z1]).all fun g => memGenP (gS ++ [z1]) (a * g * a⁻¹)

/-- `A = ⟨gS, z₁, z₀⟩` (checked on the generators of `A`). -/
def genCheck (gS gA : List (Equiv.Perm (Fin n))) (z1 z0 : Equiv.Perm (Fin n)) : Bool :=
  gA.all fun g => memGenP (gS ++ [z1, z0]) g

/-- The first admissible pair `(z₁, z₀)` gives the model; `none` if there is none. -/
def findModel (gS gA : List (Equiv.Perm (Fin n))) : Option (OuterModel n) :=
  (modelCandidates gA).findSome? fun z1 =>
    if normCheck gS gA z1 then
      (modelCandidates gA).findSome? fun z0 =>
        let e := modOrderP (gS ++ [z1]) z0
        if 0 < e && genCheck gS gA z1 z0 then
          some ⟨gS, e, psiFun (gS ++ [z1]) z0 e⟩
        else none
    else none

/-- The model data attached to the recognition output. -/
def modelOf (gS gA : List (Equiv.Perm (Fin n))) : OuterModel n :=
  (findModel gS gA).getD ⟨[], 1, fun _ => 0⟩

/-- **The model program**: the recognition followed by the field-part search.

Uncharged local steps: the candidate list `modelCandidates gA` has `1 + 2|gA| + 4|gA|²` elements
(`length_modelCandidates`), and `memGenP`, `modOrderP`, `normCheck`, `genCheck`, `psiIdx`, `psiFun`
are polynomial in `n`, `|gS|`, `|gA|` and the input size (see the file docstring); the total local
work is polynomial in `inSize f a`. -/
def modelMain (f : ℤ[X]) (a : List (ℚ × ℚ)) : GProg (Option (OuterModel f.natDegree)) := do
  let r ← recogMain f a
  match r with
  | none => pure none
  | some (gS, gA) => pure (some (modelOf gS gA))

end GaloisGroups.E2E.OuterSubs

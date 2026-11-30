import Lean

/-!
# The computability audit: `#assert_computable`

`Prog.pure` accepts every Lean term, so a contract of the form
`∃ prog, ∀ O, Level0Spec O → correct ∧ cost ≤ bound` is met by a program that asks no query and
returns the answer by choice, at cost `0`. The E2E development therefore states its algorithmic
results about named programs and audits them:

1. every algorithm is a definition accepted by the compiler, hence a genuine algorithm;
2. oracle calls and loop steps are counted by `Prog.cost`, as in `E2E.Interface.Prog`;
3. local computation between two queries is real but uncharged, and each program lists its
   uncharged local steps in its docstring.

`#assert_computable n₁ n₂ …` checks point 1 for each `nᵢ` and fails otherwise. It accepts `n` when

* `n` is a definition (`def`, `abbrev`, `instance`; a `partial def` is accepted as well),
* `n` is not tagged `noncomputable` (neither `n` nor its auxiliary `n._unsafe_rec`, which carries
  the code of a recursive definition),
* the compiler produced code for `n` (an IR declaration exists),
* no definition outside the libraries (Lean, Std, Mathlib, Batteries, …) reachable from the body of
  `n` carries `@[implemented_by]` or `@[extern]`, except the implementations that Lean generates
  itself (the `_unsafe_rec` code of a `partial def`, and `I.ctorIdx._impl` for the constructor
  index of an inductive type `I`), and
* no such definition contains `sorryAx` (an explicit `sorry`, or the placeholder that Lean inserts
  after an elaboration error, which the compiler accepts).

A computable definition can refer to noncomputable constants only in computationally irrelevant
positions (types, proofs, erased arguments); the compiler rejects every other use. So checking the
final named programs covers everything they call. Definitions in a `noncomputable section` are
compiled when possible and silently tagged `noncomputable` otherwise; the audit is the way to tell
which case occurred. The last two conditions close the escape hatches from this rule: an
`@[implemented_by]` attribute replaces the code of a definition by arbitrary other code, and a
`sorry` compiles to a runtime error.

On failure the error lists the noncomputable constants in the body of `n` and the compiler's
message on a fresh copy of the definition, which names the first offending constant. The list also
contains constants in types and proofs, which the compiler ignores; the compiler's message is the
authoritative one.
`#explain_noncomputable n` follows these culprits through the definitions of the project down to
the constants that are noncomputable by themselves (library constants, or project definitions whose
own culprit is a library constant), and prints the chain.

## Writing programs that compile

A program is a `def` returning `GProg α` whose pure parts are computable. In practice:

* Data. Use `Bool`, `ℕ`, `ℤ`, `ℚ`, `Fin n`, `Option`, products, `List`, `Array`, structures and
  inductive types built from these, `Fin t ↪ Fin n`, and `Equiv.Perm (Fin n)` built by
  `Equiv.swap`, `List.formPerm`, composition, inverses and `Equiv.permCongr`/`finCongr` along
  computable equivalences. Real and complex numbers (`ℝ`, `ℂ`) stay out of code by convention:
  their arithmetic compiles (Mathlib represents them by Cauchy sequences, so `x + 1 : ℝ` passes
  the audit), but every comparison and equality test on them is classical, and the work of an
  operation is not bounded by any bit size; approximations are pairs in `ℚ × ℚ`. Values of
  `ℤ[X]`, `MvPolynomial`, `Finsupp`, `Finset`/`Multiset` coming from queries can be passed on to
  other queries, but arithmetic on `Polynomial`/`MvPolynomial` and `Finsupp` is noncomputable in
  Mathlib; compute with coefficient lists (`List ℤ`, `List ℚ`) or straight-line programs
  (`E2E.Interface.SLP`) instead, and interpret them in proofs only.
* Enumeration. `List.range`, `List.finRange`, `List.flatMap`, `List.filter`, `List.mergeSort` are
  computable, and so is `Fintype.card` of a type with a computable `Fintype` instance
  (`Fintype.card (Perm (Fin n))`). `Finset.toList`, `Multiset.toList` (hence
  `Finset.univ.toList`), `Nat.card`, `Set.toFinset` of a set without decidable membership, and
  `Finset.filter` by a predicate decided classically are not.
* Case splits. Every `if`/`match` on a proposition needs a computable `Decidable` instance:
  decide over lists (`List.all`, `List.any`, `∀ x ∈ l, …` with `List.decidableBAll`), bounded
  natural numbers and `Fin n` (`Nat.decidableBallLT`, `Fintype.decidableForallFintype`), equality
  on `ℕ`, `ℤ`, `ℚ`, `Fin n`, lists of these. Do not `open Classical` or `open scoped Classical` in a
  section that contains programs: a proposition without an instance then silently gets
  `Classical.propDecidable` and the program becomes noncomputable. A test that is naturally a
  proposition about an oracle answer (`∃ e : Γ ≃g …, …`) is replaced by a Boolean check of the
  answer, with a lemma that the check is equivalent to the proposition on valid answers.
* Choice. No `Classical.choose`, `Exists.choose`, `Classical.choice`, `Classical.epsilon`,
  `Function.invFun`, `Nonempty.some` and no `noncomputable def` in code positions. A witness that a
  proof would supply is computed by a search (`List.find?`) and checked.
* Proofs inside data (`⟨k % n, Nat.mod_lt _ h⟩`, subtypes, `Fin` literals with bounds) are fine:
  proofs are erased.
* Keep programs outside `noncomputable section`, or check them with `#assert_computable`; a program
  that should compile and does not is then reported where it is defined.

## Listing the uncharged local steps

Every program's docstring ends with a paragraph `Uncharged local steps:` followed by a list with one
item per kind of local computation between queries. Each item names the operation, where it occurs,
and a bound on its work in terms of the inputs and of the answers it reads, for example

```
Uncharged local steps:
* `complTable o4 z₀ z₁ z₂ w₀` (step 3): a search of the orbit list `o4`, once per triple;
  `O(|o4| · n)` comparisons of labels.
* `aglGens`: forming `2d + 2` permutation tables of size `n`.
* the `if` of step 2 on the Boolean answers of `giant`: constant.
```

A program without local steps beyond pattern matching on answers and forming tuples writes
`Uncharged local steps: constant-size bookkeeping only.` Loops over lists of non-constant length go
through `stepAll`, `stepsP` or another loop that asks one `prim .step` per iteration, so that the
number of iterations is charged.
-/

namespace GaloisGroups.E2E.Computable

open Lean Elab Command

/-- Module roots of the libraries the project builds on; their definitions are trusted. -/
def libraryRoots : List Name :=
  [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
    `LeanSearchClient, `ImportGraph]

/-- `n` is declared in a library module. -/
def isLibraryConst (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    match env.allImportedModuleNames[idx.toNat]? with
    | some m => libraryRoots.contains m.getRoot
    | none => false
  | none => false

/-- `n` or its auxiliary `n._unsafe_rec` is tagged `noncomputable`, and `n` has no `@[extern]` or
`@[implemented_by]` code (the compiler accepts references to those). -/
def markedNoncomputable (env : Environment) (n : Name) : Bool :=
  (isNoncomputable env n || isNoncomputable env (Compiler.mkUnsafeRecName n)) &&
    !isExtern env n && (Compiler.getImplementedBy? env n).isNone

/-- The compiler produced an IR declaration for `n`. -/
def hasCode (env : Environment) (n : Name) : Bool :=
  (IR.findEnvDecl env n).isSome

/-- The constants occurring in the body of the definition `n`. -/
def bodyConsts (env : Environment) (n : Name) : Array Name :=
  match env.find? n with
  | some ci => ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
  | none => #[]

/-- The noncomputable constants occurring in the body of `n`. -/
def noncomputableDeps (env : Environment) (n : Name) : Array Name :=
  (bodyConsts env n).filter fun c => c != n && markedNoncomputable env c

/-- The definitions outside the libraries reachable from `n` through bodies of definitions
(theorem bodies are not entered: proofs are erased). -/
partial def projectClosure (env : Environment) (n : Name) : Array Name :=
  (go {} [n]).toArray
where
  go (seen : NameSet) : List Name → NameSet
    | [] => seen
    | c :: rest =>
      if seen.contains c || isLibraryConst env c then go seen rest
      else
        match env.find? c with
        | some (.defnInfo _) | some (.opaqueInfo _) =>
          go (seen.insert c) ((bodyConsts env c).toList ++ rest)
        | _ => go seen rest

/-- `c = I.ctorIdx` for an inductive type `I` and `impl = I.ctorIdx._impl`: the constructor index
that Lean generates for every inductive type, with the implementation it generates. -/
def isGeneratedCtorIdx (env : Environment) (c impl : Name) : Bool :=
  match c with
  | .str I "ctorIdx" => (match env.find? I with | some (.inductInfo _) => true | _ => false) &&
      impl == Name.str c "_impl"
  | _ => false

/-- A definition outside the libraries, reachable from `n`, whose code is replaced by other code. -/
def codeOverride? (env : Environment) (n : Name) : Option (Name × Name) :=
  (projectClosure env n).findSome? fun c =>
    match Compiler.getImplementedBy? env c with
    | some impl =>
      if impl == Compiler.mkUnsafeRecName c || isGeneratedCtorIdx env c impl then none
      else some (c, impl)
    | none => if isExtern env c then some (c, `extern) else none

/-- A definition outside the libraries, reachable from `n`, whose body contains `sorryAx` (an
explicit `sorry` or an elaboration error). -/
def sorryUse? (env : Environment) (n : Name) : Option Name :=
  (projectClosure env n).find? fun c => (bodyConsts env c).contains ``sorryAx

/-- Compile a fresh copy of the definition `n` and return the compiler's error message, if any.
The environment is left unchanged. -/
def copyCompileError? (n : Name) : CoreM (Option String) := do
  let some (.defnInfo d) := (← getEnv).find? n | return none
  withoutModifyingEnv do
    withOptions (fun o => (Elab.async.set o false).setBool `pp.fullNames true) do
      let copy := n ++ `_assert_computable_copy
      try
        addDecl (.defnDecl { d with name := copy, all := [copy] })
        compileDecls #[copy]
        return none
      catch e =>
        return some (← e.toMessageData.toString)

/-- `none` if `n` passes the audit, otherwise the reason. -/
def auditFailure? (n : Name) : CoreM (Option MessageData) := do
  let env ← getEnv
  let some ci := env.find? n | return some m!"unknown constant {n}"
  match ci with
  | .defnInfo _ | .opaqueInfo _ => pure ()
  | _ => return some m!"{n} is not a definition"
  let reason? : Option MessageData :=
    if markedNoncomputable env n then some m!"it is tagged noncomputable"
    else if !hasCode env n then some m!"the compiler produced no code for it"
    else match codeOverride? env n with
      | some (c, impl) => some m!"its code reaches {c}, whose code is replaced by {impl}"
      | none => match sorryUse? env n with
        | some c => some m!"its code reaches {c}, whose body contains sorryAx"
        | none => none
  let some reason := reason? | return none
  if markedNoncomputable env n || !hasCode env n then
    let deps := noncomputableDeps env n
    let depsMsg : MessageData :=
      if deps.isEmpty then m!"none" else MessageData.joinSep (deps.toList.map fun c => m!"{c}") ", "
    let compMsg : MessageData :=
      match ← copyCompileError? n with
      | some s => m!"{s}"
      | none => m!"a copy of the definition compiles"
    return some m!"{n} is not computable: {reason}.\n\
      noncomputable constants in its body: {depsMsg}\n\
      compiler on a copy of the definition: {compMsg}"
  else
    return some m!"{n} is not computable: {reason}."

/-- `#assert_computable n₁ n₂ …` fails unless every `nᵢ` is a definition that the compiler
accepted (see the module docstring for the exact conditions). -/
syntax (name := assertComputable) "#assert_computable" (ppSpace colGt ident)+ : command

@[command_elab assertComputable] def elabAssertComputable : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    match ← liftCoreM (auditFailure? n) with
    | none => logInfoAt id m!"{n} is computable"
    | some msg => logErrorAt id msg

/-- The culprit of a noncomputable definition: the first noncomputable constant of its body that
the compiler names on a copy, or the noncomputable constants of its body. -/
def culprits (n : Name) : CoreM (Array Name × Option String) := do
  let env ← getEnv
  let deps := noncomputableDeps env n
  let err ← copyCompileError? n
  match err with
  | some s =>
    match deps.find? fun c => (s.splitOn s!"'{c}'").length > 1 with
    | some c => return (#[c], err)
    | none => return (deps, err)
  | none => return (if markedNoncomputable env n then deps else #[], err)

/-- Follow the culprits of `n` through the project's definitions. -/
partial def explainChain (n : Name) (depth : Nat) (seen : NameSet) :
    CoreM (NameSet × Array MessageData) := do
  if seen.contains n || depth > 40 then return (seen, #[])
  let seen := seen.insert n
  let env ← getEnv
  let indent := String.ofList (List.replicate (2 * depth) ' ')
  if isLibraryConst env n then
    return (seen, #[m!"{indent}{n} (library, noncomputable)"])
  let (cs, err) ← culprits n
  let head : MessageData :=
    match err with
    | some s => m!"{indent}{n}: {s}"
    | none =>
      if markedNoncomputable env n then m!"{indent}{n}: tagged noncomputable"
      else m!"{indent}{n}: compiles"
  let mut out := #[head]
  let mut seen := seen
  for c in cs do
    let (seen', lines) ← explainChain c (depth + 1) seen
    seen := seen'
    out := out ++ lines
  return (seen, out)

/-- `#explain_noncomputable n` prints the chain of noncomputable dependencies of `n` that the
compiler reports, down to the constants that are noncomputable by themselves. -/
syntax (name := explainNoncomputable) "#explain_noncomputable" (ppSpace colGt ident)+ : command

@[command_elab explainNoncomputable] def elabExplainNoncomputable : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    let (_, lines) ← liftCoreM (explainChain n 0 {})
    logInfoAt id (MessageData.joinSep lines.toList "\n")

end GaloisGroups.E2E.Computable

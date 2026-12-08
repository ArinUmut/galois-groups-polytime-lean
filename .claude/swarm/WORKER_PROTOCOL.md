# Swarm Worker Protocol (`galois-groups-polytime-lean`)

Binding for every `swarm-*` worker. The orchestrator's brief names your member name `<name>` and the
run directory `<run>`; substitute them below. All paths are relative to
`C:\Users\user\source\galois-groups-polytime-lean`.

## Shell

Use the PowerShell tool for every command. Git Bash on this machine has the mandatory-ASLR fork fault
(builtins run, every external program exits 127). `python` is Python 3.11.

## Ownership

You may create or edit a file only if your lock covers it. Before the first edit of each file:

```powershell
python .claude/swarm/swarm_ctl.py owner <run> <path> --expect <name>
```

Exit 0 means the file is yours. A non-zero exit means another member owns it or nobody does: do not
edit it; post `@orch need lock <path> (<reason>)` and continue with what you own. Reading any file is
always allowed.

## Lean checks

Every Lean run goes through the shared OS-mutex script, which caps concurrency at two `lean`
processes (each loads Mathlib, about 8.8 GB commit), sets `LEAN_NUM_THREADS=2`, and kills the whole
process tree on timeout. Never call `lake` or `lean` directly.

```powershell
# check one file (shared slot, default timeout 240 s)
pwsh -NoProfile -File C:\Users\user\source\grm-factor-lean\research\tools\galois_lean_locked.ps1 GaloisGroups\E2E\Primitive\Foo.lean
# larger file
pwsh -NoProfile -File C:\Users\user\source\grm-factor-lean\research\tools\galois_lean_locked.ps1 -RunTimeoutSeconds 420 GaloisGroups\E2E\Primitive\Foo.lean
# emit .olean for a module you own so that dependants can import it (exclusive)
pwsh -NoProfile -File C:\Users\user\source\grm-factor-lean\research\tools\galois_lean_locked.ps1 -Build GaloisGroups.E2E.Primitive.Foo
```

The script prints `EXIT=<code> ELAPSED=<s>` and, if it queued, `LOCK_WAITED=<s>`. A file check reads
the `.olean` of its imports, so after changing a module that another of your files imports, run the
`-Build` form for that module first. Run `-Build` only on modules you own or that the brief tells you
to build.

Each run reports up to 500 errors. Fix all of them in one editing pass before checking again.

## Lean rules

- Zero `sorry`, `admit`, `axiom`, `native_decide`. `CheckAxioms.lean` accepts only
  `[propext, Classical.choice, Quot.sound]`.
- Reuse first. Before defining a helper (finite fields, linear algebra, RREF, orbits, BSGS, number
  theory, permutation groups, resolvents, cost lemmas), search the repository with Grep for an existing
  definition and import it. Private copies under new prefixes are forbidden.
- Do not change `LiteratureExt.lean`, `Spec.lean`, `Interface/`, or the fields of `Literature`,
  `PrimitiveLiterature`, `Level0Spec`; they are the zero-smuggling boundary.
- New hypotheses about mathematics enter only as fields already present in those structures. A branch
  theorem whose statement needs a new literature fact is a blocker: post it, do not add an assumption.
- `maxHeartbeats` at most 1,000,000 per declaration (`set_option maxHeartbeats N in`), never
  file-wide above 400,000. On a timeout, find the slow term with `set_option diagnostics true` and fix
  it (deep `let` chains, `by_cases ... <;> simp` explosions, large `decide`).
- Files of 400 to 1,000 lines, hard cap 1,500. New leaf files import the specific modules they need,
  not `import Mathlib`.
- Computable programs that the brief marks as such must pass `#assert_computable`.
- Docstrings and comments: precise and brief, standard terminology, no filler or hype words.

## Board

```powershell
python .claude/swarm/swarm_ctl.py post <run> --from <name> --text "@orch <message>"
python .claude/swarm/swarm_ctl.py read <run> --for <name> --since <seq>
```

Post when you start, at each milestone (a file checks clean, a lemma closes), and on any blocker.
Members silent for 20 minutes are flagged `STALLED` in `status`. Keep posts to one or two lines; put
the first error message verbatim in blocker posts.

## Escalation

After three consecutive checks of the same file that do not reduce the error count, stop and post
`@orch BLOCKED <file>: <first error, verbatim>`. Do not weaken a statement, add a hypothesis, or insert
`sorry` to make progress.

## Git

Do not run `git add`, `git commit`, `git stash`, `git checkout`, or `git push`. The orchestrator commits
verified batches.

## Final reply

End with a short report: files created or changed (with line counts), the last check command per file
with its `EXIT=` line, the result of
`Select-String -Path <files> -Pattern '\bsorry\b|\badmit\b|^axiom |native_decide'`, and open issues.

# Mission: E2E Lean 4 Formalization of Complete Unconditional FP Closure for Finite Primitive Galois Groups

## User Directive (Quoted Verbatim)
> "E2E leane devam etsin yeni tamamını FP yapan şey için
> ilk antigraviy deki /swarma benzer bişeyi oluştursun claude code de
> ondan sonra onla implement etsin
> max sayısı 12
> 4 tane subagent modeli seçebilir(haiku high, haiku xhigh, haiku max, sonnet high)
> ağırlıkla haiku high/xhigh seçsin, orkestratörde sonnet high olsun"

## Phase 1 Baseline Already Scaffolded (Audit, Refine if Needed, & Live-Verify First)
Inside this repository (`C:\Users\user\source\galois-groups-polytime-lean`), an initial Antigravity-style `/swarm` harness has been scaffolded and unit-tested:
- `.claude/swarm/swarm_ctl.py` and `.claude/swarm/test_swarm_ctl.py`: shared sequence-numbered append-only message board (`board.jsonl`), roster (`roster.json`), hard cap `max_members = 12`, strict 4-tier allowlist (`haiku-high`, `haiku-xhigh`, `haiku-max`, `sonnet-high`), mandatory `sonnet-high` orchestrator, tier-balance warning favoring `haiku-high`/`haiku-xhigh`, exclusive file locks, and `lake-lock` mutex for serialized `lake build`.
- `.claude/agents/`: `swarm-orchestrator.md` (`sonnet-high`), `swarm-haiku-high.md`, `swarm-haiku-xhigh.md`, `swarm-haiku-max.md`, `swarm-sonnet-high.md`.
- `.claude/skills/swarm/SKILL.md`: protocol reference.

**Your first step in Phase 1:**
1. Verify that Claude Code's `Agent` tool discovers all 5 project agents (`swarm-orchestrator`, `swarm-haiku-high`, `swarm-haiku-xhigh`, `swarm-haiku-max`, `swarm-sonnet-high`) and respects their `model` + `effort` frontmatter cleanly. Refine `.claude/swarm/swarm_ctl.py` or `.claude/agents/*.md` if any Claude Code feature (such as `SendMessage` wakeups, `TeamCreate`, worktree handling, or stall monitoring) makes the `/swarm` implementation even stronger and more faithful to Antigravity's `/swarm`.
2. Run `python .claude/swarm/test_swarm_ctl.py` and a live 1-step smoke handshake with `swarm-orchestrator` (`sonnet-high`) + `swarm-haiku-high` to confirm end-to-end swarm operation.
3. Make a clean local commit for the verified Phase 1 `.claude/` swarm harness (do NOT commit `.claude/swarm/runs/` or `research/m8_closure/`; zero `Co-Authored-By`; never `git push`).

## Phase 2: Implement E2E Lean 4 for 100%-FP Primitive Galois Closure Using the Swarm

### Authoritative Mathematical Sources (Local Read-Only Copies in `research/m8_closure/`)
All complete proofs closing **100% of finite primitive Galois groups** in unconditional deterministic Chebotarev-free polynomial time (`FP`) under `CFSG` alone (zero `QRH`, zero `ZPP`, zero `BQP`, zero unproven conjectures) are copied into `research/m8_closure/`:
- `research/m8_closure/M8_Primitive_FP_Closure.md` (main closure note: Route I Levi-complement Mellin resolvent `R_V(X)` / `R_{V_1^l}(X)`, Route II depth-3 semi-invariant PIT-bypass, all 10 upstream glue repairs, all 8 O'Nan–Scott types, uniform `O(n^{144} s^3)` deterministic bit complexity)
- `research/m8_closure/Primitive_P_closure.md` (updated master table + hardened Theorem 1.1)
- `research/m8_closure/Primitive_P.md`
- Upstream repaired notes: `M2_TheoremB4_PA_HA.md`, `M3_GlobalInvariants_and_Flags.md`, `M4_Omega2f_Circuits.md`, `M4_Gap4_PSU_Alignment.md`, `O2_GiantCoreTree.md`, `G7_p2.md`, `K_N0.md`, `P3_coord.md`

### Current Lean 4 Repository Baseline (`C:\Users\user\source\galois-groups-polytime-lean`, branch `main`)
1. **Inspect existing untracked in-progress Lean files first!** There are verified/untracked Lean modules already in `GaloisGroups/E2E/Primitive/` (including `CoverageHA.lean`, `CoveragePA.lean`, `CoverageAS.lean`, `PhaseC_HA/F3Cl*`, `PhaseD_AS/G4Outer/*`, `WreathLift/*`). Audit what builds cleanly with `0` `sorry` and commit verified baseline work rather than rewriting it from scratch.
2. **Read core E2E entrypoints:**
   - `E2E.md`, `E2E_PRIMITIVE.md`, `CheckAxioms.lean`, `CheckComputable.lean`
   - `GaloisGroups/E2E/Primitive/Main/Coverage.lean`
   - `GaloisGroups/E2E/Primitive/Main/QRHFree.lean`
   - `GaloisGroups/E2E/Primitive/Main/TheoremAWrapper.lean`
   - `GaloisGroups/E2E/Primitive/Cost.lean`
3. **Target E2E Goal:**
   - Wire all proved O'Nan–Scott branches (`HA`, `PA`, `AS`, `HS`, `SD`, `TW`, `HC`, `CD`, plus the new Chebotarev-free deterministic Route I Levi-complement Mellin resolvent & Route II / upstream glue fixes from `research/m8_closure/M8_Primitive_FP_Closure.md`) into `Main/QRHFree.lean`, `Main/Coverage.lean`, `Cost.lean`, and `Main/TheoremAWrapper.lean`.
   - Eliminate `UncoveredPrimitive` and `QRH` dependencies completely so the final E2E theorem proves deterministic polynomial-time (`FP`) computation for **100% of finite primitive Galois groups** cleanly under `CFSG` / published literature interface, with **zero `sorry`**, **zero custom `axiom`s**, green `lake build`, green `CheckAxioms.lean`, and green `CheckComputable.lean`.

### Swarm Execution Discipline
- Initialize a swarm run via `python .claude/swarm/swarm_ctl.py init .claude/swarm/runs/e2e_primitive_fp --title "E2E Lean 4 Primitive FP Closure" --max-members 12`.
- Register and run the **`sonnet-high` orchestrator** (`swarm-orchestrator`) to coordinate up to `11` parallel workers (`<= 12` total active members).
- Select **predominantly `haiku-high` and `haiku-xhigh`** for workers; escalate to `haiku-max` for hard single-module proofs and `sonnet-high` only for hard multi-module architecture or deadlocks. Never spawn Opus subagents.
- Enforce disjoint `.lean` file locks via `swarm_ctl.py`, run `lake env lean <file>` per worker, serialize `lake build` via `swarm_ctl.py lake-lock` (or one dedicated verifier worker), and make regular small verified local git commits (zero `Co-Authored-By`, never `git push`).

Begin Phase 1 immediately and proceed seamlessly into Phase 2!

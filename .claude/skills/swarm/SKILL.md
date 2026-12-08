---
name: swarm
description: Antigravity-style /swarm multi-agent coordination skill for Claude Code (max 12 active members, 4 allowed tiers haiku-high/haiku-xhigh/haiku-max/sonnet-high, sonnet-high orchestrator, shared sequence-numbered board, exclusive file locks, serialized lake builds).
---

# Claude Code `/swarm` Protocol

`/swarm` runs a team of Claude Code subagents on one repository: a `sonnet-high` orchestrator
coordinates at most 11 workers through a shared append-only board, exclusive file locks, and the
shared Lean build lock. State lives in `.claude/swarm/runs/<run_id>/` (`roster.json`, `board.jsonl`,
`.swarm.lock`); this directory is not committed.

## Components

| Component | Path | Role |
|---|---|---|
| Controller | `.claude/swarm/swarm_ctl.py` | roster, board, file locks, tier policy, cap 12 |
| Tests | `.claude/swarm/test_swarm_ctl.py` | cap and tiers, 24-way concurrent posts, lock reassignment |
| Worker protocol | `.claude/swarm/WORKER_PROTOCOL.md` | binding rules for every worker |
| Agents | `.claude/agents/swarm-*.md` | orchestrator and the four worker tiers |
| Lean lock | `C:\Users\user\source\grm-factor-lean\research\tools\galois_lean_locked.ps1` | two shared check slots, exclusive `-Build`, timeouts |

## Tiers

| Tier | Agent type | Model | Effort | Use |
|---|---|---|---|---|
| `haiku-high` | `swarm-haiku-high` | `claude-haiku-5-5` | high | default worker |
| `haiku-xhigh` | `swarm-haiku-xhigh` | `claude-haiku-5-5` | xhigh | default worker, moderate proofs |
| `haiku-max` | `swarm-haiku-max` | `claude-haiku-5-5` | max | hard single-module proofs |
| `sonnet-high` | `swarm-sonnet-high` | `claude-sonnet-5-5` | high | multi-module design, deadlocks |
| orchestrator | `swarm-orchestrator` | `claude-sonnet-5-5` | high | coordination only |

The model and effort of each agent type come from its frontmatter; the Agent tool call passes
neither. Verified on 2026-12-08 from the subagent transcripts (`message.model` and `effort` fields)
for all five agent types, and a `swarm-orchestrator` subagent spawned a `swarm-haiku-high` worker
through its own Agent tool.

## Starting a run

```powershell
python .claude/swarm/swarm_ctl.py init .claude/swarm/runs/<run_id> --title "<title>" --max-members 12
```

Then launch one `swarm-orchestrator` subagent whose brief contains the run directory and the work
plan. The orchestrator registers itself (`add ... --role orchestrator --tier sonnet-high`), registers
each worker with its locks before launching it, launches workers in parallel waves, verifies their
results, and commits verified batches. Command syntax: `.claude/agents/swarm-orchestrator.md`.

## Invariants enforced by `swarm_ctl.py`

- At most 12 active (non-killed) members; `init --max-members` above 12 is refused.
- Tiers restricted to the four above; the orchestrator must be `sonnet-high`.
- File and directory locks of live members never overlap; `kill` / `task-done` releases them; `locks`
  moves them between live members.
- Async rolling-slot DAG (`tasks.json`, `task-add`, `task-start`, `task-done`, `ready`, `wait-next`):
  workers run with `run_in_background: true` while the orchestrator stays alive in a `wait-next` event
  loop, immediately retiring each finished worker and backfilling its freed slot without waiting for
  stragglers. `STEERING_NOTICE` and `ASYNC_IDLE_SLOTS` surface automatically on ledger/board commands.
- All commands on a run hold an OS byte-range lock on `.swarm.lock`, so board sequence numbers stay
  unique under concurrent posts.
- `init` refuses to reset an existing run without `--force`.
- `status` flags working members silent for `--stale-minutes` (default 20) as `STALLED`.

`lake-lock acquire|release` records which member runs a full build, for visibility on the board; the
mutual exclusion itself comes from `galois_lean_locked.ps1`.

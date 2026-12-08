#!/usr/bin/env python3
"""Antigravity-style /swarm board, roster, lock, and tier-policy controller for Claude Code."""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import json
import os
import re
import sys
import tempfile
import time
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Iterator

if os.name == "nt":
    import msvcrt
else:
    import fcntl

MAX_ALLOWED_MEMBERS = 12
ALLOWED_TIERS = {
    "haiku-high": ("claude-haiku-5-5", "high", "swarm-haiku-high"),
    "haiku-xhigh": ("claude-haiku-5-5", "xhigh", "swarm-haiku-xhigh"),
    "haiku-max": ("claude-haiku-5-5", "max", "swarm-haiku-max"),
    "sonnet-high": ("claude-sonnet-5-5", "high", "swarm-sonnet-high"),
}
ALLOWED_ROLES = {"orchestrator", "worker", "monitor"}
ALLOWED_STATES = {"working", "waiting", "stopped", "killed"}
ALLOWED_WORKSPACES = {"inherit", "worktree", "branch"}
NAME_RE = re.compile(r"^[a-z0-9][a-z0-9_-]{0,23}$")
RESERVED_NAMES = {"all", "coordinator"}
MENTION_RE = re.compile(r"@([a-z0-9][a-z0-9_-]{0,23})")


def utc_now() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def minutes_since(ts: str) -> float:
    if not ts:
        return float("inf")
    t = datetime.strptime(ts, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=timezone.utc)
    return (datetime.now(timezone.utc) - t).total_seconds() / 60.0


@contextlib.contextmanager
def run_mutex(run_dir: Path, timeout_s: float = 60.0) -> Iterator[None]:
    """Cross-process mutex over one run directory.

    Every command reads and rewrites `roster.json` and/or appends to `board.jsonl`; parallel workers
    calling `post` at the same time otherwise race on the sequence number and on `os.replace`. The
    lock is an OS byte-range lock on `.swarm.lock`, so it is released automatically if the holding
    process dies.
    """
    run_dir.mkdir(parents=True, exist_ok=True)
    fd = os.open(str(run_dir / ".swarm.lock"), os.O_RDWR | os.O_CREAT, 0o644)
    deadline = time.monotonic() + timeout_s
    try:
        while True:
            try:
                if os.name == "nt":
                    os.lseek(fd, 0, os.SEEK_SET)
                    msvcrt.locking(fd, msvcrt.LK_NBLCK, 1)
                else:
                    fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
                break
            except OSError:
                if time.monotonic() > deadline:
                    sys.exit(f"ERROR: swarm run mutex busy for {timeout_s:.0f}s at {run_dir}")
                time.sleep(0.02)
        try:
            yield
        finally:
            if os.name == "nt":
                os.lseek(fd, 0, os.SEEK_SET)
                msvcrt.locking(fd, msvcrt.LK_UNLCK, 1)
            else:
                fcntl.flock(fd, fcntl.LOCK_UN)
    finally:
        os.close(fd)


def atomic_write_json(path: Path, data: Any) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp = tempfile.mkstemp(dir=str(path.parent), prefix=".tmp_", suffix=".json")
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            json.dump(data, f, indent=2, ensure_ascii=False)
            f.write("\n")
        os.replace(tmp, path)
    finally:
        if os.path.exists(tmp):
            os.unlink(tmp)


def load_roster(run_dir: Path) -> dict[str, Any]:
    p = run_dir / "roster.json"
    if not p.exists():
        sys.exit(f"ERROR: swarm not initialized at {run_dir}")
    return json.loads(p.read_text(encoding="utf-8"))


def save_roster(run_dir: Path, roster: dict[str, Any]) -> None:
    atomic_write_json(run_dir / "roster.json", roster)


def append_board(run_dir: Path, sender: str, text: str) -> dict[str, Any]:
    board_path = run_dir / "board.jsonl"
    board_path.parent.mkdir(parents=True, exist_ok=True)
    seq = 1
    if board_path.exists():
        with board_path.open("r", encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    seq += 1
    mentions = sorted(set(MENTION_RE.findall(text)))
    entry = {
        "seq": seq,
        "ts": utc_now(),
        "from": sender,
        "mentions": mentions,
        "text": text,
    }
    with board_path.open("a", encoding="utf-8") as f:
        f.write(json.dumps(entry, ensure_ascii=False) + "\n")
    return entry


def read_board_entries(run_dir: Path) -> list[dict[str, Any]]:
    board_path = run_dir / "board.jsonl"
    if not board_path.exists():
        return []
    out: list[dict[str, Any]] = []
    with board_path.open("r", encoding="utf-8") as f:
        for line in f:
            s = line.strip()
            if s:
                out.append(json.loads(s))
    return out


def active_members(roster: dict[str, Any]) -> list[dict[str, Any]]:
    return [m for m in roster["members"].values() if m["state"] != "killed"]


def normalize_lock(p: str) -> str:
    return p.strip().replace("\\", "/").strip("/")


def locks_overlap(a: str, b: str) -> bool:
    return a == b or a.startswith(b + "/") or b.startswith(a + "/")


def load_tasks(run_dir: Path) -> dict[str, Any]:
    p = run_dir / "tasks.json"
    if not p.exists():
        return {"tasks": []}
    return json.loads(p.read_text(encoding="utf-8"))


def save_tasks(run_dir: Path, data: dict[str, Any]) -> None:
    atomic_write_json(run_dir / "tasks.json", data)


def compute_ready_tasks(roster: dict[str, Any], task_data: dict[str, Any]) -> tuple[int, int, list[dict[str, Any]]]:
    act = active_members(roster)
    cap = roster["max_members"]
    free_slots = max(0, cap - len(act))
    active_locks = [lk for m in act for lk in m.get("locks", [])]
    tasks = task_data.get("tasks", [])
    done_ids = {t["id"] for t in tasks if t["status"] == "DONE"}
    ready: list[dict[str, Any]] = []
    for t in tasks:
        if t["status"] != "QUEUED":
            continue
        if any(d not in done_ids for d in t.get("deps", [])):
            continue
        t_locks = t.get("locks", [])
        if any(locks_overlap(ex, nl) for ex in active_locks for nl in t_locks):
            continue
        ready.append(t)
    ready.sort(key=lambda t: (t.get("priority", 10), t["id"]))
    return len(act), free_slots, ready


def emit_steering_and_async_notices(run_dir: Path, roster: dict[str, Any]) -> None:
    steering = run_dir / "USER_STEERING.md"
    if steering.exists():
        digest = hashlib.sha256(steering.read_bytes()).hexdigest()[:12]
        print(
            f"STEERING_NOTICE: USER_STEERING.md present (sha256={digest}) "
            f"— read {steering} and apply immediately"
        )
    task_data = load_tasks(run_dir)
    if task_data.get("tasks"):
        act_count, free_slots, ready = compute_ready_tasks(roster, task_data)
        if free_slots > 0 and ready:
            picks = ",".join(f"{t['id']}({t['tier']})" for t in ready[:free_slots])
            print(
                f"ASYNC_IDLE_SLOTS: active={act_count}/{roster['max_members']} "
                f"free_slots={free_slots} ready_now=[{picks}] "
                "— dispatch immediately without waiting for stragglers"
            )


def emit_tier_balance_notice(roster: dict[str, Any]) -> None:
    workers = [m for m in active_members(roster) if m["role"] != "orchestrator"]
    if len(workers) < 3:
        return
    primary = sum(1 for m in workers if m["tier"] in ("haiku-high", "haiku-xhigh"))
    heavy = len(workers) - primary
    if heavy > primary:
        print(
            f"TIER_BALANCE_NOTICE: heavy_workers={heavy} exceeds haiku-high/xhigh={primary} "
            "— prefer haiku-high/haiku-xhigh for routine and moderate Lean tasks"
        )


def cmd_init(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    if args.max_members < 1 or args.max_members > MAX_ALLOWED_MEMBERS:
        sys.exit(f"ERROR: max_members must be between 1 and {MAX_ALLOWED_MEMBERS}")
    if (run_dir / "roster.json").exists() and not args.force:
        sys.exit(f"ERROR: swarm already initialized at {run_dir}; pass --force to reset its board")
    run_dir.mkdir(parents=True, exist_ok=True)
    roster = {
        "version": "1.0",
        "title": args.title,
        "created_utc": utc_now(),
        "max_members": args.max_members,
        "allowed_tiers": list(ALLOWED_TIERS.keys()),
        "orchestrator_tier": "sonnet-high",
        "members": {},
        "lake_lock": None,
    }
    save_roster(run_dir, roster)
    save_tasks(run_dir, {"tasks": []})
    (run_dir / "board.jsonl").write_text("", encoding="utf-8")
    print(f"SWARM_INIT: OK dir={run_dir} max_members={args.max_members} title={args.title}")


def cmd_add(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    name = args.name.strip()
    if not NAME_RE.match(name) or name in RESERVED_NAMES or name.startswith("coordinator-"):
        sys.exit(f"ERROR: invalid roster name '{name}'")
    if name in roster["members"]:
        sys.exit(f"ERROR: roster member '{name}' already exists")
    if args.tier not in ALLOWED_TIERS:
        sys.exit(f"ERROR: tier '{args.tier}' not allowed; choose from {list(ALLOWED_TIERS.keys())}")
    if args.role not in ALLOWED_ROLES:
        sys.exit(f"ERROR: invalid role '{args.role}'")
    if args.role == "orchestrator" and args.tier != "sonnet-high":
        sys.exit("ERROR: orchestrator MUST use tier 'sonnet-high'")
    if args.workspace not in ALLOWED_WORKSPACES:
        sys.exit(f"ERROR: invalid workspace '{args.workspace}'")

    act = active_members(roster)
    cap = roster["max_members"]
    if len(act) >= cap:
        sys.exit(f"ERROR: max_members={cap} reached ({len(act)} active); kill finished workers first")

    new_locks = [normalize_lock(x) for x in args.locks.split(",") if x.strip()] if args.locks else []
    for m in act:
        for existing in m.get("locks", []):
            for nl in new_locks:
                if locks_overlap(existing, nl):
                    sys.exit(f"ERROR: lock conflict '{nl}' overlaps '{existing}' owned by '{m['name']}'")

    model_id, effort, default_agent = ALLOWED_TIERS[args.tier]
    subagent_type = "swarm-orchestrator" if args.role == "orchestrator" else default_agent
    msg = append_board(run_dir, args.sender, f"@{name} [ASSIGN {args.role} | {args.tier} | {args.workspace}] {args.brief}")
    roster["members"][name] = {
        "name": name,
        "role": args.role,
        "tier": args.tier,
        "model": model_id,
        "effort": effort,
        "subagent_type": subagent_type,
        "workspace": args.workspace,
        "state": "working",
        "agent_id": args.agent_id or "",
        "locks": new_locks,
        "parked_seq": msg["seq"],
        "last_post_seq": 0,
        "added_utc": utc_now(),
        "last_post_utc": "",
    }
    save_roster(run_dir, roster)
    print(
        f"ADDED: {name} role={args.role} tier={args.tier} subagent_type={subagent_type} "
        f"model={model_id} effort={effort} active={len(act) + 1}/{cap} seq={msg['seq']}"
    )
    emit_tier_balance_notice(roster)
    emit_steering_and_async_notices(run_dir, roster)


def cmd_post(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    entry = append_board(run_dir, args.sender, args.text)
    if args.sender in roster["members"]:
        roster["members"][args.sender]["last_post_seq"] = entry["seq"]
        roster["members"][args.sender]["last_post_utc"] = entry["ts"]
        save_roster(run_dir, roster)
    print(f"POSTED: seq={entry['seq']} from={args.sender} mentions={entry['mentions']}")
    emit_steering_and_async_notices(run_dir, roster)


def cmd_read(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    entries = read_board_entries(run_dir)
    if args.seqs:
        wanted = {int(x) for x in args.seqs.split(",") if x.strip()}
        selected = [e for e in entries if e["seq"] in wanted]
    elif args.since is not None:
        selected = [e for e in entries if e["seq"] > args.since][: args.limit]
    else:
        selected = entries[-args.limit :]
    if args.target:
        selected = [e for e in selected if args.target in e["mentions"] or "all" in e["mentions"]]
    for e in selected:
        print(f"#{e['seq']} [{e['ts']}] {e['from']}: {e['text']}")
    head = entries[-1]["seq"] if entries else 0
    print(f"BOARD_HEAD: {head} shown={len(selected)}")
    emit_steering_and_async_notices(run_dir, roster)


def cmd_status(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    entries = read_board_entries(run_dir)
    head = entries[-1]["seq"] if entries else 0
    act = active_members(roster)
    tier_counts: dict[str, int] = {t: 0 for t in ALLOWED_TIERS}
    for m in act:
        tier_counts[m["tier"]] += 1
    print(
        f"SWARM: title={roster['title']} active={len(act)}/{roster['max_members']} "
        f"board_head={head} lake_lock={roster.get('lake_lock') or 'FREE'} tiers={tier_counts}"
    )
    for m in roster["members"].values():
        locks_str = ",".join(m["locks"]) if m["locks"] else "-"
        last_ts = m.get("last_post_utc") or m.get("added_utc", "")
        idle = minutes_since(last_ts)
        stalled = (
            m["state"] == "working" and args.stale_minutes > 0 and idle >= args.stale_minutes
        )
        print(
            f"  - {m['name']} | {m['role']} | {m['tier']} ({m['subagent_type']}) | "
            f"state={m['state']} | ws={m['workspace']} | locks={locks_str} | "
            f"parked={m['parked_seq']} | last_post={m['last_post_seq']} | idle_min={idle:.1f}"
            f"{' | STALLED' if stalled else ''} | id={m['agent_id'] or '-'}"
        )
    emit_steering_and_async_notices(run_dir, roster)


def cmd_locks(args: argparse.Namespace) -> None:
    """Add or release file locks of a live member, so an idle worker can be reused via SendMessage."""
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    m = roster["members"].get(args.name)
    if not m:
        sys.exit(f"ERROR: unknown member '{args.name}'")
    if m["state"] == "killed":
        sys.exit(f"ERROR: member '{args.name}' is permanently killed")
    to_add = [normalize_lock(x) for x in args.add.split(",") if x.strip()]
    to_release = {normalize_lock(x) for x in args.release.split(",") if x.strip()}
    if args.release_all:
        to_release = set(m["locks"])
    kept = [x for x in m["locks"] if x not in to_release]
    for other in active_members(roster):
        if other["name"] == m["name"]:
            continue
        for existing in other.get("locks", []):
            for nl in to_add:
                if locks_overlap(existing, nl):
                    sys.exit(f"ERROR: lock conflict '{nl}' overlaps '{existing}' owned by '{other['name']}'")
    m["locks"] = kept + [x for x in to_add if x not in kept]
    save_roster(run_dir, roster)
    if to_add or to_release:
        append_board(
            run_dir,
            args.sender,
            f"@{m['name']} [LOCKS] +{','.join(to_add) or '-'} -{','.join(sorted(to_release)) or '-'}",
        )
    print(f"LOCKS: {m['name']} -> {','.join(m['locks']) or '-'}")


def cmd_owner(args: argparse.Namespace) -> None:
    """Report which live member holds a lock covering `path` (exit 1 if none or not `--expect`)."""
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    p = normalize_lock(args.path)
    owner = ""
    for m in active_members(roster):
        if any(locks_overlap(x, p) for x in m.get("locks", [])):
            owner = m["name"]
            break
    print(f"OWNER: {p} -> {owner or '-'}")
    if not owner or (args.expect and owner != args.expect):
        sys.exit(1)


def cmd_set_state(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    m = roster["members"].get(args.name)
    if not m:
        sys.exit(f"ERROR: unknown member '{args.name}'")
    if m["state"] == "killed":
        sys.exit(f"ERROR: member '{args.name}' is permanently killed")
    if args.state not in ("working", "waiting", "stopped"):
        sys.exit(f"ERROR: invalid state '{args.state}'")
    m["state"] = args.state
    if args.agent_id is not None:
        m["agent_id"] = args.agent_id
    if args.parked_seq is not None:
        m["parked_seq"] = args.parked_seq
    save_roster(run_dir, roster)
    print(f"STATE: {args.name} -> {args.state}")


def cmd_model(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    m = roster["members"].get(args.name)
    if not m:
        sys.exit(f"ERROR: unknown member '{args.name}'")
    if m["state"] == "killed":
        sys.exit(f"ERROR: member '{args.name}' is permanently killed")
    if args.tier not in ALLOWED_TIERS:
        sys.exit(f"ERROR: tier '{args.tier}' not allowed; choose from {list(ALLOWED_TIERS.keys())}")
    if m["role"] == "orchestrator" and args.tier != "sonnet-high":
        sys.exit("ERROR: orchestrator MUST stay on 'sonnet-high'")
    model_id, effort, default_agent = ALLOWED_TIERS[args.tier]
    m["tier"] = args.tier
    m["model"] = model_id
    m["effort"] = effort
    m["subagent_type"] = "swarm-orchestrator" if m["role"] == "orchestrator" else default_agent
    save_roster(run_dir, roster)
    print(f"MODEL_SWITCH: {args.name} -> {args.tier} ({model_id}, effort={effort})")
    emit_tier_balance_notice(roster)


def cmd_kill(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    m = roster["members"].get(args.name)
    if not m:
        sys.exit(f"ERROR: unknown member '{args.name}'")
    m["state"] = "killed"
    m["locks"] = []
    if roster.get("lake_lock") == args.name:
        roster["lake_lock"] = None
    save_roster(run_dir, roster)
    append_board(run_dir, args.sender, f"@{args.name} [KILLED] retired and locks released.")
    print(f"KILLED: {args.name} active={len(active_members(roster))}/{roster['max_members']}")
    emit_steering_and_async_notices(run_dir, roster)


def cmd_task_add(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    if args.tier not in ALLOWED_TIERS:
        sys.exit(f"ERROR: tier '{args.tier}' not allowed; choose from {list(ALLOWED_TIERS.keys())}")
    data = load_tasks(run_dir)
    tid = args.id.strip()
    if any(t["id"] == tid for t in data["tasks"]):
        sys.exit(f"ERROR: task '{tid}' already exists")
    deps = [x.strip() for x in args.deps.split(",") if x.strip()] if args.deps else []
    locks = [normalize_lock(x) for x in args.locks.split(",") if x.strip()] if args.locks else []
    data["tasks"].append(
        {
            "id": tid,
            "tier": args.tier,
            "locks": locks,
            "deps": deps,
            "priority": args.priority,
            "brief": args.brief,
            "status": "QUEUED",
            "worker": "",
            "created_utc": utc_now(),
        }
    )
    save_tasks(run_dir, data)
    print(f"TASK_ADDED: id={tid} tier={args.tier} pri={args.priority} deps={','.join(deps) or 'none'}")
    emit_steering_and_async_notices(run_dir, roster)


def cmd_task_start(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    data = load_tasks(run_dir)
    t = next((x for x in data["tasks"] if x["id"] == args.id), None)
    if not t:
        sys.exit(f"ERROR: unknown task '{args.id}'")
    if t["status"] != "QUEUED":
        sys.exit(f"ERROR: task '{args.id}' is {t['status']}, not QUEUED")
    done_ids = {x["id"] for x in data["tasks"] if x["status"] == "DONE"}
    missing = [d for d in t.get("deps", []) if d not in done_ids]
    if missing:
        sys.exit(f"ERROR: task '{args.id}' blocked on unfinished deps: {missing}")

    add_ns = argparse.Namespace(
        run_dir=str(run_dir),
        name=args.name,
        tier=t["tier"],
        role="worker",
        brief=f"[TASK {t['id']}] {t['brief']}",
        locks=",".join(t.get("locks", [])),
        workspace=args.workspace,
        sender=args.sender,
        agent_id=args.agent_id,
    )
    cmd_add(add_ns)
    t["status"] = "RUNNING"
    t["worker"] = args.name
    t["started_utc"] = utc_now()
    save_tasks(run_dir, data)
    print(f"TASK_STARTED: id={t['id']} worker={args.name} tier={t['tier']}")


def cmd_task_done(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    data = load_tasks(run_dir)
    t = next((x for x in data["tasks"] if x["id"] == args.id), None)
    if not t:
        sys.exit(f"ERROR: unknown task '{args.id}'")
    t["status"] = args.status
    t["finished_utc"] = utc_now()
    if args.summary:
        t["summary"] = args.summary
    worker = t.get("worker", "")
    if worker and worker in roster["members"] and roster["members"][worker]["state"] != "killed":
        roster["members"][worker]["state"] = "killed"
        roster["members"][worker]["locks"] = []
        if roster.get("lake_lock") == worker:
            roster["lake_lock"] = None
        save_roster(run_dir, roster)
        append_board(
            run_dir,
            args.sender,
            f"@{worker} [TASK_{args.status} {t['id']}] retired and locks released. {args.summary}".strip(),
        )
    save_tasks(run_dir, data)
    print(f"TASK_DONE: id={t['id']} status={args.status} worker={worker or '-'}")
    act_count, free_slots, ready = compute_ready_tasks(roster, data)
    if free_slots > 0 and ready:
        picks = ",".join(f"{x['id']}({x['tier']})" for x in ready[:free_slots])
        print(f"ASYNC_DISPATCH_AVAILABLE: free_slots={free_slots} dispatch_now=[{picks}]")
    emit_steering_and_async_notices(run_dir, roster)


def cmd_ready(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    data = load_tasks(run_dir)
    act_count, free_slots, ready = compute_ready_tasks(roster, data)
    print(f"READY: active={act_count}/{roster['max_members']} free_slots={free_slots} count={len(ready)}")
    for t in ready:
        locks_str = ",".join(t["locks"]) if t["locks"] else "-"
        deps_str = ",".join(t["deps"]) if t["deps"] else "none"
        print(f"  - {t['id']} | tier={t['tier']} | pri={t['priority']} | deps={deps_str} | locks={locks_str} | {t['brief']}")
    if free_slots > 0 and ready:
        picks = ",".join(f"{x['id']}({x['tier']})" for x in ready[:free_slots])
        print(f"ASYNC_DISPATCH_AVAILABLE: free_slots={free_slots} dispatch_now=[{picks}]")
    emit_steering_and_async_notices(run_dir, roster)


def cmd_wait_next(args: argparse.Namespace) -> None:
    """Wait without shell polling until any new board message matching target/keywords arrives."""
    run_dir = Path(args.run_dir)
    deadline = time.monotonic() + args.timeout
    since = args.since
    while True:
        with run_mutex(run_dir):
            entries = read_board_entries(run_dir)
            roster = load_roster(run_dir)
        newer = [e for e in entries if e["seq"] > since]
        if args.target:
            newer = [e for e in newer if args.target in e["mentions"] or "all" in e["mentions"]]
        if newer:
            for e in newer:
                print(f"#{e['seq']} [{e['ts']}] {e['from']}: {e['text']}")
            print(f"WAIT_WAKE: head={entries[-1]['seq']} new={len(newer)}")
            emit_steering_and_async_notices(run_dir, roster)
            return
        if time.monotonic() >= deadline:
            head = entries[-1]["seq"] if entries else 0
            print(f"WAIT_TIMEOUT: head={head} waited={args.timeout}s")
            emit_steering_and_async_notices(run_dir, roster)
            return
        time.sleep(0.25)


def cmd_lake_lock(args: argparse.Namespace) -> None:
    run_dir = Path(args.run_dir)
    roster = load_roster(run_dir)
    cur = roster.get("lake_lock")
    if args.action == "acquire":
        if cur and cur != args.owner:
            sys.exit(f"ERROR: lake_lock held by '{cur}'")
        roster["lake_lock"] = args.owner
        save_roster(run_dir, roster)
        print(f"LAKE_LOCK: acquired by {args.owner}")
    else:
        if cur and cur != args.owner:
            sys.exit(f"ERROR: lake_lock held by '{cur}', cannot release as '{args.owner}'")
        roster["lake_lock"] = None
        save_roster(run_dir, roster)
        print(f"LAKE_LOCK: released by {args.owner}")


def main() -> None:
    p = argparse.ArgumentParser(description="Claude Code Antigravity-style /swarm controller")
    sub = p.add_subparsers(dest="cmd", required=True)

    sp = sub.add_parser("init")
    sp.add_argument("run_dir")
    sp.add_argument("--title", required=True)
    sp.add_argument("--max-members", type=int, default=MAX_ALLOWED_MEMBERS)
    sp.add_argument("--force", action="store_true")
    sp.set_defaults(func=cmd_init)

    sp = sub.add_parser("add")
    sp.add_argument("run_dir")
    sp.add_argument("--name", required=True)
    sp.add_argument("--tier", required=True)
    sp.add_argument("--role", default="worker")
    sp.add_argument("--brief", required=True)
    sp.add_argument("--locks", default="")
    sp.add_argument("--workspace", default="inherit")
    sp.add_argument("--sender", default="coordinator")
    sp.add_argument("--agent-id", default="")
    sp.set_defaults(func=cmd_add)

    sp = sub.add_parser("post")
    sp.add_argument("run_dir")
    sp.add_argument("--from", dest="sender", required=True)
    sp.add_argument("--text", required=True)
    sp.set_defaults(func=cmd_post)

    sp = sub.add_parser("read")
    sp.add_argument("run_dir")
    sp.add_argument("--since", type=int, default=None)
    sp.add_argument("--seqs", default="")
    sp.add_argument("--limit", type=int, default=20)
    sp.add_argument("--for", dest="target", default="")
    sp.set_defaults(func=cmd_read)

    sp = sub.add_parser("status")
    sp.add_argument("run_dir")
    sp.add_argument("--stale-minutes", type=float, default=20.0)
    sp.set_defaults(func=cmd_status)

    sp = sub.add_parser("locks")
    sp.add_argument("run_dir")
    sp.add_argument("--name", required=True)
    sp.add_argument("--add", default="")
    sp.add_argument("--release", default="")
    sp.add_argument("--release-all", action="store_true")
    sp.add_argument("--sender", default="coordinator")
    sp.set_defaults(func=cmd_locks)

    sp = sub.add_parser("owner")
    sp.add_argument("run_dir")
    sp.add_argument("path")
    sp.add_argument("--expect", default="")
    sp.set_defaults(func=cmd_owner)

    sp = sub.add_parser("set-state")
    sp.add_argument("run_dir")
    sp.add_argument("--name", required=True)
    sp.add_argument("--state", required=True)
    sp.add_argument("--agent-id", default=None)
    sp.add_argument("--parked-seq", type=int, default=None)
    sp.set_defaults(func=cmd_set_state)

    sp = sub.add_parser("model")
    sp.add_argument("run_dir")
    sp.add_argument("--name", required=True)
    sp.add_argument("--tier", required=True)
    sp.set_defaults(func=cmd_model)

    sp = sub.add_parser("kill")
    sp.add_argument("run_dir")
    sp.add_argument("--name", required=True)
    sp.add_argument("--sender", default="coordinator")
    sp.set_defaults(func=cmd_kill)

    sp = sub.add_parser("lake-lock")
    sp.add_argument("run_dir")
    sp.add_argument("action", choices=["acquire", "release"])
    sp.add_argument("--owner", required=True)
    sp.set_defaults(func=cmd_lake_lock)

    sp = sub.add_parser("task-add")
    sp.add_argument("run_dir")
    sp.add_argument("--id", required=True)
    sp.add_argument("--tier", required=True)
    sp.add_argument("--locks", default="")
    sp.add_argument("--deps", default="")
    sp.add_argument("--priority", type=int, default=10)
    sp.add_argument("--brief", required=True)
    sp.set_defaults(func=cmd_task_add)

    sp = sub.add_parser("task-start")
    sp.add_argument("run_dir")
    sp.add_argument("--id", required=True)
    sp.add_argument("--name", required=True)
    sp.add_argument("--workspace", default="inherit")
    sp.add_argument("--sender", default="orch")
    sp.add_argument("--agent-id", default="")
    sp.set_defaults(func=cmd_task_start)

    sp = sub.add_parser("task-done")
    sp.add_argument("run_dir")
    sp.add_argument("--id", required=True)
    sp.add_argument("--status", choices=["DONE", "FAILED"], default="DONE")
    sp.add_argument("--summary", default="")
    sp.add_argument("--sender", default="orch")
    sp.set_defaults(func=cmd_task_done)

    sp = sub.add_parser("ready")
    sp.add_argument("run_dir")
    sp.set_defaults(func=cmd_ready)

    sp = sub.add_parser("wait-next")
    sp.add_argument("run_dir")
    sp.add_argument("--since", type=int, required=True)
    sp.add_argument("--for", dest="target", default="")
    sp.add_argument("--timeout", type=float, default=300.0)
    sp.set_defaults(func=cmd_wait_next)

    args = p.parse_args()
    run_dir = Path(args.run_dir)
    if args.cmd != "init" and not (run_dir / "roster.json").exists():
        sys.exit(f"ERROR: no swarm run at {run_dir} (roster.json missing); check the run directory path")
    if args.cmd == "wait-next":
        args.func(args)
    else:
        with run_mutex(run_dir):
            args.func(args)


if __name__ == "__main__":
    main()

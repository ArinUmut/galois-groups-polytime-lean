#!/usr/bin/env python3
"""Unit tests for Antigravity-style /swarm controller in Claude Code."""
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

CTL = Path(__file__).parent / "swarm_ctl.py"


def run_ctl(*args: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run(
        [sys.executable, str(CTL), *args],
        capture_output=True,
        text=True,
    )


class TestSwarmCtl(unittest.TestCase):
    def test_01_cap_12_tiers_orchestrator_and_locks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            r = run_ctl("init", td, "--title", "lean-fp-swarm", "--max-members", "13")
            self.assertNotEqual(r.returncode, 0)

            r = run_ctl("init", td, "--title", "lean-fp-swarm", "--max-members", "12")
            self.assertEqual(r.returncode, 0, r.stderr)

            # Orchestrator must be sonnet-high
            r = run_ctl("add", td, "--name", "orch", "--role", "orchestrator", "--tier", "haiku-high", "--brief", "bad")
            self.assertNotEqual(r.returncode, 0)
            r = run_ctl("add", td, "--name", "orch", "--role", "orchestrator", "--tier", "sonnet-high", "--brief", "Coordinate Lean E2E")
            self.assertEqual(r.returncode, 0, r.stderr)

            # Reject disallowed tiers (e.g. opus)
            r = run_ctl("add", td, "--name", "w0", "--tier", "opus-xhigh", "--brief", "bad tier")
            self.assertNotEqual(r.returncode, 0)

            # Add 11 workers across the 4 allowed tiers (mostly haiku-high/xhigh)
            tiers = [
                "haiku-high", "haiku-high", "haiku-high", "haiku-high",
                "haiku-xhigh", "haiku-xhigh", "haiku-xhigh", "haiku-xhigh",
                "haiku-max", "haiku-max", "sonnet-high",
            ]
            for i, tier in enumerate(tiers, start=1):
                r = run_ctl("add", td, "--name", f"w{i}", "--tier", tier, "--brief", f"Module {i}", "--locks", f"GaloisGroups/Mod{i}.lean")
                self.assertEqual(r.returncode, 0, r.stderr)

            # 13th active member must fail
            r = run_ctl("add", td, "--name", "w12", "--tier", "haiku-high", "--brief", "overflow")
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("max_members=12 reached", r.stderr)

            # Kill w1, verify lock release and slot recovery, test overlapping lock rejection
            r = run_ctl("kill", td, "--name", "w1")
            self.assertEqual(r.returncode, 0, r.stderr)

            r = run_ctl("add", td, "--name", "w12", "--tier", "haiku-high", "--brief", "conflict", "--locks", "GaloisGroups/Mod2.lean")
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("lock conflict", r.stderr)

            r = run_ctl("add", td, "--name", "w12", "--tier", "haiku-xhigh", "--brief", "reclaimed", "--locks", "GaloisGroups/Mod1.lean")
            self.assertEqual(r.returncode, 0, r.stderr)

            # Board read & mention filtering & lake-lock mutex
            r = run_ctl("post", td, "--from", "w12", "--text", "@orch Mod1 done with 0 sorry")
            self.assertEqual(r.returncode, 0, r.stderr)
            r = run_ctl("read", td, "--for", "orch", "--since", "1")
            self.assertIn("@orch Mod1 done", r.stdout)

            r = run_ctl("lake-lock", td, "acquire", "--owner", "w12")
            self.assertEqual(r.returncode, 0)
            r = run_ctl("lake-lock", td, "acquire", "--owner", "w2")
            self.assertNotEqual(r.returncode, 0)
            r = run_ctl("lake-lock", td, "release", "--owner", "w12")
            self.assertEqual(r.returncode, 0)

            r = run_ctl("status", td)
            self.assertEqual(r.returncode, 0)
            self.assertIn("active=12/12", r.stdout)

            # Re-init of a live run is refused without --force
            r = run_ctl("init", td, "--title", "again")
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("already initialized", r.stderr)

    def test_02_concurrent_posts_unique_seq(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            self.assertEqual(run_ctl("init", td, "--title", "race").returncode, 0)
            self.assertEqual(
                run_ctl("add", td, "--name", "orch", "--role", "orchestrator",
                        "--tier", "sonnet-high", "--brief", "x").returncode, 0)
            n = 24
            procs = [
                subprocess.Popen(
                    [sys.executable, str(CTL), "post", td, "--from", "orch", "--text", f"msg{i}"],
                    stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                )
                for i in range(n)
            ]
            codes = [p.wait() for p in procs]
            for p in procs:
                p.stdout.close()
                p.stderr.close()
            self.assertEqual(codes, [0] * n)
            lines = [json.loads(s) for s in (Path(td) / "board.jsonl").read_text(encoding="utf-8").splitlines() if s.strip()]
            seqs = [e["seq"] for e in lines]
            self.assertEqual(len(lines), n + 1)
            self.assertEqual(sorted(seqs), list(range(1, n + 2)))

    def test_03_lock_reassign_and_owner(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            run_ctl("init", td, "--title", "locks")
            run_ctl("add", td, "--name", "orch", "--role", "orchestrator", "--tier", "sonnet-high", "--brief", "x")
            run_ctl("add", td, "--name", "a", "--tier", "haiku-high", "--brief", "x", "--locks", "G/A.lean")
            run_ctl("add", td, "--name", "b", "--tier", "haiku-xhigh", "--brief", "x", "--locks", "G/B")
            r = run_ctl("owner", td, "G/B/Sub.lean")
            self.assertEqual(r.returncode, 0)
            self.assertIn("-> b", r.stdout)
            r = run_ctl("owner", td, "G/B/Sub.lean", "--expect", "a")
            self.assertNotEqual(r.returncode, 0)
            r = run_ctl("owner", td, "G/C.lean")
            self.assertNotEqual(r.returncode, 0)
            # a cannot take a path inside b's directory lock
            r = run_ctl("locks", td, "--name", "a", "--add", "G/B/X.lean")
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("lock conflict", r.stderr)
            # b releases everything, a picks it up (worker reuse after SendMessage)
            r = run_ctl("locks", td, "--name", "b", "--release-all")
            self.assertEqual(r.returncode, 0, r.stderr)
            r = run_ctl("locks", td, "--name", "a", "--add", "G/B/X.lean", "--release", "G/A.lean")
            self.assertEqual(r.returncode, 0, r.stderr)
            self.assertIn("LOCKS: a -> G/B/X.lean", r.stdout)
            r = run_ctl("status", td, "--stale-minutes", "0.0001")
            self.assertIn("STALLED", r.stdout)


if __name__ == "__main__":
    unittest.main(verbosity=2)

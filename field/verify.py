"""Check the private 4.8 snapshot. For replay, run via lake env in pinned Mathlib."""
import argparse
import csv
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PIN = "b5eba595428809e96f3ed113bc7ba776c5f801ac"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def check():
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, path = line.split("  ", 1)
        require(hashlib.sha256((ROOT / path).read_bytes()).hexdigest() == digest, path)
    modules = {}
    names = set()
    with (ROOT / "declarations.csv").open(encoding="utf8", newline="") as f:
        for row in csv.DictReader(f):
            src = ROOT / "formal" / row["module"]
            require(hashlib.sha256(src.read_bytes()).hexdigest() == row["sha256"], str(src))
            ax = set(row["axioms"].split())
            require(ax <= ALLOWED, row["declaration"])
            group = modules.setdefault(src, {})
            require(row["declaration"] not in group, str(src))
            group[row["declaration"]] = ax
            names.add(row["declaration"])
    require(set(modules) == set((ROOT / "formal").rglob("*.lean")), "Inventory mismatch")
    totals = (len(modules), sum(map(len, modules.values())), len(names))
    require(totals == (550, 2714, 2713), str(totals))
    print("Integrity passed. Modules, checks, distinct names", *totals, flush=True)
    return modules


def replay(modules, selected, temp):
    def output(*cmd):
        return subprocess.check_output(cmd, text=True).strip()
    require(output("git", "rev-parse", "HEAD") == PIN, "Run from pinned Mathlib")
    require("version 4.8.0," in output("lean", "--version"), "Expected Lean 4.8.0")
    sources = {p.stem: p for p in modules}
    require(len(sources) == len(modules), "Ambiguous import")
    done = set()
    env = dict(os.environ, LEAN_PATH=str(temp) + os.pathsep + os.environ.get("LEAN_PATH", ""))

    def build(p):
        if p in done:
            return
        body = p.read_text(encoding="utf8")
        for name in re.findall(r"^import\s+(\w+)\s*$", body, re.M):
            if name in sources:
                build(sources[name])
        target = temp / p.name
        commands = "".join(f"\n#print axioms {n}" for n in modules[p])
        target.write_text(body + commands + "\n", encoding="utf8")
        result = subprocess.run(["lean", "--root=" + str(temp), "-o", str(target.with_suffix(".olean")),
                                 str(target)], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                encoding="utf8")
        require(result.returncode == 0, result.stdout)
        pairs = re.findall(r"'([^'\r\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", result.stdout)
        seen = {n: {a.strip() for a in ax.split(",") if a.strip()} for n, ax in pairs}
        require(all(seen.get(n) == a for n, a in modules[p].items()), "Audit mismatch " + str(p))
        done.add(p)
        print(len(done), p.stem, "passed", flush=True)

    if selected:
        require(selected in sources, "Unknown module")
        build(sources[selected])
    else:
        for p in modules:
            build(p)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--replay", action="store_true")
    ap.add_argument("--module", help="Replay one module by filename stem and its dependencies")
    args = ap.parse_args()
    records = check()
    if args.replay or args.module:
        with tempfile.TemporaryDirectory() as scratch:
            replay(records, args.module, Path(scratch))

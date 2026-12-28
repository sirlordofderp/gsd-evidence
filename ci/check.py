"""Independent Lean lanes and deterministic experiment checks. Run from repo root."""
import csv
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile


def run(*args, cwd=".", **kwargs):
    out = subprocess.check_output(args, cwd=cwd, encoding="utf8", **kwargs)
    if "uses 'sorry'" in out:
        raise RuntimeError(out)
    return out.strip()


def audit(text):
    pairs = re.findall(r"'([^'\r\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", text)
    return {n: set(a.replace(",", " ").split()) for n, a in pairs}


def require(ok, detail):
    if not ok:
        raise RuntimeError(detail)


def modern():
    require("version 4.36.0," in run("lean","--version"), "Need Lean 4.36.0")
    require(audit(run("lean","-j1","proofs/Observation.lean")) ==
            {"UCFH.Observation.closed": set()}, "Observation audit")
    run("lake","build",cwd="lean")
    expected = audit(Path("lean/audit.txt").read_text())
    got = audit(run("lake","env","lean","Audit.lean",cwd="lean"))
    require(len(expected) == 36 and expected == got, ("audit mismatch", got))
    print(len(got), "library declarations match")
    PINS = dict(block.split("\n",1) for block in
                Path("ci/omega-audit.txt").read_text().strip().split("\n\n"))
    root = Path("research/foundation-ascendant/omega26")
    with tempfile.TemporaryDirectory() as tmp:
        for name in "Rows Observation Deadlines Active Contracts Linear Transport Realization".split():
            f = name + ".lean"
            shutil.copyfile((root if name=="Rows" else root/"closeout")/f, Path(tmp)/f)
            out = run("lean","-j1","-o",name+".olean",f,cwd=tmp,
                      env=dict(os.environ, LEAN_PATH=tmp, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0"))
            expected = audit(PINS[name])
            require(expected and audit(out) == expected, (name,out))
            print(name, len(audit(out)), "audited")


def legacy():
    require("version 4.8.0," in run("lean","--version"), "Need Lean 4.8.0")
    module = "Legacy/Operational.lean"
    with open("field/declarations.csv", encoding="utf8") as f:
        expected = {r["declaration"]:set(r["axioms"].split())
                    for r in csv.DictReader(f) if r["module"] == module}
    got = audit(run("lean","-j1","field/formal/"+module))
    require(len(expected)==5 and got == expected, (expected,got))
    print(module, "5 audits match")


def experiments():
    print(run(sys.executable,"-IB","field/verify.py"))
    require(run(sys.executable,"-IB","experiments/masks.py")=="576 576 528", "mask counts")
    cuts = run(sys.executable,"-IB","experiments/cut_example.py")
    require(re.findall(r"first=\(1, (\d+)\)",cuts)==list("2345"), cuts)
    print(cuts)


if __name__ == "__main__":
    {"4.8.0":legacy, "4.36.0":modern, "experiments":experiments}[sys.argv[1]]()

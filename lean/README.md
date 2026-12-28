# Proof replay

From this directory with Elan, run

```sh
lean --version
lake build
lake env lean Audit.lean
```

The toolchain is pinned to Lean 4.36.0. The library uses Std only. [Audit.lean](Audit.lean) lists the key identifiers. Compare the output with [audit.txt](audit.txt). The standard dependencies reported are propositional extensionality, quotient soundness and, for some proofs by cases, classical choice. No project-specific proof axioms or unfinished proof placeholders are used.

Read [the ledger](../THEOREMS.md) for the exact scope. The proofs take mathematical inputs such as a valid grid or an exact checker. They do not execute the experiments or assert that any system is cognitive.

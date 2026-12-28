# Two checks with different scopes

Run from the root with Python 3.15.0 and Lean 4.36.0 with its core library.

    python -IB experiments/masks.py
    lean -j1 proofs/Observation.lean

## Equal counts can hide different information

Expect 576 576 528. Enumerate every row permutation compatible with earlier rows. Each complete sequence yields exactly one labelled Latin square. Project each onto the ten revealed cells and count distinct tuples. Index from zero, left to right, top to bottom. Hiding {0,1,5,6,8,10} preserves every distinction. Hiding {0,1,4,5,10,15} leaves 528 distinct views. This falsifies the claim that visible count alone determines universal recoverability at order four (F, bounded check E2).

For an explicit collision, compare rows 0123 / 1032 / 2301 / 3210 with 1023 / 0132 / 2301 / 3210. Only the upper left block changes. The second mask hides it all.

## When agreement persists

Expect the axiom report for UCFH.Observation.closed to list no axioms. Assume a relation on two systems, related starting states, equal readouts at related states and preservation of the relation by each common action. Induction on a finite input word gives equal final readouts. This does not show the converse, internal identity or that either system learned the relation. The Lean check is distinct from independent review.

## A question to challenge

Which placements of observations preserve all distinctions for larger squares? A challenge should give the order, mask, symbol conventions, code version, command and either a colliding pair or a reproducible count.

## Automated verification

Run these from the repository root with Python 3.15. On Linux use separate shells or the per-command elan overrides shown below. Install each toolchain with elan first. On Windows set $env:ELAN_TOOLCHAIN to the corresponding value before each proof command.

    python -IB ci/check.py experiments
    python -IB ci/map.py
    ELAN_TOOLCHAIN=leanprover/lean4:v4.8.0 python -IB ci/check.py 4.8.0
    ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0 python -IB ci/check.py 4.36.0

| Push and pull request job | What fails the check |
| --- | --- |
| Experiments | Changed mask counts, incorrect first separating cut at dimensions 2 through 5, field integrity failure or stale map |
| 4.8.0 | Version mismatch or a difference in the five Operational declaration audits |
| 4.36.0 | Version mismatch, failed build, changed standalone observation, library or Omega axiom reports |

The map links to declaration lines. After moving source, inspect the result of `python -IB ci/map.py --write`. This checks references and coverage. The mathematical relevance of a link still requires review.

The [Verify workflow](.github/workflows/verify.yml) runs each job on its own runner. Manual workflow dispatch also requests all 550 historical modules using [the pinned Mathlib checkout](field/README.md) and its build cache. This longer path depends on historical dependencies being available. Integrity alone checks the catalog and hashes. It cannot establish successful compilation. No CI result upgrades a scoped argument to a proof of a universal hypothesis.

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

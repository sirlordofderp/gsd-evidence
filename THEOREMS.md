# Theorem and evidence ledger

## GSD · shared laws and observations

The [formalization ledger](research/08-shared-law.md) covers Fallback B02 C31–35 and CSC-001 C037 D2. The C33 equal-base threshold and unbounded incompatibility theorem are proved in Lean. The ledger distinguishes the conditional steps, reconstructed examples and omitted obligations.

None of these entries establishes any of H1–H23. No independent referee has reviewed these results.

## Cycle 2 · Design example

The [binary pair](research/07-cut-example.md) matches every cut rank while separating the smallest revealing question. Written proof sketch and [direct checks](experiments/cut_example.py) for dimensions 2–5. No Lean verification or novelty claim. T1 and T2 in the [work order](research/05-next-cycle.md) are proposed targets.

## Investigation 1

| ID | Claim | Evidence and remaining gap |
| --- | --- | --- |
| L1 | Two full examples cannot identify the line family of a hidden square of order at least four. | [Written symmetry proof](research/02-hidden-layout.md). Formalize the position-permutation action next. |
| L2 | Local support pruning preserves every compatible grid’s lines. A complete surviving list of at most 2n lines identifies the grid. | [Lean](lean/UCFH/Layout.lean), UCFH.Layout.sound and certificate. Requires an exhaustive initial candidate family, a true grid and accurate list representations. Connecting the finite generators and counts to the Lean model is open. |
| L3 | Three well-chosen examples suffice and are necessary at orders 4, 5 and 7. | L1 plus finite witnesses in [layouts](experiments/layouts.json), [order five](experiments/witness5.json) and [order seven](experiments/challenge.json). Upper bounds depend on computation. No all-order sufficiency claim. |
| L4 | Under independent random coordinate permutations the pair test has an explicit union bound. | [Written](research/02-hidden-layout.md). No empirical claim about natural examples. |
| E1 | For n ≥ 5 every table can be recovered exactly for a fixed mask iff all its cycles have length 2(n−1). The largest such mask hides 2n cells. | [Written proof](research/03-masks.md). [Lean](lean/UCFH/Latin.lean) checks propagation and the almostSpanning obstruction with explicit path coverage and a fixed outside row. Graph decomposition and construction remain to be formalized. |
| M1 | Every exact streaming checker has the survivor machine as a reachable quotient. Current and one-step consistency recover the survivor set. | [Lean](lean/UCFH/Memory.lean) checks reconstruct, canonical_exact, factor, commutes, separation and readout. [Written counting and scaling argument](research/04-memory.md) yields minimality and a task-specific persistent-bit bound. |
| M2 | The full order-four Latin checker has exactly 102,882 reachable minimal states. | M1 plus [finite closure enumeration](experiments/results.json). The numerical computation is independent of Lean. |

[Proof audit and commands](lean/README.md) · [Experiments and controls](experiments/README.md) · [Counterexamples](COUNTEREXAMPLES.md)

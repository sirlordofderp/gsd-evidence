# Counterexamples and limits

Each entry rejects a specific stronger claim. None refutes UCFH as a whole.

| ID | Claim challenged | Witness and consequence |
| --- | --- | --- |
| C1 | A fixed number of visible cells determines recoverability. | [Two 4 by 4 masks](research/03-masks.md) expose ten cells each. One identifies all 576 tables and the other yields 528 visible patterns. Extra time cannot recover the missing distinction. |
| C2 | A safe mask must contain a row or column with exactly one hole whenever holes remain. | The six-cycle has no such line. Intersecting row and column candidates solves it. The bound of 2n safe holes also fails at order four, where nine are possible. |
| C3 | A task solvable with the grid supplied remains solvable after hiding it. | [Two exchanged positions](experiments/layouts.json) give two layouts, identical demonstrations, identical visible target values and different completions. |
| C4 | Pair coverage is necessary to identify the grid. | Of 518 uniquely identifying triples at order four, only two pass the pair test. [Three examples at order five](experiments/witness5.json) work even though this test requires at least four. |
| C5 | Local line support suffices whenever the layout is unique. | [Order seven](experiments/challenge.json) leaves 129 lines for a 14-line layout. Global enumeration of 234 partitions gives exactly one compatible pair. Keep the local test as a sufficient certificate only. |
| C6 | An exact consistency test always needs the survivor-set memory. | Promise only consistent reports and a one-state machine can always accept. [M1](research/04-memory.md) relies on the right to append conflicting reports. |
| C7 | Positive grid examples alone prove a column rule in an unrestricted family. | A system enforcing only the same row constraints accepts every positive grid example. The next experiment must distinguish such nested explanations. |

The absence of a counterexample in a finite search does not certify a universal claim.

# Investigation 1 · Design before enumeration

12 December 2026. This local design records predictions before the first enumeration. It has no external timestamp. See the [current hypotheses](../HYPOTHESES-2026-12-12.md).

## Question

If the investigator supplies an abstract law but withholds a particular table and some of its values, when can a fixed procedure reconstruct the missing values? How much information about the reports must a one-pass exact checker retain? The targets are conditional probes of H4, H7, H11, H13, H16 and H18. No score here is a test for general cognition.

Use all n by n Latin squares on n names. Each row and column uses each symbol once. No associativity, known arithmetic, special diagonal, shared naming convention, trained parameters or answer table. Choose hidden cells before seeing the values. Demand exact completion for **every** table for that mask. A single pair of indistinguishable tables defeats the guarantee.

## Predictions to attack

- View hidden cells as edges between rows and columns. Repeatedly fill any cell with only one legal symbol. On every universally recoverable mask this should suffice. Compare with a solver using only rows or columns with exactly one hole, and with an ambiguity witness from independent pair enumeration.
- For n at least 4, predict universal recoverability exactly when every simple cycle has length 2(n−1), allowing forests. A cycle of that exceptional length cannot alternate just two symbols, because one row and column remain outside it. Investigate a possible three-path exception at n=4 explicitly. For n=3 also exclude complete 2 by 3 and 3 by 2 holes. At n=2 exclude the full square.
- For n at least 5, predict a maximum of 2n hidden cells under the universal guarantee. Compare two equal-sized masks and hold the number of visible reports fixed.
- Compute all reachable sets of compatible tables for arbitrary input streams at orders 2–4. Check whether the one-step consistency signatures distinguish every state. Repeat with a fixed hidden pattern where those positions can never be reported. Check the cost of revealing a withheld answer at readout. Use all permutations as a second family for the memory calculation.

## Controls and limits

Enumerate every mask and every table pair through order 4. Use symbol relabeling to reduce repeated solver checks only after checking orbit counts. Include inconsistent streams, empty input, ambiguity, unrestricted functions and a restriction on future reports. Use larger constructive examples to challenge the written proof. Report any mismatches. These are exact finite counts and deterministic examples. There is no random seed or test-set tuning. A fixed program may encode all the reasoning needed to exploit the law. The investigator supplies the law and the cell interface. Generalization to an unknown law remains a separate question.

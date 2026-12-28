# GSD proof ledger · shared laws and observations

Trevor and Dots developed the archived research. Codex prepared the subsequent Lean formalizations and independent tests in this checkout. Project labels use the archive's series and cycle numbers. The Lean namespace remains UCFH. No general cognitive or historical priority claim follows.

## Fallback B02 · C33

[SharedLaw.lean](../lean/UCFH/SharedLaw.lean) formalizes the common probability threshold over a linearly ordered field. Start with equally weighted atoms and independent scales in [1,R], R ≥ 1. List the k named atoms first and the m remaining atoms second. This is a relabeling of equal-base atoms. A floor q requires every named weight to be at least q times the single joint mass T.

**Exact bound.** For k > 0, feasibility is equivalent to q ≤ R/(kR + m). To see necessity, write A and B for the named and other masses. Then kqT ≤ A, qT ≤ R and m ≤ B. Consequently

    (kR + m) qT ≤ RA + mR ≤ R(A + B) = RT.

The total T is positive. For sufficiency assign R to each named atom and 1 elsewhere. The Lean declarations sharp and optimum cover both directions.

**Unbounded obstruction.** For n+1 atoms with n ≥ 1 and R > 1 choose q = R/(nR+1). Every proper subfamily can reach this floor. All atoms together cannot, since (n+1)q > 1. The witnesses for different proper subfamilies may differ. The declarations incompatible and all_sizes establish the separation for arbitrary size. This limits auditing that only asks whether each small subsystem is feasible. An aggregate sum already detects this example.

[Independent elimination test](../experiments/shared_law.py) uses rational Fourier–Motzkin elimination on the original atom inequalities. [786 comparisons](../experiments/shared_law.json) cover sizes 2–5, different named subsets and four scale bounds including 1. At the critical endpoint for R > 1, all 168 tested proper subsets passed and all 12 full families failed.

## Fallback B02 · surrounding results

[SharedPath.lean](../lean/UCFH/SharedPath.lean) contains these mathematical parts.

| Source | Lean coverage | Remaining work |
| --- | --- | --- |
| C31 | telescope cancels intermediate positive masses. attain proves product equality exactly when every positive factor attains its bound on that fixed list. | Derive optimal endpoints and coordinate conflicts from the archive's atom model. |
| C32 | band and compatible convert positive-denominator inequalities to joint multiplied constraints over one vector. | Construct linear forms from original data and verify any optimization implementation. |
| C34 | compound bounds products of atom multipliers. mass bounds weighted sums. drift bounds the final normalized event mass with positive total. | Derive the final-support reduction from every intermediate normalization and prove endpoint availability for each application. |
| C35 | product_bound and cycle give path bounds and necessary cycle inequalities. tight verifies an attained optimum from a supplied path and matching law. scale_unreachable rescales the unreachable region by any factor ≥ 1. | Construct potentials from cycle conditions alone. Verify the shortest-path implementation and bit cost. |

The archived control replay identifies the exact five Python programs and records their outputs. The C35 replay checked 4,096 three-vertex graphs. Finite controls are separate from the Lean results.

## CSC-001 · C037 D2

[Observation.lean](../lean/UCFH/Observation.lean) proves that a closed relation with matching observations implies equality on every input word. The declaration equivalent independently compares recursive segmentation with explicit deterministic transitions for the dictionaries {0,10}, all binary pairs and {0,10,11}. These are the three languages in the C037 D2 report. This verifies all input lengths for these reconstructions. It leaves acquisition from a transcript, minimality, costs, implementation fidelity and behavior after updates unproved. No Thoth files were changed.

## Reproduction

From the project root run `python -B verify_sources.py` and `python -B experiments/shared_law.py`. Compare the latter output to the saved JSON. Follow [the Lean replay instructions](../lean/README.md) and compare with [the audit](../lean/audit.txt). The three modules added 21 audited declarations. The proof dependencies are standard Lean axioms only.

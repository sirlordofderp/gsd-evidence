# When can examples reveal a hidden structure?

12 December 2026 · Investigation 1 · Written arguments with a Lean-checked pruning lemma and reproducible finite certificates. No claim of priority.

## Result in brief

Give a system 25 opaque position names and three complete assignments of five symbols. Tell it that each assignment uses each symbol once in each line of some common hidden square grid. With the particular examples below it can recover all ten lines without being told which positions share a row or column. It then solves a family of new incomplete assignments on those positions.

For grid orders 4, 5 and 7 the **minimum number of suitably chosen complete examples** that can uniquely identify the lines is three. The lower bound below applies at every order at least four. The matching upper bounds here use particular finite witnesses. Most triples at order four fail. This is an existence result for a teacher choosing examples, with no guarantee for arbitrary examples, random draws or other orders.

The grid family, alphabet, shared positions, all-different rule and inference algorithm are supplied. The layout is inferred from evidence. Even the three examples can intentionally encode substantial information. This is an experiment in separating a fixed reasoning procedure from acquired knowledge (H7, H13, H18). It gives a scoped construction relevant to H4. Calling the entire process training-free would hide the acquisition of structure from examples.

## Problem and equivalence

Let X consist of n² distinct names, n ≥ 2. A grid is a bijection from X to [n] × [n]. Its lines are the preimages of individual rows and columns. Two descriptions count as identical if their line families coincide. This forgets ordering and transposition. Conversely the two parallel classes can be recovered from disjointness of lines, and a row and column meet in one point, so no additional coordinate ambiguity is hidden.

Each example is a function X → [n] taking each value once on each line. Only equality within an example matters. Assume at least one compatible grid. A test target uses the same layout but can be any other compatible assignment. The discovery stage sees no target values or mask. A decoder must be allowed to report ambiguity if the data do not force an answer.

## L1 · Why two examples cannot suffice at n ≥ 4

Consider two assignments. If two points have identical ordered pairs of values, exchanging their names preserves both assignments. They cannot share a line. The exchange changes the grid. For example, among the other n−1 points in the first point's row there is a point outside the second point's column. Its adjacency to the exchanged position changes. This proves ambiguity in the collision case and also covers a repeated single example.

Otherwise the n² ordered pairs name all of [n]² exactly once. Independently permuting either value coordinate induces a permutation of X preserving the two equality patterns. Applying it to any compatible grid gives another compatible grid, since symbol names have no significance. If the grid were unique, its adjacency relation would be invariant under all these permutations. Two points sharing either value cannot be adjacent. All ordered pairs of points differing in both coordinates lie in one orbit, because the two ordered unequal symbol pairs can each be mapped to any others by a permutation. Thus all such points would have to be adjacent, since each point has neighbors. Their number per point is (n−1)², while a grid has degree 2(n−1). These are unequal for n ≥ 4. Contradiction.

At n=3 the counts agree. Two orthogonal examples do identify the grid there. The order restriction matters.

## L2 · A hierarchy of reconstruction procedures

**Pair test.** Eliminate a possible edge between positions if they ever have the same symbol. All true adjacencies survive. If every point has exactly 2(n−1) possible neighbors, the graph is exact. For an edge, its endpoints together with their common neighbors form precisely their shared line. This gives the lines uniquely.

Every point has (n−1)² non-neighbors other than itself. Each example eliminates at most n−1 per point. Hence this test needs at least n−1 examples. Equality requires no repeated same-symbol pair across examples, the usual orthogonality condition. For prime n, take coordinates i,j modulo n and examples i+aj for each nonzero a. Every nonaligned pair shares a symbol for exactly one slope, by solving the linear equation in a. This gives an explicit construction at every prime order. It does not establish the minimum for unrestricted reconstruction.

**Line test.** Enumerate the n-subsets carrying all symbols in every example. Each true line is present. For each candidate L and position x require both of the following.

1. Either x belongs to L, or there is a surviving line through x disjoint from L.
2. There is a surviving line through x meeting L in exactly one point.

Remove unsupported lines simultaneously and repeat until stable. A real line always has the parallel line through an outside point and a crossing line through any point. Induction keeps every real line of **every** compatible grid. At exactly 2n remaining lines they must be the true lines, since every grid contributes 2n distinct lines. [Lean proof](../lean/UCFH/Layout.lean) checks preservation and the list cardinality argument given the enumeration hypotheses. The proof assumes candidate completeness and a list of distinct true lines. It does not run the finite search or verify its implementation.

**Global test.** Enumerate partitions into n disjoint candidate lines. Pair two partitions if every cross-intersection has size one. Such a pair gives coordinates for every position. Each position has one line from each partition and every coordinate pair occurs once. Conversely each compatible grid gives an unordered pair of this kind. This is an exact decision procedure. The code builds the partitions from a separate exhaustive transversal generator to cross-check the pruned implementation.

## L3 · Finite witnesses and failures

| Order | Distinct examples | Sets examined | Pair test certifies | Line test certifies | Unique by global test |
|---|---:|---:|---:|---:|---:|
| 3 | 2 | 1 | 1 | 1 | 1 |
| 4 | 2 | 276 | 0 | 0 | 0 |
| 4 | 3 | 2,024 | 2 | 518 | 518 |
| 4 | 4 | 10,626 | 60 | 7,599 | 7,599 |

This census fixes a reference layout by symmetry and takes unordered distinct example partitions modulo independent symbol renamings. Every example has a unique renaming with first row in order. Other possible layouts on the same named positions remain distinct. This normalization is for counting. It never supplies grid coordinates to the reconstruction procedure. See [census](../experiments/layouts.json).

**Order five.** The three assignments below are displayed in true coordinates only for human verification. Concatenate each line of text from left to right, ignoring spaces, to obtain the 25 values.

```text
01234 32041 13402 24310 40123
01234 24103 40321 32014 13402
01234 42301 34120 10432 23014
```

The first assignment gives five buckets of five positions each. Enumerate their 3,125 possible transversals and keep those transversal to the other two assignments. There are 22. One support round deletes 12, leaving ten. The global test independently finds one layout. This suffices together with L1 to prove the stated teaching minimum at order five, conditional on the finite computation. The pair test provably needs at least four. [Exact witness and position permutation](../experiments/witness5.json) · [Search and replay](../experiments/search5.py).

**Transfer test, designed after witness selection.** Permute the 25 positions with seed 619. Infer the ten lines from the permuted examples. Generate every first-row-normalized order-five Latin square by extending compatible row permutations. There are 1,344. Exclude the three example patterns. For each remaining target hide a cycle through four rows and columns plus two leaf edges before passing the 15 visible values to the line-based decoder. Every one of the 1,341 targets is recovered exactly, including 13,410 hidden values. Independent symbol permutation preserves each deduction. These targets exhaust equality patterns for this fixed layout, context and mask. They are related instances, not 1,341 independent learning trials. The count is conditional on the chosen task family. The mask was selected for its provable recoverability, not sampled as representative. [Recovery argument](03-masks.md).

**Order seven.** In [the counterexample](../experiments/challenge.json), 142 common transversals reduce to 133, 130 and finally 129. Only 14 are true lines. The local test stalls. There are 234 complete parallel classes and just one compatible unordered pair among 27,261 pairs. The global test recovers the lines and a fresh target with 14 hidden values. Hence the three-example minimum also holds here, while local completeness fails. This example was found by searching for failure, not by estimating its prevalence. A preliminary 600-trial order-six search with random row extensions found no witness and supports no general inference.

**Ambiguity control.** For n=3, one example 012 120 201 admits the ordinary grid and the grid exchanging positions 0 and 5, which both show 0. Hide just those two positions in the new assignment 021 102 210. The alternative assignment 221 100 210 agrees on every visible position and is valid on the exchanged grid. Both masks are solvable given their own layout. No deterministic solver can choose the correct pair from those observations alone. [Explicit test](../experiments/layouts.py).

## Cost and prior information

Let N=n², m the number of full examples and K the number of common transversals. Each example carries N symbols of ceiling(log₂ n) bits, plus the stable position convention. The pair test takes O(mN²) symbol comparisons, then at most O(N³) elementary adjacency operations to extract lines. The line generator has up to n^n leaves and O(n^n) nodes for n ≥ 2. A simple implementation uses O(mn) symbol operations per leaf. The bit-tag variant also pays for masks up to mn bits. A full pruning pass costs O(K²N) bit inspections on incidence vectors, with at most K deletions across all passes. Storing candidates takes O(KN) bits. The global search may visit up to O(nK^n) partial ordered choices for K ≥ 2. For P partitions, checking pairs takes O(P² n² N) bit operations and storing partitions as masks costs O(PnN) bits. This is potentially exponential. Enumeration, teacher search and solver work are separate costs. No efficiency claim follows from small witness size.

There is also a sample guarantee for the cheaper pair test under an explicit model. Independently permute rows and columns of each of m arbitrary fixed Latin squares uniformly and present all examples on the same position names. For a fixed pair outside a common line, after fixing the two rows and first column, exactly one of the n−1 possible other columns repeats the first symbol. For n ≥ 3 a union bound gives failure probability at most

$$
\frac{n^2(n-1)^2}{2}\left(1-\frac1{n-1}\right)^m.
$$

No independence between pairs is required. This gives O(n(log n + log(1/δ))) examples for error at most δ. It says nothing about the distribution of natural tasks. Deliberately chosen examples and independent random ones answer different questions.

## What would defeat the interpretation?

Remove the grid promise and an unrestricted function can change any hidden value while preserving all observations. Nothing here infers an arbitrary law from finitely many examples. The model receives the constraint language, has stable identifiers and can use expensive search. The next decisive test is whether a frozen procedure can infer which of several plausible constraint families is active, and abstain when the evidence leaves them tied. See the plan and [related work](../REFERENCES.md).

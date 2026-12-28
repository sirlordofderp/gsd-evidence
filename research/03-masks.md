# Which missing positions can always be recovered?

Investigation 1 · Written proof candidate for n ≥ 5. Lean verifies the alternating-pair obstruction under explicit path hypotheses. The full graph classification has not been formalized or independently reviewed.

## A test decided before the answers are seen

A Latin square uses each of n symbols once in every row and column. Fix a set M of hidden cells independently of the values. Call M safe if **every** Latin square is the only Latin square agreeing with it outside M. The decoder knows the line family. A valid completion is promised. There is no obligation to solve inconsistent inputs in this task.

Draw a bipartite graph whose vertices are the rows and columns, and whose edges are the hidden cells. A cycle means a simple cycle. For n ≥ 5 the following conditions are equivalent.

1. M is safe.
2. Every cycle in the graph has length 2(n−1). Forests qualify.
3. In every valid instance, repeatedly filling any cell with a single legal symbol finishes the square.

The largest safe mask has 2n edges. This maximum concerns the best pattern. Four hidden cells can already be fatal. A count of observations alone cannot characterize solvability.

## Proof

**A cycle usually allows a trade.** Suppose there is a cycle of length 2k, with k from 2 to n and k ≠ n−1. Color its edges alternately A and B. These are two disjoint matchings on the same k rows and k columns. The unused rows and columns number either zero or at least two on each side. Complete the two matchings on the unused vertices by the identity and a cyclic shift, so both become perfect and still disjoint.

In the complete bipartite graph the remaining edges form an (n−2)-regular bipartite graph. Every positive-degree regular bipartite graph on equal parts has a perfect matching. Indeed, counting edges from a subset into its neighbors gives Hall’s condition. Equivalently, if a maximum matching missed a left vertex, follow alternating unmatched and matched edges from that vertex. No reachable right vertex can be unmatched, or the path augments. The reachable left set therefore has fewer neighbors than vertices, impossible by edge counting. Remove perfect matchings in succession and use a fresh symbol for each. The result is a Latin square. Swapping A and B on the original cycle alone gives a different square with identical visible data. This proves 1 implies 2. Cycle switching is classical, see the [literature notes](../REFERENCES.md).

**The exceptional graph is sparse.** Under condition 2, take any cycle C. Only one row and one column lie outside it. No disjoint second cycle can fit. A different cycle meeting C in one vertex would need at least 2(n−1)−1 further vertices, more than two. A second cycle sharing at least two vertices supplies a path off C between distinct vertices of C, possibly a chord. Its interior has at most two vertices, hence its length is at most three. Joining it to the shorter arc of C gives a simple cycle of length at most 3+(n−1) = n+2, strictly less than 2(n−1) for n ≥ 5. A length-one path joining adjacent vertices of C would repeat an edge, excluded in a simple graph. Thus there is at most one cycle.

**Fill without search.** A row or column with exactly one hole forces its missing symbol. Stripping leaves leaves either no edges or C. Each remaining vertex on C is missing exactly two distinct symbols. At a hole, intersect the row and column missing sets. The intersection is nonempty by the promise. If every intersection has size two, the two-element sets are equal along every edge, hence the same pair A,B occurs around C. The one row outside C then cannot contain either symbol in any column of C, because both symbols are missing there and the outside row is filled. That leaves one cell for two symbols. Impossible. Some hole is forced. Fill it and the cycle breaks into a forest. At all stages a forced value agrees with every valid completion. Choosing a different forced hole earlier only deletes edges and preserves condition 2. This proves 2 implies 3, and soundness gives 3 implies 1.

**Sharp size bound.** A forest on 2n vertices has at most 2n−1 edges. A graph with one cycle has at most 2n. A cycle on the first n−1 rows and columns plus one leaf edge for the unused row and one for the unused column attains 2n. Consequently the fewest preselected visible entries guaranteeing universal recovery are n²−2n. This is a different quantifier from selecting clues after seeing a particular square.

## Verification boundary and small orders

[Latin.lean](../lean/UCFH/Latin.lean) formalizes the two-completion argument. A difference propagates, swapping a pair of symbols along any path where successive cells share a line with no third difference. If the path family from one cell reaches every column but one and a whole outside row is fixed, a difference at the start is impossible. On the exceptional cycle after leaf filling these path and row hypotheses hold. The graph reduction, matching construction, algorithm and size bound above are written arguments. The Lean statement does not assume that a cognitive floor exists.

At order four the short-path bound can tie the cycle length. For example, three internally disjoint paths of length three between a row and a column form a nine-edge graph whose cycles all have length six. The order-five size formula would incorrectly predict eight. We rely on direct finite enumeration for the small orders. At order three, an entirely hidden pair of rows or columns permits swapping the pair even when no six-cycle occurs. At order two the only unsafe set hides all four cells.

| n | All masks | Safe | Solvable for every table by leaf filling alone | Solvable for every table by single legal symbol | Maximum safe holes |
|---|---:|---:|---:|---:|---:|
| 2 | 16 | 15 | 15 | 15 | 3 |
| 3 | 512 | 454 | 328 | 454 | 6 |
| 4 | 65,536 | 18,449 | 16,145 | 18,449 | 9 |

The graph criterion above matched all masks at n=4. At n=3 add the two-row and two-column exclusions. The census compares each mask against the union of supersets of all pairwise difference sets. Thus the reference answer is independent of the solver. The solver census uses the fact that a wrong candidate is available exactly while both cells that block that symbol in the complete square are hidden. This speeds exhaustive checks and is **not** the inference routine. The separate inference routine receives only visible values. It was checked directly on every order-four table for the six-cycle, on the order-five transfer set, and on larger constructive cases. [Code](../experiments/tables.py) · [counts and witnesses](../experiments/results.json).

## Same budget, opposite answers

Number a 4 by 4 grid from 0 through 15 in row order. Hide 0,1,5,6,8,10. This six-cycle is always recoverable. A baseline waiting for a row or column with one hole cannot start. Now hide 0,1,4,5,10,15. The following two tables agree on every visible entry.

```text
0 1 2 3      1 0 2 3
1 0 3 2      0 1 3 2
2 3 0 1      2 3 0 1
3 2 1 0      3 2 1 0
```

The first table is also the one used for the safe example. At its cell 0 the missing row symbols are 0,1 and the missing column symbols are 0,2. Their intersection forces 0. No extra computation can resolve the second example from its visible values.

## Costs

For a generic square, direct rescanning with known coordinates takes at most O(n⁵) symbol operations and O(n² log n) bits of working storage under a unit-cost index model. Each of at most n² updates scans at most n² cells and n entries per incident line. The incidence-list version in layouts.py scans the 2n lines for membership and reads only the two containing the cell. Hashing is charged expected constant work per bounded-size key. The counts exclude constructing the layout, which is priced [separately](02-hidden-layout.md). The small exhaustive oracle uses O(L² n² + n² 2^(n²)) elementary comparisons and mask operations for L Latin squares, with O(2^(n²)) mask flags plus the tables and difference witnesses. Additional solver checks scale with the number of symbol-normalized tables. These exhaustive algorithms are limited controls, not scalable components of the decoder.

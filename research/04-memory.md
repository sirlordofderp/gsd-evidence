# What does an exact consistency checker have to remember?

Investigation 1 · A specialization of version-space inference and deterministic automaton minimization. See [sources](../REFERENCES.md). The result concerns retained information under a fixed reporting protocol.

## Model

Fix a finite set W of possible worlds, allowed positions D, values V and a total read function r(w,d). A report (d,v) claims r(w,d)=v. All finite streams over D × V are legal, including repeated and conflicting reports. The machine is deterministic, gets one pass, and must decide after any prefix whether some world agrees with all reports. Only its state persists across reports. There is no free clock, access to earlier inputs, transcript, hidden scratch state or external helper. Fixed code and per-update computation are charged separately. In particular a large transition table has real cost.

Write B(h) for the set of surviving worlds after h. The empty history starts at W. A report intersects the current set with its agreeing worlds. Output yes exactly when the set is nonempty. A history need not be retained. Consider only reachable survivor sets.

## M1 · One extra report separates any two distinct survivor sets

For any world w, membership in B(h) is equivalent to the conjunction of current consistency and consistency after each possible single report (d,r(w,d)), taken separately from the same state.

Forward, w itself witnesses every test. Conversely, take an earlier report (d,v). A witness to consistency after adding (d,r(w,d)) must satisfy both reports, so v=r(w,d). Apply this to every earlier report. The witnesses for different tests do not have to coincide. Current consistency handles the empty alphabet and empty world set.

If two histories lead any exact machine to the same state, every such test has the same outcome on both. Thus the survivor sets coincide. Conversely the survivor-set machine is exact. Its reachable states are in bijection with the distinguishable histories modulo equal survivor sets. If their number is K, any exact checker needs at least K states and an abstract K-state implementation exists. This is ceiling(log₂ K) persistent bits with fixed-length encoding. The decoding map from reachable implementation states onto survivor sets commutes with every update, preserves the start and gives the same acceptance output. For a K-state reachable implementation this map is bijective. This is uniqueness up to a renaming of states for one task and one cost, not a unique physical mechanism or a universal energy minimum.

For any new question q on worlds, its possible answers are the image of B(h) under q. An empty image indicates conflict, a singleton gives a forced answer and larger images indicate ambiguity. This includes questions about permanently withheld positions. Supporting such readout needs no additional persistent states beyond an exact checker **in this model**. It may require an expensive decoder and extra transient workspace. No answer is guaranteed to be forced.

[Memory.lean](../lean/UCFH/Memory.lean) checks the semantic reconstruction, canonical checker, factor map, transition compatibility, separation and readout. The finite counting and bijection arguments above are written. The implementation in Lean is a specification using propositions. Python carries out finite enumeration independently.

## Measurements and scaling

| World family | Allowed positions | Reachable states | Persistent bits | Distinct complete visible patterns |
|---|---|---:|---:|---:|
| 3 by 3 Latin | all | 95 | 7 | 12 |
| 4 by 4 Latin | all | 102,882 | 17 | 576 |
| 4 by 4 Latin | ten visible, safe mask | 22,582 | 15 | 576 |
| 4 by 4 Latin | ten visible, unsafe mask | 26,474 | 15 | 528 |
| Permutations of six labels | all | 9,008 | 14 | 720 |

Each count explores the finite closure of the starting bitset under **all** reports, including the transition to inconsistency. For each reachable bitset the program reconstructs it from current and next-step yes/no outputs. The two ten-position protocols both require 15 persistent bits but differ in what is knowable after complete observation. A larger state count can coexist with less ability to identify the world. Compare [the masks](03-masks.md) and [data](../experiments/results.json).

For permutations the independent formula at n ≥ 2 is 1 + n! + the sum over 0 ≤ j ≤ n−2 of binomial(n,j)² j!. Partial matchings leaving at least two positions open have no further forced pairs and hence distinct survivor sets. The last pair is forced if only one position remains. Include one impossible state. This gives 9,008 at six.

**Large n.** The full Latin checker needs Θ(n² log n) persistent bits if update time is unrestricted. For an upper bound store every distinct report in a partial table plus a conflict flag. Search for a compatible square at readout, for example by enumerating at most (n!)^n row choices. For the lower bound, let k=floor(n/3). Build k rows successively. In each row select the first k values greedily. At least n−2k choices remain per cell after excluding used row and column symbols. The remaining n−k positions and symbols form a balanced bipartite availability graph with minimum degree at least n−k−(k−1), at least half its side size. Such a graph has a perfect matching. Small nonempty left subsets see at least half the right side, and subsets larger than half see all right vertices by the degree condition. Choose one matching deterministically. The remaining rows can always be added by decomposing the regular unused column-symbol graph into perfect matchings. This gives at least (n−2k)^(k²) distinct squares, each isolatable by complete reports. The same lower bound applies when a fixed safe mask is permanently hidden, since the visible reports still isolate the square. The logarithm of this count yields the claimed order. It does not follow that a particular update is fast or that any fixed number of bits suffices at all scales.

## Limits

With W explicitly listed, let L=|W| and A=|D||V|. A direct survivor bitset costs L bits. Precomputing report masks uses AL bits and O(AL) equality checks. Each intersection and emptiness check costs O(L) bit operations. The exhaustive state census uses O(KAL) bit work for transitions and signatures with expected hash-table costs and O((K+A)L) bits for masks and states plus indexing and world descriptions. Compiling a direct state-ID transition table instead costs approximately KA ceiling(log₂ K) bits. Seventeen retained bits alone cannot describe the four-by-four checker.

If arbitrary reports cannot follow a history the lower bound can fail. For example, promise only truthful streams for one hidden world. Always accepting solves consistency with one state, although it does not answer hidden queries. If a transcript can be reread, it supplies external memory. If binary reports are replaced by arbitrary predicates without alternatives, two different survivor sets may never be separated. These changes can alter the bound without changing the underlying worlds. This is why M1 cannot establish H11 or H16 in general.

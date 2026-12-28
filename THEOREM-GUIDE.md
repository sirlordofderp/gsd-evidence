# Scoped successors · 25 December 2026

These are written arguments (E4). All unrestricted originals remain open. T8's return-letter example requires at least two letters. T15 identifies a greatest feasible fit without ruling out smaller fits.

## Four scoped results

### T8 · Arrival under fairness

Use finite states, total deterministic actions, a nonempty finite alphabet and a fixed target. The positive weighted regret vanishes exactly at simultaneous minimizers since every summand is nonnegative. This alone says nothing about whether trajectories arrive.

Restrict the graph to states reachable without a hit. Unrestricted avoidance needs and suffices to have a cycle. Under global letter fairness the eventual strongly connected component must contain every label internally. Conversely connect one edge of each label into a closed walk and repeat it. Under state-conditioned fairness, recurrent states are closed under every action, so the obstruction is instead a reachable bottom component of the full graph lying outside the target.

If global fairness forces a hit, each avoiding component lacks an internal label. A schedule covering all labels in every B steps spends at most B−1 consecutive transitions inside each. For at most k components, add k−1 crossings and one final hit, giving kB. A two-letter chain with B−1 idles then an advance attains the bound for B≥2. Require B at least the alphabet size for an infinite schedule. In the return-letter family with m≥2, each forced block of s steps contains one return. Covering m−1 different returns needs a window of at least (m−1)s, attained by cycling them. For a prescribed window track ages and require a live continuation. Hitting once does not imply retention.

### T15 · Common geometry

The complete-record quotient reuses F057 in F054-F059-PROOF-CLOSURE.md and the strict predictive-gap argument of F062-RESEARCH.md. Count those once. Future output equality and zero distance at every common suffix form a right congruence. Any realization maps onto its word classes. At minimum size this map is bijective and preserves the specified distances. Under error ε, both predictive gaps must exceed ε for the two-way correspondence. Distances then agree within ε.

For fixed shared actions on a finite carrier and pair bounds L,U, form W by minimizing U over synchronized predecessor pairs, including the empty word. Any nonexpansive fit p has p≤W. The triangle inequality bounds p by the shortest-path distances C using W. Applying an action to a predecessor witness appends a letter, so W cannot increase. Applying it to a shortest path proves the same for C. Thus C is a pseudometric with C≤U and feasibility is equivalent to L≤C. If output must descend, it must be constant on C-zero classes. In the four-point example the two 5/4 edges force distance at most 5/2 across a required lower bound of 3. Testing direct bounds alone misses this failure.

### T16 and AH11 · Structure and exact size

Require uniform counting margins and exactly the allowed invariant support. Every diagonal orbit P has one positive integer multiplicity. Its contribution above each point of a projected orbit I is |P|/|I|. These equations are sufficient by making indexed copies of P. They assume no free action on the source. Freeness adds stabilizer divisibility.

At an ordinary fixed size, subtract one unit per allowed cell. Residual row and column margins must be nonnegative. Matching the residual unit copies gives the neighborhood inequalities tD(U)≥C(U) in the source notation. Summing group translates preserves support and both uniform margins but multiplies size by the group order. This establishes the equivalence of existence at some size only.

For orbit equations Mc=tb, signed feasible parameters form a subgroup dℤ. Given positive (y,T) and signed (z,d), write t/d=q(T/d)+r with bounded remainder. Then qy+rz solves the equations and becomes positive uniformly over all remainders as q grows. Hence finitely many holes on that lattice. In the coprime 2,3 example positive coefficients permit t=5 and 7 but exclude 6. A minimum size does not imply every larger exact size works. No cognitive threshold follows.

### T21 · Decision risk

With a fixed finite decision problem and loss in [u,v], any fixed policy changes expected loss by at most (v−u) times total variation. Substitute the optimal policy of either law into the other for both directions. Refinement gains sum nonnegative local regrets. Equality requires a shared minimizing action on the positive children of each parent. Ignoring a tag and using the largest branch’s policy loses at most the loss range times the other branches’ mass.

Starting from a uniform diagonal n-by-n law with both margins fixed, total variation equals off-diagonal mass. K positive entries in one column require at least (K−1)δ off-diagonal mass there. The corresponding row requires the same amount on disjoint entries. Therefore K≤min(n, floor(1/(nδ)), 1+floor(η/(2δ))) for TV budget η and positive atom floor 0<δ≤1/n. Symmetric hub transfers of δ attain the bound while preserving the diagonal floor. Losing either margin invalidates that doubling argument. Without an atom floor support can jump while optimal risk remains continuous.

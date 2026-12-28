# Cycle 2 · How much must a system remember to answer the next question?

**Research plan · 12 December 2026 · Private**

[Four-paper reading memo](06-tensor-reading.md) · [Worked example and replay](07-cut-example.md) · [Research agenda](../HYPOTHESES-2026-12-12.md)

**Goal for the cycle.** Prove or refute a limited theorem about exact deduction. Given the rules, what is the smallest memory from which a fixed, untrained procedure can answer every permitted question about unseen facts? Can we construct that memory economically, and can we predict when it must grow?

Start with H7, H11 and H16. H4 motivates a deterministic constructor. H1 and H15 motivate the tests of representation. H5, H10 and H13 become relevant if a single procedure predicts a new scale or transfers to a different rule language. All 23 hypotheses remain open. A state count for a supplied rule family cannot settle general intelligence.

## The observation that changes the plan

[Investigation 1](04-memory.md) separated missing evidence from missing memory and inadequate search. The new [tensor work](06-tensor-reading.md) suggests a geometric way of pricing information across a split. There is an immediate test of sufficiency.

Imagine seeing the first bit of a six-bit string. In one system the next bit repeats it. In a second system three other bits jointly determine it by parity. In our [matched pair](07-cut-example.md), both systems have eight possibilities, identical ranks across all 64 splits and equal tensor prices under invertible local changes of basis. The first observation changes a one-position answer in the first system. In the second, it first changes a three-position answer.

So we will keep two measurements. **How much information crosses the split? How many facts must a question combine for that information to matter?** A useful geometry should predict both, or specify precisely which part of the protocol it forgets.

## 1 · Freeze the task before optimizing it

A world is a word satisfying a supplied finite relation R on named positions. Split the positions into a known observed set P and a future set F. The encoder sees a feasible assignment p on P. Only its state survives. A deterministic decoder must work for all p, with no access to p, the transcript, a training set or an answer oracle. R, P and the protocol are common to all runs. Charge for their representation and any preprocessing.

- A question specifies a set U of at most k positions of F **after** encoding. Return the exact set of joint assignments to U that extend to a world compatible with p. The empty set of answers means contradiction. A singleton means forced. A larger set means ambiguity. The empty-position question tests consistency.
- First allow no more reports. Then allow up to h additional single-position reports before the question. Any still-unread position and value may be chosen, including a value that creates a contradiction. Allow early stopping. No answers are fed back for free. The same decoder must serve every permitted continuation.
- Fix k and h as nonnegative integers. The first theorem prices **persistent state at the marked cut**. Price the initial scan, later transitions, storage of the remaining names and budget, program, temporary workspace and answer output separately. A compressed answer must support exact membership and be compared on identical output requirements.

This differs from [M1](04-memory.md), which admits arbitrary streams, repeats and conflicts and requires a live consistency answer at every prefix. The 102,882 states there are not the comparator for this task.

## 2 · Two theorem targets and a stronger construction

### T1 · Trade later observations for larger joint questions

Let Rₚ be the set of allowed futures after p. For any width m define its signature as the **indexed** list of projected sets πᵤRₚ for every U of size at most m. Keep the coordinate names. Let Nₘ be the number of distinct signatures among feasible p.

> **Target for any finite relation.** With h reports left and a final question of width k, the minimum number of deterministic states at this cut is Nₘ, where m = min(|F|, k+h). Fixed-length storage costs ⌈log₂ Nₘ⌉ bits when a feasible prefix exists.

**Proof route.** If signatures agree, condition the projection on the union of reported and queried coordinates by the report values. This gives the exact requested set. Conversely, if a tuple occurs in just one projection, submit up to h of its values as reports, leaving at most k for the final question. Membership of the remaining tuple distinguishes the two histories. If the entire tuple is reported, use the empty-position consistency test. This gives a lower bound by distinguishability and an abstract upper bound by storing a signature index.

**Obligation beyond counting.** For h ≥ 1, show that conditioning a signature of width m on a report gives a well-defined signature of width m−1 on the remaining positions. The identity min(|F|−1, k+h−1) = m−1 accounts for the cap. Include the empty residual after a contradiction. A fixed narrow signature need not be closed under further reports with an unchanged question width. Test that failure on parity. If the mask varies, the bound is conditional on that mask. Count the mask in an implementation.

### T2 · Compute the profile without listing worlds

Specialize to an affine code R = a + L over a finite field of q elements. All orthogonal complements below use the coordinate dot product over that field on F. Define

```text
D   = projection of L onto F
K   = {z on F for which (0,z) belongs to L}
Bₘ  = span of all u in K⊥ with at most m nonzero coordinates
dₘ  = dim(Bₘ + D⊥) − dim(D⊥).
```

> **Affine target.** Nₘ = q raised to dₘ. A single ordered list of linear tests, with fixed affine offsets, can encode every width at this cut. The width-m encoder stores the first dₘ field elements. No claim of efficient construction for growing m is implicit.

**Proof route.** Each live future is a coset y + K inside the projected affine space a_F + D. Every such coset occurs. Two projected cosets on U agree exactly when their representatives agree on all linear tests annihilating K and supported inside U. Their span over the permitted U is Bₘ. Only differences in D occur, so tests in D⊥ contribute nothing. Rank-nullity on D gives dₘ. Extend an independent list modulo D⊥ in increasing order of support size. Find y from p by a fixed linear section after subtracting the affine offset. For a query, use the supported checks to reconstruct the projected equations and solve them. Include basis changes, offsets and section evaluation in the cost.

**Checks that can break the argument.** At width zero all feasible inputs are indistinguishable. At full width the exponent must equal dim D − dim K, giving precisely the full trellis state count and the cut rank from [Arithmetic tensor geometry, Appendix A](06-tensor-reading.md). With a single observed symbol and a recoverable bit this reduces to a locality question. With several observed symbols, the span across all permitted questions can be larger than the most any single question reveals. A pair of independent copies tests this distinction. Include empty P or F, translated codes, redundant equations, nontrivial D⊥ and nonbinary fields.

### T3 · Does the construction stay useful when the task grows?

Derive an explicit encoder, update and decoder with one deterministic choice of bases per cut, mask and remaining budget. Prove that compressing after each report gives the same answers as recomputing from the entire prefix. Attempt a polynomial construction for fixed m from an explicit constraint matrix. For growing m, establish a restricted tractable class or document the obstruction. A table indexed by every possible history is a valid state-count witness and a poor scaling result.

For a fixed order on a line, record the peak value of log₂ Nₘ across cuts and, separately, the sum weighted by the successive gaps. At full width on affine codes the latter recovers the paper's line formula. At restricted width it is an operational statistic. Test reversal and regrouping before asking whether it has any stronger geometric interpretation. Do not assume it is a spectral functional.

## 3 · Four tests that determine what the theorem would mean

| Research question | Prediction to register before the run | What counts against it |
|---|---|---|
| Representation independence · H1, H15, H23 | One fixed relabeling of positions and symbols, transported through all reports and questions, preserves Nₘ and commutes with every update. Test generator row operations too. | One answer mismatch invalidates the implementation or proposed equivalence. Allowing general tensor basis changes while keeping named reads fixed already fails on the [dual pair](07-cut-example.md). |
| Invariants across domains · H4, H7, H13 | One procedure for signatures and conditioning works on graph-flow constraints, polynomial evaluations over finite fields, then hidden layouts with competing laws. | If labels select a solver or the signature is obtained by exhaustive answers alone, report that dependency. A common exhaustive definition establishes no computational transfer. |
| Computation saved through geometry · H3, H16 | A coordinate order selected using the supplied constraint structure reduces peak state or total work on unseen instances. Compare it with original, random and standard elimination orders. | An advantage that disappears after order search, preprocessing, decoding or index storage is charged does not support a net saving. Report memory and time trade-offs separately. |
| New deductions after a structural change · H5, H10, H11 | Hold the facts, rule and procedure fixed. Predict the first width that distinguishes two histories. Vary question width and report budget separately. Replace an independent constraint with a redundant copy as a control. | If a new answer came from a supplied fact, a changed prior or a new solver, attribute it accordingly. These jumps measure joint information accessible under the interface. They do not establish emergent general reasoning. |

**Stronger prediction.** For the matched pair at dimension r, the marked bit first matters at k+h = 1 versus k+h = r. In the second system a single-position final question should become informative after r−1 suitably chosen extra reports. An arbitrary choice of reports need not suffice. Test both repeated copies and selections covering distinct summands.

### Keep the hidden-grid challenge

Return to the proposed grid versus triples experiment. A valid grid also satisfies its row partition. Even unlimited positive grids cannot eliminate that weaker law. Begin with the union of the two hypothesis classes. For a fixed demonstration transcript, each possible world includes a surviving layout and a compatible target arrangement. Compute signatures on the visible target positions by direct sets. Allow overlapping, unequal rows. The affine rank shortcut needs its own proof here.

First find a demonstration transcript and partial target where the grid forces a symbol and a surviving partition allows alternatives. Then test one-bit validity queries on separate complete arrangements **before the target is drawn**. Count all probes and charge for evaluating them. Such a query is about a rule, not a single target coordinate. Keep it outside h. Freeze the surviving rule set before applying T1. If the label is still needed, report constraint acquisition within a supplied vocabulary. A stronger transfer claim needs an independent rule language and predictions beyond explicit enumeration.

## 4 · Order of work and decision points

| Step | Deliverable | Decision before continuing |
|---|---|---|
| 1 · Challenge originality | Map each quantifier to [trellis states, duality, locality, secret sharing and related work](06-tensor-reading.md). Include one-way communication and nonlinear codes. | If a target is known, cite it as a tool. Focus new effort on construction, costs or a separation the existing theorem leaves open. |
| 2 · Freeze and try to break T1 | Commit the protocol, seeds, exclusions, limits and two independent enumerators. One builds continuation tables directly. One projects residual relations. | Check every nonempty binary relation on three positions, every split and all k,h up to the number of future positions. Compare partitions of inputs, not just counts. Save the smallest differing pair with a distinguishing continuation. |
| 3 · Check T2 and T3 | Compare direct answer sets with finite-field elimination for small affine spaces. Include binary length ≤ 5, ternary length ≤ 4, nonzero offsets, and independent graph and polynomial generators. | Any exact mismatch stops the affected claim. Keep a failure as a regression case. Freeze bounds on larger runs before generating withheld cases. |
| 4 · Proof and implementation | Write the two directions of T1 and the update law in Lean using the existing [proof project](../lean/README.md). Formalize counting separately. Prove T2 on paper, then formalize the annihilator step and audit dependencies. | Report what Lean checks, what remains a written proof, what runs as code and whether the program implements the proved model. No unchecked placeholder in a claimed proof. |
| 5 · Transfer and costs | Run held-out instances with fresh relabelings and the grid experiment. Compare exact forced answers, ambiguity sets, contradictions, errors and abstentions by family and size. | Report the strongest surviving claim, replay commands, counterexamples and a public summary for the site. A timeout is unresolved. A wrong confident answer fails exactness. |

**Accounting.** For f future positions, a naive search over nonzero tests has Σ from j = 1 to m of binomial(f,j) (q−1)ʲ candidates. Enumerating supports and solving for a basis on each can avoid enumerating field values. Either can be expensive. Record field and bit operations, representation of q, persistent bits with rounding, peak scratch space, compiled tables, masks, order search, input and output sizes, and wall time on the same hardware. Include explicit enumeration, direct Gaussian elimination per query and an amortized cached baseline. Report one-shot and repeated-use costs, including the break-even query count. For the linear baseline include joint output conversion on both sides. A smaller register by itself establishes no speedup.

**Withheld evidence.** Exclude the disclosed design examples and all inspected cases from claims about fresh predictions. Commit a manifest of generators, transformations, negative controls, time and memory caps, expected outcomes and stop conditions before revealing the withheld inputs. Log failures as well as successes. Seek an independent replay.

## 5 · What would count as progress toward UCFH?

A first paper could establish a sharp, explicitly constructed memory bound for a class of deductions or a rigorous limit on what a tensor invariant can predict. A stronger step would predict a new deduction or resource threshold on an independently specified domain using one unchanged procedure at a fully accounted cost. A theorem about a universal cognitive floor would still require an independent definition of general capability, justified admissible transformations and a lower bound across a defensible class of systems. No result here selects a universal energy, optimal geometry or unique mind.

**First task on resumption.** Check the prior art for T1 and try to construct a counterexample with just two histories, including the empty-question case. Implement the direct continuation oracle without using the signature formula. Lock its interface before writing the optimized method. Keep the repository private when updating the public research site.

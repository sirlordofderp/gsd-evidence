# Claim-to-evidence map

[Research website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site) · [Original hypotheses](CLAIMS.md) · [Replay instructions](REPRODUCE.md)

All 23 original hypotheses remain open. AH marks a restricted analytical successor. T links to a scoped written argument. The Lean links identify specific ingredients or limits. None certifies an entire original hypothesis. C numbers refer to the [counterexample catalog](COUNTEREXAMPLES.md).

## AH1

[H1 disposition](research/foundation-ascendant/dispositions.csv#L2) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah1)

Canonical finite observable geometry under full declared behavior and distances, not internal ontology.

**Argument**  Identify states with identical full traces. Equal traces agree on the first output and fee and on every continuation. Thus a distance defined solely on those traces descends to the classes.

**Lean**  [Observation.lawful](research/foundation-ascendant/omega26/closeout/Observation.lean#L12) (4.36) · [Observation.coarsest](research/foundation-ascendant/omega26/closeout/Observation.lean#L19) (4.36). Trace stability only. A metric must still be supplied.

**Limit**  Duplicate a state with exactly the same transitions and outputs. Hidden size changes while every trace stays fixed.

## AH3

[H3 disposition](research/foundation-ascendant/dispositions.csv#L4) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah3)

Attainable cost minimum in a predeclared class; physical or cognitive energy not inferred.

**Argument**  List the costs of a finite nonempty feasible class and retain the cheaper candidate at every comparison. Induction gives an attained minimum.

**Lean**  [SharedLaw.optimum](lean/UCFH/SharedLaw.lean#L98) (4.36). A particular sharp feasibility threshold.

**Limit**  Two copies of a minimizing system tie. Over costs 1/n for positive integers n the infimum zero is never attained.

## AH4

[H4 disposition](research/foundation-ascendant/dispositions.csv#L5) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah4)

Mathematical construction of prescribed finite behavior; no claim about constructing general cognition.

**Argument**  For finite worlds and deterministic reports start with all worlds and intersect with each report’s compatible set. Induction on the report list gives exactly the survivors.

**Lean**  [Memory.canonical_run](lean/UCFH/Memory.lean#L48) (4.36) · [Memory.canonical_exact](lean/UCFH/Memory.lean#L57) (4.36). Canonical update and correctness under the supplied readout.

**Limit**  [C3](COUNTEREXAMPLES.md#L8) hides the grid. No deterministic construction can distinguish the two completions from those observations.

## AH5

[H5 disposition](research/foundation-ascendant/dispositions.csv#L6) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah5)

Conditional finite relation between retained and recovered information; costs and identifiability matter.

**Argument**  At fixed budget let k be the number of distinct answer vectors on affordable queries. Exact encoding needs at least k codes since a shared code gives identical answers. Storing a representative per vector suffices.

**Lean**  [Observation.retain](research/foundation-ascendant/omega26/closeout/Observation.lean#L35) (4.36) · [Observation.sufficient](research/foundation-ascendant/omega26/closeout/Observation.lean#L41) (4.36). Necessity and representative decoding.

**Limit**  [C1](COUNTEREXAMPLES.md#L6) has equal cell counts and unequal numbers of distinct views. Counts alone cannot determine recovery.

## AH7

[H7 disposition](research/foundation-ascendant/dispositions.csv#L8) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah7)

Distinguish premises and consequences; shared-label compatibility can constrain joint semantics.

**Argument**  A finite premise set restricts the possible worlds. A conclusion is forced when every survivor satisfies it. One fixed survivor representation can answer multiple queries.

**Lean**  [Memory.readout](lean/UCFH/Memory.lean#L90) (4.36). Exact query possibilities given decoded survivors.

**Limit**  [C7](COUNTEREXAMPLES.md#L12) allows a row-only explanation alongside the stronger rule. Positive examples need not entail that rule.

## T8

[H8 disposition](research/foundation-ascendant/dispositions.csv#L9) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#t8)

Exact finite deterministic target inevitability under stated fairness, sharp bounded-fair deadline; possible arrival is not guaranteed arrival.

**Argument**  [T8 · Arrival under fairness](THEOREM-GUIDE.md#L7-L13)

**Lean**  [Operational.behavior_step](field/formal/Legacy/Operational.lean#L40) (4.8). Behavioral equivalence survives a step. The fairness and sharp deadline proof is written.

**Limit**  At a start state let one letter loop and another hit. Repeating the first forever defeats mere reachability.

## AH9

[H9 disposition](research/foundation-ascendant/dispositions.csv#L10) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah9)

Canonical minimal predictive quotient under fixed contract, not unique optimal architecture from cost alone.

**Argument**  Equal future traces define stable classes. Any deterministic exact summary must separate unequal traces. If it has exactly as many reachable codes as classes, its surjection onto classes is bijective.

**Lean**  [Observation.coarsest](research/foundation-ascendant/omega26/closeout/Observation.lean#L19) (4.36) · [Memory.separation](lean/UCFH/Memory.lean#L82) (4.36). Stable relations and a survivor-set separation result.

**Limit**  [C6](COUNTEREXAMPLES.md#L11) removes inconsistent continuations. The one-state acceptor then suffices for consistency, changing the minimum.

## AH10

[H10 disposition](research/foundation-ascendant/dispositions.csv#L11) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah10)

Measure observation and representation scale under a fixed contract; hidden size and predictive geometry differ.

**Argument**  Increasing the observation budget only adds queries. Agreement on the larger set implies agreement on the smaller one, so the partition refines.

**Lean**  [Observation.nested](research/foundation-ascendant/omega26/closeout/Observation.lean#L32) (4.36). Budget nesting.

**Limit**  Add any number of constant-output queries. The budget can grow without a single new distinction.

## AH11

[H11 disposition](research/foundation-ascendant/dispositions.csv#L12) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah11)

Conditional finite resource/cardinality floor, not universal cognition threshold.

**Argument**  [T16 and AH11 · Structure and exact size](THEOREM-GUIDE.md#L21-L27)

**Lean**  [Memory.separation](lean/UCFH/Memory.lean#L82) (4.36) · [Observation.retain](research/foundation-ascendant/omega26/closeout/Observation.lean#L35) (4.36). A distinct answer requires a distinct code. The orbit-size argument is written.

**Limit**  Positive sums 2a+3b admit 5 and 7 but skip 6. Crossing the first feasible size does not guarantee exact feasibility.

## AH12

[H12 disposition](research/foundation-ascendant/dispositions.csv#L13) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah12)

Calibrated expected drift yields elapsed-time bounds; proximity alone does not order time. No actual training claim.

**Argument**  Let T be a hitting time. Suppose a nonnegative integrable stopped potential drops in conditional expectation by at least d > 0 on each pre-hit step. Summing expected drops through n bounds d times the sum of P(T > i) for i below n by the initial expectation. Monotone convergence bounds E[T].

**Lean**  [GSD40.HittingDelay.infinite_expected_hitting_time](field/formal/GSD/Batch40/track5/AtlasB40HittingDelay.lean#L118) (4.8). A divergent example, not the positive drift theorem.

**Limit**  A state one edge from the target with success probability 0.01 per independent retry takes 100 steps on average. A deterministic two-edge route takes two.

## AH13

[H13 disposition](research/foundation-ascendant/dispositions.csv#L14) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah13)

Structural finite abstraction defined by stable equivalence and declared readout; depends on task.

**Argument**  Use trace classes as abstract states. Equality of immediate outputs and equality of successor classes make the induced transition and output independent of representative.

**Lean**  [Observation.lawful](research/foundation-ascendant/omega26/closeout/Observation.lean#L12) (4.36) · [Operational.quotient_refines](field/formal/Legacy/Operational.lean#L70) (4.8). Transition stability and quotient refinement.

**Limit**  Two states with the same current output can step to different outputs. A current-output partition then fails.

## T15

[H15 disposition](research/foundation-ascendant/dispositions.csv#L16) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#t15)

Canonical minimal joint behavioral-metric realization and exact robust dynamic common-geometry feasibility under stated finite contract.

**Argument**  [T15 · Common geometry](THEOREM-GUIDE.md#L15-L19)

**Lean**  [Observation.lawful](research/foundation-ascendant/omega26/closeout/Observation.lean#L12) (4.36) · [Observation.coarsest](research/foundation-ascendant/omega26/closeout/Observation.lean#L19) (4.36). Behavioral quotient ingredients. Metric feasibility and robustness are written.

**Limit**  Two upper bounds of 5/4 along a path contradict an endpoint lower bound of 3 by the triangle inequality.

## T16

[H16 disposition](research/foundation-ascendant/dispositions.csv#L17) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#t16)

Structural versus exact-resource feasibility under specified finite group actions and support; arithmetic periods/holes.

**Argument**  [T16 and AH11 · Structure and exact size](THEOREM-GUIDE.md#L21-L27)

**Lean**  [GSD34.DiagonalOrbits.orbit_average](field/formal/GSD/Batch34/track2/AtlasB34DiagonalOrbits.lean#L46) (4.8). Counts diagonal orbits. Multiplicity and eventual feasibility are written.

**Limit**  With positive coefficients, 2a+3b misses 6 despite attaining 5. See AH11.

## AH18

[H18 disposition](research/foundation-ascendant/dispositions.csv#L19) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah18)

Formal entailment under supplied assumptions versus independent factual acquisition.

**Argument**  In a finite model enumerate the worlds satisfying the supplied premises. If adding the negation leaves none, every original survivor satisfies the conclusion.

**Lean**  [Memory.reconstruct](lean/UCFH/Memory.lean#L20) (4.36) · [Memory.readout](lean/UCFH/Memory.lean#L90) (4.36). Reconstruction and query semantics only.

**Limit**  Two surviving worlds disagreeing on an unseen bit defeat any unique deduction of that bit.

## AH19

[H19 disposition](research/foundation-ascendant/dispositions.csv#L20) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah19)

Compatible independently specified objectives may have joint optimizer; not universal cognitive optimality.

**Argument**  For finitely many objectives with attained minima, subtract each minimum. A positively weighted sum of these nonnegative regrets vanishes exactly on the intersection of the minimizer sets.

**Lean**  [SharedLaw.incompatible](lean/UCFH/SharedLaw.lean#L111) (4.36). A simultaneous feasibility obstruction.

**Limit**  On {0,1}, minimize x and 1−x. Each has a minimizer and none is shared.

## AH20

[H20 disposition](research/foundation-ascendant/dispositions.csv#L21) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah20)

Invariant selection constrained by symmetry; goals and preferences not inferred from structural symmetry.

**Argument**  An equivariant selector at a base point must be fixed by its stabilizer. Conversely transport a permitted fixed choice around a transitive orbit. Two transports differ by a stabilizer element, so the result is well defined under equivariant permissions.

**Lean**  [GSD6.OrbitChoice.equivariant_choice_iff_fixed](field/formal/GSD/Batch06/track1/OrbitChoice.lean#L7) (4.8). Transitive selection criterion only.

**Limit**  An input fixed by a swap of two allowed outputs admits no equivariant deterministic choice between them.

## T21

[H21 disposition](research/foundation-ascendant/dispositions.csv#L22) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#t21)

Continuous finite decision risk versus discontinuous exact distinctions; sharp calibrated support bounds, not universal capability scaling.

**Argument**  [T21 · Decision risk](THEOREM-GUIDE.md#L29-L33)

**Lean**  [CSC07.Risk.variation_bound](field/formal/Thoth/Batch07/track4/PolicyRisk.lean#L7) (4.8). One-sided fixed-cost inequality. Optimal risk and sharp support are written.

**Limit**  Move arbitrarily little positive mass from a point to a second point. Support jumps from one to two even for constant zero loss.

## AH23

[H23 disposition](research/foundation-ascendant/dispositions.csv#L24) · [Website](https://generative-structural-dynamics.sirlordofderp.chatgpt.site/foundations.html#ah23)

Common lossless relabeling preserves finite semantics; independent shared-label alignment can alter entailments.

**Argument**  Transport all labels, predictions and readouts by the same bijection. Applying its inverse recovers every original answer, preserving agreement.

**Lean**  [GSD29.StableLabelBudget.relabel_valid](field/formal/GSD/Batch29/track4/StableLabelBudget.lean#L247) (4.8). Validity under a common relabeling.

**Limit**  Two sources both say 0. Flip only the second label without translating its decoder and apparent agreement becomes disagreement.

## Pending

- H2 · Objective invariants for fixed contracts exist; discovery versus invention is not established.
- H6 · Observable geometry and persistence can be distinguished, but no independent cognitive geometry or measured approach to it.
- H14 · Existing mathematics and behavior supply no consciousness measure or validated connection.
- H17 · Historical provenance only; supervised or supplied changes do not establish independently originated structural improvement.
- H22 · Restricted representational overlap is compatible with many explanations, not evidence of one universal target.

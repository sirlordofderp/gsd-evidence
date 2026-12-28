# Literature and scope

## Cycle 2 · Tensor geometry and exact deduction

The [four-paper reading memo](research/06-tensor-reading.md) links the pinned PDFs, theorem numbers, proof ideas and limits of the December 12 release. It also records the earlier work on trellises, code duality, rectangularity, secret sharing and locality that bears on the [proposed theorem targets](research/05-next-cycle.md).

## Investigation 1

Checked 12 December 2026. These are primary sources or author surveys consulted for scope. The comparison is preliminary. There is no priority claim or reproduction of published benchmarks.

- Tom M. Mitchell, [Version Spaces: A Candidate Elimination Approach to Rule Learning](https://ijcai.org/proceedings/1977/68), IJCAI 1977, abstract and opening problem statement. Prior work on retaining hypotheses compatible with examples. The survivor construction is a direct use of that idea.
- Jean Berstel, Luc Boasson, Olivier Carton and Isabelle Fagnot, [Minimization of automata](https://arxiv.org/pdf/1010.5318v3), §2, especially Proposition 2.1. Nerode equivalence supplies the standard comparison for distinguishable histories. M1 gives a short separating test for this particular alphabet.
- Nicolas Beldiceanu and Helmut Simonis, [A Model Seeker: Extracting Global Constraint Models From Positive Examples](https://icon-fet.cs.kuleuven.be/sites/default/files/pubs/beldiceanu12a-model_a.pdf), abstract and experimental table including orthogonal Latin squares and Sudoku. This is close precedent for inferring structure within a supplied constraint library. Our test asks about uniqueness on opaque positions under a specific grid prior.
- Antonio Blanca, Zongchen Chen, Daniel Štefankovič and Eric Vigoda, [Structure Learning of H-colorings](https://arxiv.org/abs/1708.05118), abstract and [§3.3](https://arxiv.org/pdf/1708.05118). Graph recovery from proper colorings is a direct comparison for the pair test. Their random-sampling model and graph classes differ from our chosen examples and square grids.
- Hamed Hatami and Yingjie Qian, [Teaching dimension, VC dimension, and critical sets in Latin squares](https://arxiv.org/pdf/1606.00032v2), abstract and §1. Critical sets concern revealing entries to identify a particular square. E1 asks for a single mask safe for all squares. L1–L3 instead reveal whole examples to identify the layout.
- Nicholas J. Cavenagh and Ian M. Wanless, [There are asymptotically the same number of Latin squares of each parity](https://arxiv.org/pdf/1610.06262v1), pp. 3–4, discussion of row cycles and switching. E1 uses switching with the roles of symbols and rows interchanged. Their parity result is not used.
- Koustuv Sinha et al., [CLUTRR: A Diagnostic Benchmark for Inductive Reasoning from Text](https://aclanthology.org/D19-1458/), EMNLP-IJCNLP 2019, abstract. Useful comparison for separating relationship extraction and rule inference. We deliberately remove natural language here.

Next review should check common transversal methods, simultaneous orthogonal resolutions, nonadaptive erasure patterns and constraint acquisition under hidden coordinate permutations. Before claiming novelty, compare exact quantifiers and search beyond these starting sources.

# The same cut ranks can hide very different deductions

**Design check for [cycle 2](05-next-cycle.md) · 12 December 2026.** Written argument and a small exhaustive check. No independent review, Lean proof or priority claim. This example is about the information in a query. It makes no claim about the intelligence of a solver.

## A six-bit example

Read the first bit of an allowed six-bit string and hide the other five. A question names some of the hidden positions and asks which joint assignments remain possible. When can the answer depend on the bit we read?

- In the first system the strings are `(a, a, b, a+b, c, a+c)`. Arithmetic is modulo two. Asking for the second bit is enough. It must equal the first.
- In the second they are `(s, t, u, u, v, v)` with `s = t+u+v`. Even two positions leave at least one of the three summands unobserved. A repeated pair can tell us that two bits agree, but it cannot tell us anything about **s**. Three suitably chosen positions suffice.

Both have eight strings, four continuations per first bit and two distinct sets of full continuations. Even cutting the six positions into two groups **in every possible way** gives equal matrix ranks for the two systems. The smallest question that can expose the first bit still changes from one position to three.

## A family with an arbitrarily large gap

For every integer r ≥ 2 take independent binary digits a and b₂ through bᵣ. Form a length 2r linear code C by listing a twice and then the pairs (bᵢ, a+bᵢ). The dual consists of precisely the strings

```text
(s, t, u₂, u₂, …, uᵣ, uᵣ)    with    s = t + u₂ + … + uᵣ.
```

Indeed, the coefficient of each bᵢ in the binary dot product forces equality within its pair. The coefficient of a gives the remaining equation. Both codes have dimension r, and both first bits occur equally often.

**First distinguishing question.** In C the second coordinate copies a. In the dual any selection of fewer than r future coordinates omits at least one of the r distinct summands. Toggle that missing free summand, including both copies where applicable, and flip s. This pairs completions of the selected coordinates across both values of s. Choosing t and one coordinate from every pair reveals s. Thus the first difference occurs at 1 versus r. This concerns *some* question of that size, not every selection.

**Why every cut matches.** Put a one on every allowed string and zero elsewhere in a binary-indexed tensor over the complex numbers. Apply the unnormalized two-by-two Walsh matrix with rows (1,1) and (1,−1) separately on each coordinate. The coefficient at v becomes

```text
sum over w in C of (−1)^(v·w) = |C| if v belongs to the dual and 0 otherwise.
```

For v outside the dual, translation by a word with odd dot product pairs opposite signs. At every cut this transform is invertible on the row side and on the column side. The nonzero scalar does not change rank. The same argument in both directions preserves any tensor price monotone under local linear maps at those fixed sites. This Fourier identity is classical [coding theory](https://arxiv.org/abs/0911.5508). The finite argument uses no new preprint theorem.

**Why the questions can differ.** A Walsh matrix sends a basis symbol to a superposition of symbols. Reading the same named bit before and after the transform is a different operation. A bijection of symbols that carries every report and query along with it would preserve the answers. This distinction is the control for H1 and H15.

**Why r is a useful target.** In any dimension-r linear code with a nonconstant marked bit recoverable from the others, the marked generator column lies in the span of the remaining columns. A basis chosen from those columns has at most r members. Their values determine the bit. If a set of columns does not span the marked column, a linear functional vanishing on that set and taking value one on the marked column pairs the two fibers. The example reaches the largest possible first distinguishing size under these assumptions. This is closely related to recovery locality.

## Replay

From the repository root run `python experiments/cut_example.py` with Python 3.10 or later. The [script](../experiments/cut_example.py) constructs the dual by orthogonality, checks the transform entrywise, lists row supports at every cut and verifies that unequal nonempty supports are disjoint before counting ranks. It compares literal projected sets under both first-bit values without using the proposed general dimension formula.

| r | Strings per code | Cuts checked, including trivial and complementary | Nonempty future subsets per code | First distinguishing size, C / dual |
|---|---:|---:|---:|---:|
| 2 | 4 | 16 | 7 | 1 / 2 |
| 3 | 8 | 64 | 31 | 1 / 3 |
| 4 | 16 | 256 | 127 | 1 / 4 |
| 5 | 32 | 1,024 | 511 | 1 / 5 |

Recorded with Python 3.12.16. These four sizes are disclosed design examples. Exclude them from the withheld tests. The [reading notes](06-tensor-reading.md) explain the connection to the Gaussian cut formula and its limits.

# From shared indices to periods

**Reading memo · 12 December 2026 · [Cycle 2 plan](05-next-cycle.md)**

The [release history](https://github.com/openai/math/blob/main/history.md#december-12-2026) connects an earlier tensor geometry paper to three manuscripts on arithmetic geometry and transcendence. The useful move for us is to specify which transformations preserve which observations, then prove what survives. Only one result below directly measures a state space like ours.

I used the [repository at 0a7d702](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1) for all four PDFs. The three December directories say December 11, their title pages say December 9 and the announcement is dated December 12. The first paper is from November 24. Page numbers below refer to the manuscripts. This is a targeted reading of definitions, theorem statements, examples and proof arguments. The release contains AI-generated preprints at varying stages of verification. I have not independently verified the full proofs or replayed their Lean projects. Our initial proof should stand even if a manuscript changes.

## 1 · What does a shared fact cost?

[Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf) · 86 pages · Theorem 1.1 and opening examples, pp. 2–3. Proposition 5.2 and Theorem 5.3, pp. 23–27. Theorem 6.1, pp. 27–28.

Group tensor legs at each site. The underlying spectral point adds on direct sums, multiplies on products and cannot increase under local linear restrictions. The price is a scaled logarithm of this point. A binary wire is normalized to the distance between its endpoints. In a Euclidean flat, a common q-valued index on a finite set V must then cost W(V) log₂ q, where W is normalized mean width.

The proof of Theorem 5.3 first exploits convexity in the position of an added copy. At an occupied site the copy is local. Inside the convex hull the upper bound follows by convexity and dropping the copy gives the lower bound. The proof then identifies the width law. A unit equilateral triangle costs 1.5 for one common bit but 3 for three independent edge bits. Existence of the required flat and the conditional price law have different proof obligations. The [Lean chart statement](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/LinearAlgebra/SpectralBooks/SpectralFlatLaw.lean#L98-L104) illustrates the importance of retaining the hypotheses.

**Use in UCFH.** Distinguish copies of a constraint from independent constraints. Fix coordinates and the underlying operations before computing a price. A duplicate observation can leave a feasible set unchanged while still costing time to read. A chosen Euclidean placement needs independent justification before it can say anything about H3. The paper does not supply that placement.

## 2 · Which cuts count states?

[Arithmetic tensor geometry](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf) · 104 pages · Theorem 1.1 and Corollary 1.2, pp. 2–3. Appendix A, Theorem A.1 and proof, pp. 92–97.

**Main result in context.** For a fixed planar product Y of shared indices, write its nth tensor power as Z + G + L. The corollary assumes dyadic Z with b denominator bits, G entrywise divisible by 2^q, b/q tending to zero and vanishing relative Frobenius error in L. If Z is a sum of 2^o(n) restrictions of wire products, the largest weighted wire length is at least n w(Y) − o(n). The logarithmic overhead from summing that many terms is sublinear. This gives a lower bound within a specified approximation model. No inference about noisy demonstrations or CPU time follows.

**The result to isolate.** Take a subgroup C of a finite product of abelian groups, or a translate. Its tensor has one entry for each allowed word and zero elsewhere. Split its coordinates into S and the complement R. Write π for projection. Appendix A gives

```text
r(S) = rank of the S-by-R flattening = |π_S C| |π_R C| / |C|.
H(C,x) = (√(2π)/2) E_g ∫ log₂ r({j | g·x_j > t}) dt,    g standard Gaussian.
```

The first equality counts states in a code trellis. The possible suffixes of a feasible prefix form a coset of the suffixes compatible with a zero prefix in the underlying subgroup. Two such rows coincide or are disjoint. Counting distinct nonzero rows therefore computes rank. The authors credit earlier work by Forney and Trott. The integral formula adds a geometric result for an ordinary spectral system on a whole Euclidean flat. Its proof uses projected orders, a zonotope and matching bounds for collecting and distributing indices.

**A deduction we can check independently.** On a line with successive gaps Δᵢ, each separating interval has length |g| Δᵢ and reversing the direction complements the cut. Since E|g| = √(2/π), the integral reduces to Σᵢ Δᵢ log₂ r(prefix i). For unit gaps this sums the information at successive cuts. It is neither a peak memory estimate nor the number of computational steps. The finite state proof in the [plan](05-next-cycle.md) needs only the row argument.

**Two distinct limits.** The paper's p. 3 example compares a d-valued diagonal and a sum of three wires. All three cut ranks agree. At d = 32 the latter has upper price log₂(31) + 1.5 log₂(3) below the former's 7.5. Hence the code formula cannot be applied to arbitrary tensors. Our [binary pair](07-cut-example.md) goes in a different direction. Even on codes that agree in price, the question size needed to expose a fact can differ. This is why the interrogation protocol belongs in the theorem.

## 3 · When can two descriptions be compared at once?

[Adelic comparison for tensors and Hodge filtrations](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf) · 218 pages · Theorem A.1, pp. 5–7. Sections H1 and H10, pp. 180–183 and 212–215.

Theorem A.1 works over a totally imaginary number field. For a nonzero tensor it relates a global functional H to distributions of local measurements Pᵥ for λ > 0. With natural logarithms the gap H + λ log Fᵥ − Pᵥ is nonnegative. The weighted sum of expected gaps is bounded by λ times the logarithmic height. This follows by summing the local inequality with the other inequality in part (3). The local size uses Euclidean norms at infinity and a maximum at finite places. A global bound need not give equality place by place.

Theorem H.1 uses a further setting of polarized integral variations of weight zero, restrictions on the packets, the height budget (H1), and a prescribed list of admissible tests. At each scale a common selection of embeddings and auxiliary data works for the whole list. The squared displacements have equal limits in the specified sense. The proof's calibration and passage to limits matter. Agreement at a finite size under freely chosen transformations is much weaker.

**Use in UCFH.** Choose one correspondence for a whole family of reports, updates and joint questions before seeing the withheld answers. Quantifier order matters. A different fit for each test cannot certify equivalence of two mechanisms. This is a design rule. Our finite problems have no specified number field, height control or Hodge variation.

## 4 · What does a symmetry actually preserve?

[Monodromy and algebraic relations among periods](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026/paper.pdf) · 125 pages · pp. 2–3, Theorem 5.5 on p. 34, Theorem 7.3 on pp. 41–42, §8.8 on p. 56.

The opening example compares powers of t with corresponding powers of tᵐ. Evaluation at zero has the same kernel, although vanishing orders scale by m. A single coarse observation loses the distinction. The paper invokes the preceding manuscript's arithmetic transport and uses transverse filtrations to control finer measurements. Theorem 5.5 still requires finite prescribed measurements and the packet assumptions.

Theorem 7.3 concerns a compatible Betti, de Rham and 2-adic system at a number-field point. The connected component of the Zariski closure of the dyadic Galois image descends to a rational group G. Algebraic-coefficient polynomial relations at the inverse comparison matrix persist along its G-orbit, giving a transcendence-degree lower bound of dim G. Passing from polynomial relations to linear ones uses sums of tensor powers with the same action. The implication is one-way. A lower bound does not identify the entire algebraic locus.

**Use in UCFH.** Test the same relabeling on individual facts, joint facts and interventions. Include a transformation that preserves ranks while changing what a named report means. Neither a matching score nor a matching kernel establishes H15. We are borrowing the question about preserved observations. We have no period comparison map for a reasoning system.

## Prior work to settle before any originality claim

| Source and scope checked | What already belongs to the literature | Comparison needed |
|---|---|---|
| [Forney & Trott, §V, Theorem 5.2](https://arxiv.org/pdf/cs/0408038#page=12) | State spaces of group codes as quotients | Match the full-query endpoint and credit it as baseline. |
| [Forney, Codes on Graphs](https://arxiv.org/abs/0911.5508) | Fourier duality for codes | Separate the classical transform from the operational question. |
| [Sidorenko, Martin & Honary, abstract](https://doi.org/10.1109/18.749021) | Rectangularity for nonlinear codes | Check exactly when unequal rows can overlap before using a rank shortcut. |
| [Kurihara, Uyematsu & Matsumoto, Theorem 9](https://www.rmatsumoto.org/repository/e95-a_11_2067.pdf) | Relative weights and what subsets can reveal about secrets | Compare a worst single subset with one encoder that must serve every permitted subset. |
| [Tan et al., Theorem 4](https://cse.hkust.edu.hk/faculty/cding/JOURNALS/dcc231.pdf#page=11) | Recovery locality and low-weight dual words | Compare single-symbol recovery with the dimension of the joint space of tests for a block of observed symbols. |

Next search terms include almost affine codes, generalized trellis complexity, matroid connectivity, low-weight dual subcodes, functional index coding and one-way communication complexity. If the exact characterization already exists, adopt the theorem, cite it and move the research question to the cost of construction and transfer to nonlinear tasks.

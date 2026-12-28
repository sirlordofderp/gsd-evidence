"""Render the public map. CI checks drift, including source line moves."""
import csv
from pathlib import Path
import re
import sys

definitions = {
    "Memory": "lean/UCFH/Memory.lean",
    "SharedLaw": "lean/UCFH/SharedLaw.lean",
    "Observation": "research/foundation-ascendant/omega26/closeout/Observation.lean",
    "Operational": "field/formal/Legacy/Operational.lean",
}
with open("field/declarations.csv", encoding="utf8") as f:
    index = {r["declaration"]:"field/formal/"+r["module"] for r in csv.DictReader(f)}


def declaration(key):
    prefix, name = key.rsplit(".",1)
    path = definitions[prefix] if prefix in definitions else index[key]
    lines = Path(path).read_text(encoding="utf8").splitlines()
    [line] = [i for i,s in enumerate(lines,1) if re.search(r"\b(?:theorem|lemma) "+name+r"\b",s)]
    version = "4.8" if path.startswith("field/") else "4.36"
    return f"[{key}]({path}#L{line}) ({version})"


# Each row gives the argument, scoped Lean connection and a limit.
entries = {
"AH1": ("Identify states with identical full traces. Equal traces agree on the first output and fee and on every continuation. Thus a distance defined solely on those traces descends to the classes.",
"Observation.lawful Observation.coarsest", "Trace stability only. A metric must still be supplied.",
"Duplicate a state with exactly the same transitions and outputs. Hidden size changes while every trace stays fixed."),
"AH3": ("List the costs of a finite nonempty feasible class and retain the cheaper candidate at every comparison. Induction gives an attained minimum.",
"SharedLaw.optimum", "A particular sharp feasibility threshold.",
"Two copies of a minimizing system tie. Over costs 1/n for positive integers n the infimum zero is never attained."),
"AH4": ("For finite worlds and deterministic reports start with all worlds and intersect with each report’s compatible set. Induction on the report list gives exactly the survivors.",
"Memory.canonical_run Memory.canonical_exact", "Canonical update and correctness under the supplied readout.",
"C3 hides the grid. No deterministic construction can distinguish the two completions from those observations."),
"AH5": ("At fixed budget let k be the number of distinct answer vectors on affordable queries. Exact encoding needs at least k codes since a shared code gives identical answers. Storing a representative per vector suffices.",
"Observation.retain Observation.sufficient", "Necessity and representative decoding.",
"C1 has equal cell counts and unequal numbers of distinct views. Counts alone cannot determine recovery."),
"AH7": ("A finite premise set restricts the possible worlds. A conclusion is forced when every survivor satisfies it. One fixed survivor representation can answer multiple queries.",
"Memory.readout", "Exact query possibilities given decoded survivors.",
"C7 allows a row-only explanation alongside the stronger rule. Positive examples need not entail that rule."),
"T8": ("7-13", "Operational.behavior_step", "Behavioral equivalence survives a step. The fairness and sharp deadline proof is written.",
"At a start state let one letter loop and another hit. Repeating the first forever defeats mere reachability."),
"AH9": ("Equal future traces define stable classes. Any deterministic exact summary must separate unequal traces. If it has exactly as many reachable codes as classes, its surjection onto classes is bijective.",
"Observation.coarsest Memory.separation", "Stable relations and a survivor-set separation result.",
"C6 removes inconsistent continuations. The one-state acceptor then suffices for consistency, changing the minimum."),
"AH10": ("Increasing the observation budget only adds queries. Agreement on the larger set implies agreement on the smaller one, so the partition refines.",
"Observation.nested", "Budget nesting.",
"Add any number of constant-output queries. The budget can grow without a single new distinction."),
"AH11": ("21-27", "Memory.separation Observation.retain", "A distinct answer requires a distinct code. The orbit-size argument is written.",
"Positive sums 2a+3b admit 5 and 7 but skip 6. Crossing the first feasible size does not guarantee exact feasibility."),
"AH12": ("Let T be a hitting time. Suppose a nonnegative integrable stopped potential drops in conditional expectation by at least d > 0 on each pre-hit step. Summing expected drops through n bounds d times the sum of P(T > i) for i below n by the initial expectation. Monotone convergence bounds E[T].",
"GSD40.HittingDelay.infinite_expected_hitting_time", "A divergent example, not the positive drift theorem.",
"A state one edge from the target with success probability 0.01 per independent retry takes 100 steps on average. A deterministic two-edge route takes two."),
"AH13": ("Use trace classes as abstract states. Equality of immediate outputs and equality of successor classes make the induced transition and output independent of representative.",
"Observation.lawful Operational.quotient_refines", "Transition stability and quotient refinement.",
"Two states with the same current output can step to different outputs. A current-output partition then fails."),
"T15": ("15-19", "Observation.lawful Observation.coarsest", "Behavioral quotient ingredients. Metric feasibility and robustness are written.",
"Two upper bounds of 5/4 along a path contradict an endpoint lower bound of 3 by the triangle inequality."),
"T16": ("21-27", "GSD34.DiagonalOrbits.orbit_average", "Counts diagonal orbits. Multiplicity and eventual feasibility are written.",
"With positive coefficients, 2a+3b misses 6 despite attaining 5. See AH11."),
"AH18": ("In a finite model enumerate the worlds satisfying the supplied premises. If adding the negation leaves none, every original survivor satisfies the conclusion.",
"Memory.reconstruct Memory.readout", "Reconstruction and query semantics only.",
"Two surviving worlds disagreeing on an unseen bit defeat any unique deduction of that bit."),
"AH19": ("For finitely many objectives with attained minima, subtract each minimum. A positively weighted sum of these nonnegative regrets vanishes exactly on the intersection of the minimizer sets.",
"SharedLaw.incompatible", "A simultaneous feasibility obstruction.",
"On {0,1}, minimize x and 1−x. Each has a minimizer and none is shared."),
"AH20": ("An equivariant selector at a base point must be fixed by its stabilizer. Conversely transport a permitted fixed choice around a transitive orbit. Two transports differ by a stabilizer element, so the result is well defined under equivariant permissions.",
"GSD6.OrbitChoice.equivariant_choice_iff_fixed", "Transitive selection criterion only.",
"An input fixed by a swap of two allowed outputs admits no equivariant deterministic choice between them."),
"T21": ("29-33", "CSC07.Risk.variation_bound", "One-sided fixed-cost inequality. Optimal risk and sharp support are written.",
"Move arbitrarily little positive mass from a point to a second point. Support jumps from one to two even for constant zero loss."),
"AH23": ("Transport all labels, predictions and readouts by the same bijection. Applying its inverse recovers every original answer, preserving agreement.",
"GSD29.StableLabelBudget.relabel_valid", "Validity under a common relabeling.",
"Two sources both say 0. Flip only the second label without translating its decoder and apparent agreement becomes disagreement."),
}

base = "https://generative-structural-dynamics.sirlordofderp.chatgpt.site"
out = ["# Claim-to-evidence map", "",
       f"[Research website]({base}) · [Original hypotheses](CLAIMS.md) · [Replay instructions](REPRODUCE.md)", "",
       "All 23 original hypotheses remain open. AH marks a restricted analytical successor. T links to a scoped written argument. The Lean links identify specific ingredients or limits. None certifies an entire original hypothesis. C numbers refer to the [counterexample catalog](COUNTEREXAMPLES.md).", ""]
source = "research/foundation-ascendant/dispositions.csv"
with open(source, encoding="utf8") as f:
    rows = list(csv.reader(f))[1:]
if len(rows)!=23 or {r[2] for r in rows} != set(entries)|{"Pending"}:
    raise ValueError("Disposition mismatch")
guide = Path("THEOREM-GUIDE.md").read_text(encoding="utf8").splitlines()
for n, (h, status, key, scope) in enumerate(rows,1):
    if (h,status) != (f"H{n}","OPEN"):
        raise ValueError(h)
    if key=="Pending":
        continue
    argument, names, role, limit = entries[key]
    if argument[0].isdigit():
        start,end = map(int,argument.split("-"))
        if key not in guide[start-1] or end>len(guide):
            raise ValueError(key)
        argument = f"[{guide[start-1][4:]}](THEOREM-GUIDE.md#L{start}-L{end})"
    limit = re.sub(r"^C([1-7]) ",lambda m:f"[C{m[1]}](COUNTEREXAMPLES.md#L{5+int(m[1])}) ",limit)
    out.extend([f"## {key}", "", f"[{h} disposition]({source}#L{n+1}) · [Website]({base}/foundations.html#{key.lower()})", "",
                scope, "", "**Argument**  "+argument, "", "**Lean**  "+" · ".join(map(declaration,names.split()))+". "+role,
                "", "**Limit**  "+limit, ""])
out += ["## Pending", ""]+[f"- {h} · {scope}" for h,_,key,scope in rows if key=="Pending"]
text = "\n".join(out)+"\n"
target = Path("EVIDENCE.md")
if sys.argv[1:]==["--write"]:
    target.write_text(text, encoding="utf8", newline="\n")
elif target.read_text(encoding="utf8") != text:
    raise ValueError("Run python -IB ci/map.py --write and review changes")
print(len(entries), "scoped entries")


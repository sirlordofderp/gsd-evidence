# Experiment replay

## Cycle 2 planning example

Run `python cut_example.py` from this directory. The script checks both codes at four small sizes and prints a summary without modifying files. See the [expected counts and limits](../research/07-cut-example.md). The general theorem tests are planned.

## Investigation 1

Use CPython 3.12.16 for exact replay of seeded examples. All scripts use the standard library. Run from this directory with assertions enabled. The default commands compare new outputs with the tracked JSON. The optional --write flag replaces the expected file and is for deliberate regeneration only.

```sh
python tables.py
python layouts.py
python search5.py
python challenge.py
```

| Script | Scope | Stored output |
| --- | --- | --- |
| tables.py | All order 2–4 masks, independent pair differences, forced moves, leaf baseline, reachable bitsets, permutations, larger examples | [results.json](results.json) |
| layouts.py | Exhaustive small layout comparisons, one ambiguous context and prime-order transfer for 12 relabelings per size, seeds 0–11 | [layouts.json](layouts.json) |
| search5.py | Search for selected teaching triples, seed 20261212, up to 500 trials. Separate transfer over all other symbol patterns at a fixed mask, position seed 619 | [witness5.json](witness5.json) |
| challenge.py | Targeted search over triples of cyclic tables with permuted axes, seed 111, 600-trial cap | [challenge.json](challenge.json) |

The [initial design](../research/01-design.md) predates the mask and memory census. Layout acquisition, witness searches and the transfer experiment were exploratory follow-ups. Seed 111 and order seven were retained after exploratory searches across several orders. These examples cannot estimate population success rates. The independent partition enumerator does not prune by local support. Both algorithms rely on the same mathematical grid promise.

The timing sample records one Windows x64 replay including process start, verification and I/O. Peak working sets were sampled from Windows process counters approximately every 40 ms and are approximate. They are distinct from the state lower bound. Full enumeration grows rapidly. [Cost analysis](../research/02-hidden-layout.md) · [mask costs](../research/03-masks.md) · [memory costs](../research/04-memory.md).

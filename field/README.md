# Historical proof collections

[GSD](GSD.md) · [CSC and Thoth](Thoth.md) · [Historical](Legacy.md)

Use the [statement index](declarations.csv) alongside the [scope and exclusions](scope.csv) and [correction statuses](anchors.csv). Rows without mappings remain unclassified. VREV-061, VREV-072 and VREV-111 remain on hold. Historical checks reflect earlier Windows runs. The Linux exception remains open. The files retain their original module paths because imports can cross collections. Legacy modules are historical dependencies, not new findings.

| Lean 4.8.0 collection | Modules | Name checks |
|---|---:|---:|
| Original historical | 131 | 561 |
| Recovered historical | 15 | 59 |
| GSD additions | 326 | 1,761 |
| Thoth additions | 78 | 333 |
| Total | 550 | 2,714 |

There are 2,713 distinct qualified names. MathlibCubeSeparation checks the imported UCFH.Wave36.all_nonzero_parity_dimension again. The earlier 163-module replay is included here. The separate [Lean 4.36.0 project](../lean/README.md) has 36 checks. Keep those counts independent.

## Reproduce

From the repository root with Python 3.10 or later, run the integrity check. It does no compilation.

~~~sh
python field/verify.py
~~~

For compilation, use a separate prepared Mathlib checkout at b5eba595428809e96f3ed113bc7ba776c5f801ac with its Lean 4.8.0 toolchain and dependencies built or cached. From that checkout run the following, replacing the path with this repository's absolute path.

~~~sh
lake env python /path/to/field/verify.py --module Operational
lake env python /path/to/field/verify.py --replay
~~~

The runner stages copies in temporary storage, resolves local imports, appends the indexed axiom commands and checks their outputs. It permits propext, Classical.choice and Quot.sound. Keep Mathlib and the standard-library development isolated. The checked statements do not certify implementation fidelity, physical calibration or general learning.

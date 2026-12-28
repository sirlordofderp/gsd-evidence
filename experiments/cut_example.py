"""Small planning check. Run from the repository root with Python 3.10+.

All subsets are bit masks. Bit 0 is the observed position. Compute the dual
by its definition, then compare row supports and projected answer sets.
No external data, matrix library or candidate dimension formula is used.
"""


def check(condition, message):
    if not condition:
        raise AssertionError(message)


def code(r):
    words = set()
    for seed in range(1 << r):
        a = seed & 1
        word = a | (a << 1)
        for i in range(1, r):
            b = (seed >> i) & 1
            word |= (b | ((a ^ b) << 1)) << (2 * i)
        words.add(word)
    return words


def walsh(words, mask):
    return sum((-1) ** ((word & mask).bit_count()) for word in words)


def cut_rank(words, mask):
    rows = {}
    for w in words:
        rows.setdefault(w & mask, set()).add(w & ~mask)
    # The distinct nonzero rows must have disjoint supports for this count.
    supports = {frozenset(row) for row in rows.values()}
    check(sum(map(len, supports)) == len(set().union(*supports)),
          ("overlapping unequal rows", mask))
    return len(supports)


def first_difference(words, n):
    left = [w for w in words if not w & 1]
    right = [w for w in words if w & 1]
    check(left and len(left) == len(right), "unbalanced or missing prefix")
    sizes = [mask.bit_count() for mask in range(2, 1 << n, 2)
             if {w & mask for w in left} != {w & mask for w in right}]
    return min(sizes, default=None)


def run(r):
    n = 2 * r
    masks = range(1 << n)
    primal = code(r)
    dual = {v for v in masks if all((v & w).bit_count() % 2 == 0 for w in primal)}
    check(len(primal) == len(dual) == 1 << r, ("size", r))
    for mask in masks:
        check(walsh(primal, mask) == len(primal) * (mask in dual),
              ("Walsh identity", r, mask))
        check(cut_rank(primal, mask) == cut_rank(dual, mask),
              ("cut mismatch", r, mask))
    sizes = first_difference(primal, n), first_difference(dual, n)
    check(sizes == (1, r), ("first difference", r, sizes))
    print(f"r={r}  words/side={len(primal)}  cuts={len(masks)}  "
          f"nonempty future subsets/side={len(masks)//2-1}  first={sizes}")


if __name__ == "__main__":
    for dimension in range(2, 6):
        run(dimension)

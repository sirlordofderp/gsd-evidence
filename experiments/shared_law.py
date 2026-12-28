"""Independent C33 check using exact Fourier–Motzkin elimination. Stdlib only."""
from fractions import Fraction as Q
from itertools import product
import json


def possible(n, selected, R, q):
    # Inequalities use a.x <= b. Scale q by the mass of ALL atoms.
    rows = set()
    for i in range(n):
        unit = tuple(Q(j == i) for j in range(n))
        rows.add((unit, R))
        rows.add((tuple(-v for v in unit), Q(-1)))
        if i in selected:
            rows.add((tuple(q-v for v in unit), Q(0)))
    for _ in range(n):
        # Divide by absolute leading coefficient, then cancel +1 with -1.
        pos, neg, zero = set(), set(), set()
        for a, b in rows:
            t = a[0]
            if t == 0:
                zero.add((a[1:], b))
            else:
                (pos if t > 0 else neg).add((tuple(x/abs(t) for x in a[1:]), b/abs(t)))
        rows = zero
        for (p, u), (m, v) in product(pos, neg):
            a = tuple(x+y for x, y in zip(p, m))
            if not any(a):
                if u+v < 0:
                    return False
            else:
                rows.add((a, u+v))
    return all(b >= 0 for _, b in rows)


def main():
    checks = proper = full = 0
    for n in range(2, 6):
        for R in (Q(1), Q(5, 4), Q(2), Q(7, 2)):
            boundary = R / ((n-1)*R + 1)
            subsets = [tuple(i for i in range(n) if mask >> i & 1)
                       for mask in range(1 << n)]
            for s in subsets:
                k = len(s)
                limit = R / (k*R + n-k)
                for q in sorted({Q(1,n), boundary, limit, limit+Q(1,101)}):
                    result = possible(n, s, R, q)
                    assert result == (not s or q <= limit), (n, s, R, q)
                    checks += 1
                    if q == boundary and R > 1:
                        assert result == (k < n)
                        proper += int(result)
                        full += int(not result)
                # Verify the direct witness at equality using original atom indices.
                w = [R if i in s else Q(1) for i in range(n)]
                assert all(w[i]/sum(w) == limit for i in s)
    print(json.dumps(dict(linear_feasibility_checks=checks, proper_feasible=proper,
                          full_infeasible=full, sizes=[2,3,4,5]), indent=2))


if __name__ == '__main__':
    main()

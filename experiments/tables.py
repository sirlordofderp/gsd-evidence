"""Exact checks, standard library only. Bit i of a mask means cell i is hidden."""
import argparse
import json
from collections import Counter
from itertools import combinations, permutations
from math import factorial
from pathlib import Path


def cells(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def latin(n):
    """Build row permutations compatible with earlier rows."""
    rows = list(permutations(range(n)))
    def extend(t):
        if len(t) == n*n:
            yield t
            return
        for row in rows:
            if all(x not in t[j::n] for j, x in enumerate(row)):
                yield from extend(t + row)
    return list(extend(()))


def solve(n, visible, leaf_only=False):
    """Input consists solely of the shape and visible values. Promise: completable."""
    known = dict(visible)
    while len(known) < n*n:
        for i in range(n*n):
            if i in known:
                continue
            r, c = divmod(i,n)
            row = {known[j] for j in range(r*n,r*n+n) if j in known}
            col = {known[j] for j in range(c,n*n,n) if j in known}
            if leaf_only and max(len(row),len(col)) < n-1:
                continue
            choices = set(range(n)) - row - col
            if len(choices) == 1:
                known[i] = choices.pop()
                break
        else:
            return None
    return tuple(known[i] for i in range(n*n))


def upward(n, bases):
    """All masks containing a base as a subset, via Boolean-lattice transform."""
    out = bytearray(1 << (n*n))
    for mask in bases:
        out[mask] = 1
    for i in range(n*n):
        bit = 1 << i
        for mask in range(len(out)):
            if mask & bit:
                out[mask] |= out[mask ^ bit]
    return out


def forbidden(n):
    """Generate simple even cycles and the order-three rectangular obstructions."""
    for k in range(2,n+1):
        if k == n-1:
            continue
        for rows in permutations(range(n),k):
            for cols in permutations(range(n),k):
                yield sum(1 << (n*rows[i]+j) for i in range(k)
                          for j in (cols[i],cols[i-1]))
    if n == 3:
        for omit in range(3):
            for axis in (0,1):
                yield sum(1 << i for i in range(9) if divmod(i,3)[axis] != omit)


def cycle(n,k):
    return sum((1 << (n*r+r)) | (1 << (n*r+(r+1)%k)) for r in range(k))


def observations(t,mask):
    return {i:x for i,x in enumerate(t) if not (mask >> i & 1)}


def census(n,worlds):
    # Independent oracle. A pair is indistinguishable iff its differences are hidden.
    diffs = {}
    for a,b in combinations(worlds,2):
        m = sum(1<<i for i,(x,y) in enumerate(zip(a,b)) if x != y)
        diffs.setdefault(m,(a,b))
    bad = upward(n,diffs)
    predicted = upward(n,forbidden(n))
    failures = [m for m in range(len(bad)) if bad[m] != predicted[m]]
    assert not failures, (n, len(failures), failures[:3])
    reps = [t for t in worlds if t[:n]==tuple(range(n))]
    assert len(reps)*factorial(n) == len(worlds)
    # For each table test whether singleton propagation succeeds at every mask.
    # At cell i, each alternative value has exactly two blockers in the full
    # table. It remains possible iff both blockers are still holes.
    all_ok = bytearray([1])*len(bad)
    for t in reps:
        blockers = []
        for i,x in enumerate(t):
            row,col=divmod(i,n)
            blockers.append([sum(1<<j for j,y in enumerate(t)
                                 if y == z and (j//n == row or j%n == col))
                             for z in range(n) if z != x])
        ok = bytearray(len(bad))
        ok[0] = 1
        for m in range(1,len(bad)):
            for i in cells(m):
                if all(m & b != b for b in blockers[i]):
                    ok[m] = ok[m ^ (1<<i)]
                    break
            all_ok[m] &= ok[m]
    assert all(ok != b for ok,b in zip(all_ok,bad))
    # An entirely separate leaf test ignores the symbols.
    lines = [sum(1<<j for j in range(n*n) if divmod(j,n)[axis]==v)
             for axis in (0,1) for v in range(n)]
    leaf = bytearray(len(bad))
    leaf[0]=1
    for m in range(1,len(bad)):
        for line in lines:
            if (m & line).bit_count()==1:
                leaf[m]=leaf[m ^ (m & line)]
                break
    safe = Counter(m.bit_count() for m,b in enumerate(bad) if not b)
    assert all(not b or not l for b,l in zip(bad,leaf))
    out = dict(tables=len(worlds),pairs=len(worlds)*(len(worlds)-1)//2,
               masks=len(bad),universal=sum(safe.values()),by_holes=dict(sorted(safe.items())),
               singleton_universal=sum(all_ok),leaf_universal=sum(leaf),
               representative_checks=len(reps)*len(bad),max_hidden=max(safe))
    if n>=3:
        good=cycle(n,n-1)
        assert not bad[good] and not leaf[good]
        for t in worlds:
            assert solve(n,observations(t,good))==t
            assert solve(n,observations(t,good),True) is None
        if n==4:
            wrong=51 | (1<<10) | (1<<15)  # a 2x2 rectangle and two diagonal holes
            assert bad[wrong] and wrong.bit_count()==good.bit_count()
            pair=next(ab for d,ab in diffs.items() if (d & wrong)==d)
            out['equal_size'] = dict(safe_cells=list(cells(good)), unsafe_cells=list(cells(wrong)),
                                      distinct_completions=pair)
    return out


def memory(worlds, n, mask=0):
    """All reachable states and one-report signatures of an exact checker."""
    width = len(worlds[0])
    reports = [sum(1<<j for j,t in enumerate(worlds) if t[i]==x)
               for i in range(width) if not (mask>>i & 1) for x in range(n)]
    start=(1<<len(worlds))-1
    seen={start}
    todo=[start]
    while todo:
        state=todo.pop()
        for report in reports:
            nxt=state & report
            if nxt not in seen:
                seen.add(nxt)
                todo.append(nxt)
    # Compare every reachable state with the reconstruction from its signature.
    # d chooses the observed position, x the symbol. Empty input alphabet
    # needs the separate current accept flag.
    for s in seen:
        reconstructed=start if s else 0
        for report in reports:
            if not s & report:
                reconstructed &= ~report
        assert s==reconstructed
    restrictions=len({tuple(v for i,v in enumerate(w) if not (mask>>i & 1)) for w in worlds})
    return dict(worlds=len(worlds),states=len(seen),bits=(len(seen)-1).bit_length(),
                report_types=len(reports),transitions=len(reports)*len(seen),
                complete_visible_patterns=restrictions)


def stress():
    results=[]
    for n in (5,6,7,8,11,16,23,32):
        # n-1 cycle plus two leaves. Independent permutations of each coordinate.
        m=cycle(n,n-1) | (1<<(n*(n-1))) | (1<<(n-1))
        for a,b in ((1,1),(-1,1),(1,-1),(-1,-1)):
            world=tuple((a*i+b*j+3)%n for i in range(n) for j in range(n))
            assert solve(n,observations(world,m))==world
            assert solve(n,observations(world,m),True) is None
        results.append([n,m.bit_count(),4])
    return results


def main():
    out={'latin':{},'memory':{}}
    for n,expected in ((2,2),(3,12),(4,576)):
        worlds=latin(n)
        assert len(worlds)==expected
        out['latin'][n]=census(n,worlds)
        out['memory']['latin'+str(n)]=memory(worlds,n)
        if n==4:
            for label,m in [('safe',cycle(4,3)),('unsafe',51|(1<<10)|(1<<15)),('none_visible',65535)]:
                out['memory'][label]=memory(worlds,n,m)
    for n in range(2,7):
        out['memory']['permutation'+str(n)]=memory(list(permutations(range(n))),n)
    out['larger_examples_n_holes_cases']=stress()
    return out


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Checks require Python without -O')
    p=argparse.ArgumentParser()
    p.add_argument('--write',action='store_true')
    args=p.parse_args()
    data=json.dumps(main(),indent=2)+'\n'
    target=Path(__file__).with_name('results.json')
    if args.write:
        target.write_text(data,encoding='utf8',newline='\n')
    else:
        assert data==target.read_text(encoding='utf8')
    print('All checks passed.')

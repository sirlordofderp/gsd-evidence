"""Infer unlabeled rows/columns from complete examples on opaque positions."""
import itertools as it
import json
from collections import Counter
from pathlib import Path
from random import Random
from tables import latin


def board(n):
    return frozenset(frozenset(i for i in range(n*n) if divmod(i,n)[axis]==v)
                     for axis in (0,1) for v in range(n))


def recover(n,examples):
    """Certified pair coverage, conditional on the existence of a common grid."""
    neighbors = [{j for j in range(n*n) if i!=j and
                  all(t[i]!=t[j] for t in examples)} for i in range(n*n)]
    if any(len(js)!=2*(n-1) for js in neighbors):
        return None
    lines = set()
    for i,js in enumerate(neighbors):
        for j in js:
            line = frozenset({i,j} | (js & neighbors[j]))
            if len(line)!=n:
                raise ValueError('Incompatible examples')
            lines.add(line)
    return frozenset(lines)


def infer(lines, n, known):
    """No access to underlying coordinates. Use only supplied all-different lines."""
    v = dict(known)
    while len(v)<n*n:
        for cell in range(n*n):
            if cell in v:
                continue
            allowed=set(range(n))-{v[j] for line in lines if cell in line
                                   for j in line if j in v}
            if not allowed:
                raise ValueError('Conflicting reports')
            if len(allowed)==1:
                v[cell]=allowed.pop()
                break
        else:
            return None
    return tuple(v[i] for i in range(n*n))


def possible_lines(n,examples):
    # Assign a separate bit to each (example, value) pair after the first.
    tags=[sum(1<<(j*n+t[i]) for j,t in enumerate(examples[1:])) for i in range(n*n)]
    buckets=[[(1<<i,tags[i]) for i,x in enumerate(examples[0]) if x==a] for a in range(n)]
    def visit(a,chosen,seen):
        if a==n:
            yield chosen
            return
        for cell,tag in buckets[a]:
            if not tag & seen:
                yield from visit(a+1,chosen|cell,seen|tag)
    return list(visit(0,0,0))


def prune(n,examples):
    """A real line has a parallel and a crossing line through every outside point.
    Inside points have a crossing line. Delete unsupported lines to a fixed point."""
    lines=possible_lines(n,examples)
    full=(1<<(n*n))-1
    while True:
        keep=[]
        for line in lines:
            parallel=line
            crossing=0
            for other in lines:
                shared=line & other
                if not shared:
                    parallel |= other
                elif shared.bit_count()==1:
                    crossing |= other
                if parallel==crossing==full:
                    keep.append(line)
                    break
        if len(keep)==len(lines):
            return frozenset(frozenset(i for i in range(n*n) if l>>i&1) for l in keep)
        lines=keep


def layouts(n, examples, stats=None):
    """Exhaustive oracle. Two orthogonal partitions by common transversals."""
    buckets=[[i for i,x in enumerate(examples[0]) if x==a] for a in range(n)]
    candidates=[sum(1<<i for i in t) for t in it.product(*buckets)
                if all(len({s[i] for i in t})==n for s in examples[1:])]
    by_point=[[l for l in candidates if l>>i & 1] for i in range(n*n)]
    def partitions(rest,partial):
        if not rest:
            yield partial
            return
        i=(rest & -rest).bit_length()-1
        for line in by_point[i]:
            if rest & line == line:
                yield from partitions(rest ^ line,partial+(line,))
    parts=list(partitions((1<<(n*n))-1,()))
    if stats is not None:
        stats.update(partitions=len(parts),candidate_lines=len(candidates))
    for p,q in it.combinations(parts,2):
        if all((x&y).bit_count()==1 for x in p for y in q):
            yield p+q


def census(n):
    reps=[s for s in latin(n) if s[:n]==tuple(range(n))]
    result={}
    for k in range(2,min(n,len(reps))+1):
        counts=Counter()
        witness=None
        residual=None
        for examples in it.combinations(reps,k):
            found=recover(n,examples)
            if found is not None:
                assert found==board(n)
                counts['coverage']+=1
            filtered=prune(n,examples)
            assert board(n)<=filtered
            solved=len(filtered)==2*n
            counts['pruning']+=int(solved)
            gen=layouts(n,examples)
            assert next(gen,None) is not None
            if next(gen,None) is None:
                counts['unique']+=1
                if found is None and witness is None:
                    witness=examples
                if not solved and residual is None:
                    residual=examples
            else:
                assert found is None and not solved
                counts['ambiguous']+=1
        result[k]=dict(total=counts['unique']+counts['ambiguous'],
                       unique=counts['unique'],coverage=counts['coverage'],
                       pruning=counts['pruning'],unique_without_coverage=witness,
                       unique_without_pruning=residual)
    return result


def transfer(n, seed):
    rng=Random(seed)
    # Only the data generator knows the coordinate permutation and hidden rule.
    order=list(range(n*n))
    rng.shuffle(order)
    def encode(table):
        labels=list(range(n))
        rng.shuffle(labels)
        return tuple(labels[table[i]] for i in order)
    examples=[encode([(i+a*j)%n for i in range(n) for j in range(n)])
              for a in range(1,n)]
    lines=recover(n,examples)
    truth=frozenset(frozenset(j for j,i in enumerate(order) if i in line) for line in board(n))
    assert lines==truth and recover(n,examples[:-1]) is None
    # Nonlinear permutation of columns makes the target equality partition new.
    perm=[1,0,*range(2,n)]
    target=encode([(i+perm[j])%n for i in range(n) for j in range(n)])
    def pattern(t):
        return tuple(t.index(x) for x in t)
    assert all(pattern(target)!=pattern(t) for t in examples)
    holes={i*n+j for i in range(n-1) for j in (i,(i+1)%(n-1))}
    holes.update([(n-1)*n,n-1])
    known={i:x for i,x in enumerate(target) if order[i] not in holes}
    assert infer(lines,n,known)==target
    return len(holes)


def counterexample():
    # The two candidate grids differ by swapping equal positions of a demo.
    n=3
    true=board(n)
    demo=tuple((i+j)%n for i in range(n) for j in range(n))
    a,b=0,5
    sub={a:b,b:a}
    alt=frozenset(frozenset(sub.get(i,i) for i in line) for line in true)
    assert true!=alt and demo[a]==demo[b] and recover(n,[demo]) is None
    t=tuple((i+2*j)%n for i in range(n) for j in range(n))
    visible={i:x for i,x in enumerate(t) if i not in sub}
    other=tuple(t[sub.get(i,i)] for i in range(n*n))
    assert t!=other and infer(true,n,visible)==t and infer(alt,n,visible)==other
    return dict(example=demo,hidden=[a,b],first=t,second=other)


def main():
    primes=(5,7,11,13,17,19,23)
    return dict(layouts={n:census(n) for n in (3,4)},ambiguous=counterexample(),
                hidden_correct_by_order={n:sum(transfer(n,seed) for seed in range(12)) for n in primes})


if __name__=='__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Enable assertions')
    data=json.dumps(main(),indent=2)+'\n'
    path=Path(__file__).with_name('layouts.json')
    if sys.argv[1:]==['--write']:
        path.write_text(data,encoding='utf8',newline='\n')
    else:
        assert data==path.read_text(encoding='utf8')
    print('Layout checks passed.')

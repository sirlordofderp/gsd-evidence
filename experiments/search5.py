"""A bounded witness search. Sampling finds examples, not probability estimates."""
import json
from itertools import permutations
from random import Random
from pathlib import Path
from layouts import board, layouts, prune, recover, possible_lines, infer


def squares():
    rows=list(permutations(range(5)))
    def extend(t):
        if len(t)==25:
            yield t
            return
        for p in rows:
            if all(v not in t[i::5] for i,v in enumerate(p)):
                yield from extend(t+p)
    return list(extend(rows[0]))


def search():
    pool=squares()
    assert len(pool)==1344
    goal=board(5)
    rng=Random(20261212)
    out={}
    for i in range(1,501):
        examples=rng.sample(pool,3)
        filtered=prune(5,examples)
        assert goal<=filtered and recover(5,examples) is None
        label='pruning_sufficient' if filtered==goal else 'pruning_inconclusive'
        if label in out:
            continue
        gen=layouts(5,examples)
        assert next(gen,None) is not None
        if next(gen,None) is None:
            out[label]=dict(trial=i,lines_before=len(possible_lines(5,examples)),
                            lines_after=len(filtered),examples=examples)
        if len(out)==2:
            break
    # Additional transfer test, designed AFTER finding the contexts. Only
    # positions are permuted, and the withheld values never enter prune().
    context=out['pruning_sufficient']['examples']
    perm=Random(619).sample(range(25),25)
    def hide_axes(t):
        return tuple(t[i] for i in perm)
    lines=prune(5, [hide_axes(t) for t in context])
    assert len(lines)==10
    mask={5*r+c for r in range(4) for c in (r,(r+1)%4)} | {4,20}
    hidden=[i for i,c in enumerate(perm) if c in mask]
    assert len(hidden)==10
    # Score only targets with a genuinely new equality pattern.
    done=0
    for t in pool:
        if t in context:
            continue
        target=hide_axes(t)
        visible={i:v for i,v in enumerate(target) if i not in hidden}
        predicted=infer(lines,5,visible)
        assert predicted==target
        done+=1
    assert done==1341
    out['transfer']=dict(targets=done, hidden=hidden, recovered=done*len(hidden),
                         permutation=perm)
    return out


if __name__=='__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Enable assertions')
    data=json.dumps(search(),indent=2)+'\n'
    path=Path(__file__).with_name('witness5.json')
    if sys.argv[1:]==['--write']:
        path.write_text(data,encoding='utf8',newline='\n')
    else:
        assert data==path.read_text(encoding='utf8')
    print('Order-five search replayed.')

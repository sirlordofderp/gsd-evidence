"""Adversarial search for a uniquely identifiable layout where local support stalls."""
from random import Random
from pathlib import Path
import json
from layouts import board, layouts, prune, possible_lines, infer


def search():
    n=7
    rng=Random(111)
    truth=board(n)
    def example():
        row=rng.sample(range(n),n)
        col=rng.sample(range(n),n)
        return tuple((r+c)%n for r in row for c in col)
    for i in range(1,601):
        context=[example() for _ in range(3)]
        # Swapping identical position signatures preserves all examples.
        if len(set(zip(*context)))<n*n:
            continue
        filtered=prune(n,context)
        assert truth<=filtered
        if filtered==truth:
            continue
        stats={}
        compatible=list(layouts(n,context,stats))
        if len(compatible)==1:
            recovered=frozenset(frozenset(j for j in range(n*n) if line>>j & 1)
                                for line in compatible[0])
            assert recovered==truth
            # Unseen target with independently scrambled positions within each axis.
            target=example()
            assert all(any((ex[0]==v)!=(target[0]==w) for v,w in zip(ex,target))
                       for ex in context)
            holes={r*n+c for r in range(n-1) for c in (r,(r+1)%(n-1))}
            holes.update([(n-1)*n,n-1])
            known={j:x for j,x in enumerate(target) if j not in holes}
            assert infer(recovered,n,known)==target
            return dict(trial=i, before=len(possible_lines(n,context)),
                        after=len(filtered), **stats, grids=len(compatible),
                        examples=context, target=target, hidden=sorted(holes))
    raise AssertionError('No witness in budget')


if __name__=='__main__':
    import sys
    if not __debug__:
        raise RuntimeError('Enable assertions')
    data=json.dumps(search(),indent=2)+'\n'
    path=Path(__file__).with_name('challenge.json')
    if sys.argv[1:]==['--write']:
        path.write_text(data,encoding='utf8',newline='\n')
    else:
        assert data==path.read_text(encoding='utf8')
    print('Challenge replayed.')

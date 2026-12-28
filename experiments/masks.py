"""Exhaustive order-four comparison. Cell numbers start at zero in row-major order."""
from itertools import permutations

def extend(rows=()):
    if len(rows)==4:
        yield sum(rows,())
        return
    for row in permutations(range(4)):
        if all(all(x!=y for x,y in zip(row,old)) for old in rows):
            yield from extend(rows+(row,))

def count(worlds,hidden):
    return len({tuple(v for i,v in enumerate(w) if i not in hidden) for w in worlds})

worlds=list(extend())
counts=[len(worlds),count(worlds,{0,1,5,6,8,10}),count(worlds,{0,1,4,5,10,15})]
if counts!=[576,576,528]:
    raise SystemExit(counts)
print(*counts)

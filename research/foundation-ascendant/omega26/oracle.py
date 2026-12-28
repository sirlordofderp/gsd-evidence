"""Independent comparison of O150 with actual finite permutations, two labels."""
from itertools import product, combinations_with_replacement, permutations
from functools import lru_cache
from collections import Counter
import json

@lru_cache(None)
def possible(size, m, acts, B):
    # Canonical names for prepared representatives by relabeling each fiber.
    labels = (0,)*size[0]+(1,)*size[1]
    initial = [(x*size[0]+j, B) for x in range(2) for j in range(m[x])]
    for ps in product(permutations(range(sum(size))), repeat=len(acts)):
        todo = initial.copy()
        seen = set()
        while todo:
            y,b = todo.pop()
            if (y,b) in seen:
                continue
            seen.add((y,b))
            x = labels[y]
            bad = False
            for p,(a,c) in zip(ps,acts):
                if b >= c[x]:
                    if labels[p[y]] != a[x]:
                        bad = True
                        break
                    todo.append((p[y], b-c[x]))
            if bad:
                break
        else:
            return True
    return False

def predict(m,acts,B):
    f = [m]*(B+1)
    while True:
        g = [tuple(max([m[x]]+[sum(f[b-c[u]][u] for u in range(2)
             if a[u]==x and c[u]<=b) for a,c in acts]) for x in range(2)) for b in range(B+1)]
        if g==f or sum(g[-1])>4:
            return g[-1]
        f=g

def run():
    actions=list(product(product(range(2),repeat=2),product(range(3),repeat=2)))
    counts=Counter()
    for k in range(3):
        for acts in combinations_with_replacement(actions,k):
            for B in range(3):
                for m in product(range(2),repeat=2):
                    f=predict(m,acts,B)
                    counts["fits" if sum(f)<=4 else "above_cap"]+=1
                    for size in product(range(5),repeat=2):
                        if sum(size)>4 or any(x<y for x,y in zip(size,m)):
                            continue
                        expected=all(x>=y for x,y in zip(size,f))
                        actual=possible(size,m,acts,B)
                        if actual!=expected:
                            raise ValueError((m,acts,B,size,f,actual))
                        counts["sizes_checked"]+=1
    print(json.dumps(counts,sort_keys=True))

if __name__=="__main__":
    run()

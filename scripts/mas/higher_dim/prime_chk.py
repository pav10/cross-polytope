import itertools
n=5
def lee(x,p): return sum(min(a%p,(-a)%p) for a in x)
for p in [5,7,11,13,17,19,23,29,31,37,41,43,47]:
    orbs=set()
    for r in itertools.product(range(p//2+1),repeat=n):
        if list(r)!=sorted(r) or not any(r): continue
        if all(lee([k*a for a in r],p)>=p for k in range(1,p)):
            # canonical over unit multiples, signs, perms
            key=min(tuple(sorted(min((k*a)%p,(-k*a)%p) for a in r)) for k in range(1,p))
            orbs.add(key)
    print(p,len(orbs), [ (o, min(lee([k*a for a in o],p) for k in range(1,p))) for o in orbs] if p>=37 else '')

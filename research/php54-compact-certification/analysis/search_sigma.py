"""Deterministic search: default polarity sigma (negative except listed variables)
for which the Lemma R3 premise holds for a given extra clause."""
import itertools, sys
from simulate_fast import ROWS, COLL, EXTRA, close, rob0
from check_lemma_r3 import direct
def premise(extra, posvars):
    G = ROWS + COLL + [extra]
    def lit(v): return (1 << v, 0) if v in posvars else (0, 1 << v)
    def flip(v): return (0, 1 << v) if v in posvars else (1 << v, 0)
    unresolved = 0
    for k in range(6):
        for vs in itertools.combinations(range(20), k):
            T = (sum(lit(v)[0] for v in vs), sum(lit(v)[1] for v in vs))
            if direct(T, G) or rob0(T, close(T, 8, extra), G): continue
            if k < 5: return None
            for v in vs:
                F = (T[0] & ~lit(v)[0] | flip(v)[0], T[1] & ~lit(v)[1] | flip(v)[1])
                if not (direct(F, G) or rob0(F, close(F, 8, extra), G)):
                    unresolved += 1; break
    return unresolved
for name in sys.argv[1:]:
    for size in (1, 2):
        found = []
        for pv in itertools.combinations(range(20), size):
            r = premise(EXTRA[name], set(pv))
            if r == 0:
                found.append(pv); print(name, 'WORKS with positive defaults on', [f"x{v//4}{v%4}" for v in pv], flush=True)
                break
        if found: break
    else:
        print(name, 'no sigma with <=2 positive defaults', flush=True)

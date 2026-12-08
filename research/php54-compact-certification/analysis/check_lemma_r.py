"""Check the numerical premise of Lemma R' for PHP(5,4) and the 9 extra clauses.
Premise: every set T of <=5 negative literals either directly falsifies a clause
of G, or its UP closure over G is conflict-free (consistent & calm)."""
import itertools
from simulate_fast import ROWS, COLL, EXTRA, close, rob0
def falsifies(T, clauses):   # T = (0, N) negative-only mask
    return any(dp & ~T[1] == 0 and dn == 0 for dp, dn in clauses if dp) or \
           any(dp == 0 and dn & 0 == dn and dn == 0 for dp, dn in clauses)
def direct(T, clauses):
    # clause (dp,dn) falsified by negative set N: all positive vars in N and no negative literals
    return any(dn == 0 and (dp & ~T[1]) == 0 for dp, dn in clauses)
res = {}
for name, extra in [('base', None)] + list(EXTRA.items()):
    G = ROWS + COLL + ([extra] if extra else [])
    excused = bad = checked = 0
    for k in range(6):
        for vs in itertools.combinations(range(20), k):
            T = (0, sum(1 << v for v in vs))
            if direct(T, G): excused += 1; continue
            checked += 1
            U = close(T, 8, extra)
            if not rob0(T, U, G): bad += 1
    res[name] = (checked, excused, bad)
    print(name, 'checked', checked, 'excused', excused, 'BAD', bad, flush=True)
